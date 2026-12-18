import Spec.MulDiv
import Spec.Tactics
import Spec.AutoMem
import Spec.KeyEq
import Spec.ZeroWords
import Spec.SkipCall
import Spec.Alu32
import Spec.Layout
import Spec.Far
import Spec.RefinesOn
import Spec.Cpi
import Kit.TokenCall

/-!
# Refinement proofs written by a tactic

`refine_auto b ns [loops]` proves `Refines Built.b src` with no proof written by hand: it steps the build
symbolically from its entry (`halts_iff`, the per-instruction lemmas of `Spec.Built.b`), splits at each branch,
crosses each of lean-svm's account walks it is given (`SkipLoopAt` facts, found in the build by
scripts/proof-gen.mjs) with `skip_loop_set`, and at each exit evaluates the Lean source on the same memory
(every definition of the program's namespace `ns`, lean-svm's library by the KERNEL RECIPE: `bind_apply`,
`andThen_ok`, …) and compares. See Spec/AUTO.md for the programs it covers.
-/

set_option linter.unusedSimpArgs false

namespace Spec
open LeanSVM Lean Meta Elab Tactic

/-- lean-svm's account walk as one step: the loop at `pc` leaves to `exit` with N zero, the cursor C where
`skipAccounts` ends and the scratch T anything. -/
theorem skip_loop_set {is : Array Insn} {pc exit N T C : Nat} (hl : SkipLoopAt is pc exit N T C)
    (hNT : N ≠ T) (hNC : N ≠ C) (hTC : T ≠ C) {o : Out} :
    ∀ (reg : Nat → UInt64) (frames : List Frame) (env : SvmState), Halts is ⟨reg, pc, frames, env⟩ o →
    ∃ t s, skipV env (reg C) (reg N).toNat = s ∧ Halts is ⟨set (set (set reg N 0) T t) C s, exit, frames, env⟩ o := by
  suffices h : ∀ reg frames env, Halts is ⟨reg, pc, frames, env⟩ o →
      ∃ t, Halts is ⟨set (set (set reg N 0) T t) C (skipV env (reg C) (reg N).toNat), exit, frames, env⟩ o from
    fun reg frames env hh => let ⟨t, h'⟩ := h reg frames env hh; ⟨t, _, rfl, h'⟩
  suffices ∀ n reg frames env, (reg N).toNat = n → Halts is ⟨reg, pc, frames, env⟩ o →
      ∃ t, Halts is ⟨set (set (set reg N 0) T t) C (skipV env (reg C) n), exit, frames, env⟩ o from
    fun reg frames env => this _ reg frames env rfl
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hl
  have hTN := hNT.symm; have hCN := hNC.symm; have hCT := hTC.symm
  intro n
  induction n with
  | zero =>
    intro reg frames env hr h
    have hz : reg N = 0 := UInt64.toNat_inj.mp (by simpa using hr)
    rw [halts_iff] at h
    simp [step, h0, Src.get, jumpTaken, hz] at h
    refine ⟨reg T, halts_congr_reg (fun i => ?_) h⟩
    by_cases a : i = C <;> by_cases b : i = T <;> by_cases c : i = N <;> simp_all [set, skipV]
  | succ n ih =>
    intro reg frames env hr h
    have hz : reg N ≠ 0 := by intro e; rw [e] at hr; simp at hr
    have hdup := u8_toUInt64_eq (env.readU8 (reg C)) 255 (by decide)
    have hn : (reg N + 18446744073709551615).toNat = n := by
      rw [UInt64.toNat_add]; have := (reg N).toNat_lt; simp; omega
    by_cases hd : env.readU8 (reg C) = 0xFF
    · have hd' : (env.readU8 (reg C)).toUInt64 = 255 := hdup.mpr hd
      iterate 10 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, hz, hd', h0, h1, h2, h3,
        h4, h5, h6, h7, h8, h9, h10, h11, h12, hNT, hNC, hTC, hTN, hCN, hCT, Nat.add_assoc] at h)
      obtain ⟨t, hh⟩ := ih _ frames env (by simpa [set, hNT, hNC] using hn) h
      refine ⟨t, halts_congr_reg (fun i => ?_) hh⟩
      by_cases a : i = C <;> by_cases b : i = T <;> by_cases c : i = N <;> simp_all [set, skipV, nextAcc]
    · have hd' : (env.readU8 (reg C)).toUInt64 ≠ 255 := fun e => hd (hdup.mp e)
      iterate 9 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, hz, hd', h0, h1, h2, h3,
        h4, h5, h6, h7, h8, h9, h10, h11, h12, hNT, hNC, hTC, hTN, hCN, hCT, Nat.add_assoc] at h)
      obtain ⟨t, hh⟩ := ih _ frames env (by simpa [set, hNT, hNC] using hn) h
      refine ⟨t, halts_congr_reg (fun i => ?_) hh⟩
      by_cases a : i = C <;> by_cases b : i = T <;> by_cases c : i = N <;> simp_all [set, skipV, nextAcc]

/-- lean-svm's account walk in its other shape (14 instructions: the stride added to the cursor, then copied). -/
def SkipLoop2At (is : Array Insn) (pc exit N T C : Nat) : Prop :=
  is.getD pc .bad = .jmp true 0x10 N (.imm 0) exit ∧
  is.getD (pc + 1) .bad = .load 1 T C 0 ∧
  is.getD (pc + 2) .bad = .jmp true 0x10 T (.imm 0xff) (pc + 6) ∧
  is.getD (pc + 3) .bad = .alu true 0xb0 T (.reg C) ∧
  is.getD (pc + 4) .bad = .alu true 0x0 T (.imm 8) ∧
  is.getD (pc + 5) .bad = .ja (pc + 11) ∧
  is.getD (pc + 6) .bad = .load 8 T C 0x50 ∧
  is.getD (pc + 7) .bad = .alu true 0x0 T (.imm 0x2867) ∧
  is.getD (pc + 8) .bad = .alu true 0x50 T (.imm 0xfffffffffffffff8) ∧
  is.getD (pc + 9) .bad = .alu true 0x0 C (.reg T) ∧
  is.getD (pc + 10) .bad = .alu true 0xb0 T (.reg C) ∧
  is.getD (pc + 11) .bad = .alu true 0x0 N (.imm 0xffffffffffffffff) ∧
  is.getD (pc + 12) .bad = .alu true 0xb0 C (.reg T) ∧
  is.getD (pc + 13) .bad = .ja pc

/-- The same for the walk's other shape (`SkipLoop2At`): the loop at `pc` leaves to `exit` with N zero, the cursor C where
`skipAccounts` ends and the scratch T anything. -/
theorem skip_loop_set2 {is : Array Insn} {pc exit N T C : Nat} (hl : SkipLoop2At is pc exit N T C)
    (hNT : N ≠ T) (hNC : N ≠ C) (hTC : T ≠ C) {o : Out} :
    ∀ (reg : Nat → UInt64) (frames : List Frame) (env : SvmState), Halts is ⟨reg, pc, frames, env⟩ o →
    ∃ t s, skipV env (reg C) (reg N).toNat = s ∧ Halts is ⟨set (set (set reg N 0) T t) C s, exit, frames, env⟩ o := by
  suffices h : ∀ reg frames env, Halts is ⟨reg, pc, frames, env⟩ o →
      ∃ t, Halts is ⟨set (set (set reg N 0) T t) C (skipV env (reg C) (reg N).toNat), exit, frames, env⟩ o from
    fun reg frames env hh => let ⟨t, h'⟩ := h reg frames env hh; ⟨t, _, rfl, h'⟩
  suffices ∀ n reg frames env, (reg N).toNat = n → Halts is ⟨reg, pc, frames, env⟩ o →
      ∃ t, Halts is ⟨set (set (set reg N 0) T t) C (skipV env (reg C) n), exit, frames, env⟩ o from
    fun reg frames env => this _ reg frames env rfl
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hl
  have hTN := hNT.symm; have hCN := hNC.symm; have hCT := hTC.symm
  intro n
  induction n with
  | zero =>
    intro reg frames env hr h
    have hz : reg N = 0 := UInt64.toNat_inj.mp (by simpa using hr)
    rw [halts_iff] at h
    simp [step, h0, Src.get, jumpTaken, hz] at h
    refine ⟨reg T, halts_congr_reg (fun i => ?_) h⟩
    by_cases a : i = C <;> by_cases b : i = T <;> by_cases c : i = N <;> simp_all [set, skipV]
  | succ n ih =>
    intro reg frames env hr h
    have hz : reg N ≠ 0 := by intro e; rw [e] at hr; simp at hr
    have hdup := u8_toUInt64_eq (env.readU8 (reg C)) 255 (by decide)
    have hn : (reg N + 18446744073709551615).toNat = n := by
      rw [UInt64.toNat_add]; have := (reg N).toNat_lt; simp; omega
    by_cases hd : env.readU8 (reg C) = 0xFF
    · have hd' : (env.readU8 (reg C)).toUInt64 = 255 := hdup.mpr hd
      iterate 11 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, hz, hd', h0, h1, h2, h3,
        h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hNT, hNC, hTC, hTN, hCN, hCT, Nat.add_assoc] at h)
      obtain ⟨t, hh⟩ := ih _ frames env (by simpa [set, hNT, hNC] using hn) h
      refine ⟨t, halts_congr_reg (fun i => ?_) hh⟩
      by_cases a : i = C <;> by_cases b : i = T <;> by_cases c : i = N <;> simp_all [set, skipV, nextAcc, UInt64.add_comm]
    · have hd' : (env.readU8 (reg C)).toUInt64 ≠ 255 := fun e => hd (hdup.mp e)
      iterate 9 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, hz, hd', h0, h1, h2, h3,
        h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hNT, hNC, hTC, hTN, hCN, hCT, Nat.add_assoc] at h)
      obtain ⟨t, hh⟩ := ih _ frames env (by simpa [set, hNT, hNC] using hn) h
      refine ⟨t, halts_congr_reg (fun i => ?_) hh⟩
      by_cases a : i = C <;> by_cases b : i = T <;> by_cases c : i = N <;> simp_all [set, skipV, nextAcc, UInt64.add_comm]

/-- `x - k` as the build computes it, `x + (2^64 - k)`. -/
theorem sub_lit (x : UInt64) (k : Nat) :
    x - (no_index (OfNat.ofNat k : UInt64)) = x + UInt64.ofNat (2 ^ 64 - k % 2 ^ 64) := by
  apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add]
  simp only [UInt64.toNat_sub, UInt64.toNat_ofNat, UInt64.toNat_ofNat']; omega

theorem add_left_comm' (a b c : UInt64) : a + (b + c) = b + (a + c) := by
  rw [← UInt64.add_assoc, UInt64.add_comm a b, UInt64.add_assoc]

/-- A program's code not yet reached stays as it is (with `andThen_congr`, the source runs lazily). -/
@[congr] theorem bind_congr_lazy {α β : Type} {x x' : SolanaM α} (f : α → SolanaM β) (h : x = x') :
    x >>= f = x' >>= f := h ▸ rfl
@[congr] theorem bind_congr_lazy' {α β : Type} {x x' : SolanaM α} (f : α → SolanaM β) {s s' : SvmState} (h : x = x')
    (hs : s = s') : (x >>= f) s = (x' >>= f) s' := h ▸ hs ▸ rfl

/-- Every definition of the namespace `ns` (the program's own, private ones included), as identifiers. -/
def nsDefs (ns : Name) : MetaM (Array Ident) := do
  let env ← getEnv
  let mut out := #[]
  let some mod := env.getModuleIdxFor? (ns ++ `entrypoint) | throwError "no {ns}.entrypoint"
  for n in env.header.moduleData[mod.toNat]!.constNames do
    let n' := (privateToUserName? n).getD n
    unless ns.isPrefixOf n' && !n'.isInternalDetail do continue
    if let some (.defnInfo d) := env.find? n then
      unless (← isProp d.type) do out := out.push (mkIdent n)
  return out

/-- A tactic, failing on its first error (never logging it and going on with `sorry`). -/
def runT (t : TacticM Syntax) : TacticM Unit := do
  let saved ← Core.getMessageLog
  Core.setMessageLog {}
  -- (an error a tactic logs and goes on from, as `simp` does for a lemma it cannot use, is a failure too)
  let ok ← try Term.withoutErrToSorry (evalTactic (← t)); pure !(← Core.getMessageLog).hasErrors
    catch e => Core.setMessageLog saved; throw e
  let new ← Core.getMessageLog
  Core.setMessageLog (saved ++ new)
  unless ok do
    let errs ← (new.toList.filter (·.severity matches .error)).mapM (·.toString)
    Core.setMessageLog saved
    throwError "the tactic logged an error:\n{"\n".intercalate errs}"

/-- The first `if` of the goal, in the order the source runs (a condition with no bound variables). -/
def headIte : TacticM (Option Expr) := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  return (t.find? fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars).map (·.getArg! 1)

theorem not_le_of_lt' {a b : UInt64} (h : a < b) : ¬ b ≤ a := UInt64.not_le.mpr h
theorem not_lt_of_le' {a b : UInt64} (h : a ≤ b) : ¬ b < a := UInt64.not_lt.mpr h
theorem le_of_not_lt' {a b : UInt64} (h : ¬ a < b) : b ≤ a := UInt64.not_lt.mp h
theorem lt_of_not_le' {a b : UInt64} (h : ¬ a ≤ b) : b < a := UInt64.not_le.mp h

theorem pure_eq {α : Type} (a : α) : (Pure.pure a : SolanaM α) = SolanaM.pure a := id rfl

/-- A byte widened is below 256: a test of it against a larger number is settled. -/
theorem u8_toU64_gt (x : UInt8) (k : UInt64) (h : 255 ≤ k.toNat) : (k < x.toUInt64) = False := by
  apply propext; constructor
  · intro e; rw [UInt64.lt_iff_toNat_lt] at e; simp at e; have := x.toNat_lt; omega
  · intro e; exact e.elim

/-- The private definition `n` of module `mod`. -/
def privName (mod n : Name) : Name := Name.appendCore (Name.mkNum (`_private ++ mod) 0) n

/-- lean-svm's library as the source runs it: definitions unfolded, and theorems. -/
def libDefs : Array Name := #[``SolanaM.runEntry, ``SolanaM.pure, ``SolanaM.require, ``SolanaM.fail,
  ``rawLoadU8, ``rawLoadU16, ``rawLoadU32, ``rawLoadU64, ``rawStoreU8, ``rawStoreU16, ``rawStoreU32, ``rawStoreU64,
  ``loadU8, ``loadU16, ``loadU32, ``loadU64, ``storeU8, ``storeU16, ``storeU32, ``storeU64, ``stackAlloc,
  ``rawStackAlloc, ``checkedAdd64, ``checkedSub64, ``LeanSVM.log, ``sysLog, ``sha256, ``sysSha256,
  ``getClock, ``sysGetClock, ``memset, ``sysMemset, ``sysMemset.loop, ``memcpy, ``sysMemcpy, ``sysMemcpy.loop,
  ``sysMemcmp, ``inputStart, ``nextAcc, ``Input.parse1, ``Input.parse2, ``Input.parse3, ``Input.parse4,
  ``Input.parseIxOnly, ``Input.numAccounts, ``Input.firstAccount, ``AccountView.isWritable, ``AccountView.isSigner,
  ``AccountView.ownerPtr, ``AccountView.keyPtr, ``AccountView.dataPtr, ``AccountView.dataLen, ``AccountView.lamports,
  ``AccountView.setLamports, ``AccountView.readDataU8, ``AccountView.readDataU64, ``AccountView.writeDataU8,
  ``AccountView.writeDataU64, ``ABI.accIsWritableOffset, ``ABI.accIsSignerOffset, ``ABI.accOwnerOffset,
  ``ABI.accKeyOffset, ``ABI.accDataLenOffset, ``ABI.accDataOffset, ``ABI.accLamportsOffset, ``Err.notEnoughAccountKeys, ``store, ``Kit.MD.mulDiv64,
  ``Input.parseStrict1, ``Input.parseStrict2, ``AccountView.requireNonDup, ``ABI.nonDupMarker, ``Kit.requireSigner,
  ``Kit.requireWritable, ``Kit.requireKey, ``Kit.requireOwner, ``Kit.requireDistinct, ``Input.parse5,
  ``Input.parse6, ``Input.parse7, ``Input.parse8, ``Input.parse9, ``Input.parseStrict3, ``Input.parseStrict4,
  ``Input.parseStrict5, ``Input.parseStrict6, ``Input.parseStrict7, ``Input.parseStrict8, ``ABI.accIsExecutableOffset,
  -- calls of other programs (lean-svm's CPI helpers, Kit's checked ones)
  ``CPI.checkSystemProg, ``CPI.checkTokenProg, ``CPI.checkTokenOr2022Prog, ``CPI.writeMeta, ``CPI.writeAccountInfo,
  ``CPI.writeInstruction, ``CPI.systemTransfer, ``CPI.tokenTransferChecked, ``CPI.tokenTransferCheckedSigned,
  ``CPI.tokenMintToSigned, ``CPI.tokenBurn, ``CPI.systemAllocateSigned, ``CPI.systemAssignSigned,
  ``CPI.tokenInitializeAccount3, ``Kit.transferTokens, ``Kit.transferTokensSigned,
  privName `LeanSVM.CPI `LeanSVM.CPI.cpiExecTransferChecked, privName `LeanSVM.CPI `LeanSVM.CPI.cpiExecMintTo,
  privName `LeanSVM.CPI `LeanSVM.CPI.writePdaSigner3]

def libThms : Array Name := #[``pure_eq, ``zeroWords_apply, ``u8_toU64_gt, ``alu32_add, ``alu32_mul, ``pubkeyEq_eq, ``Kit.MD.slow_eq, `Spec.slow_sp, ``solanaBind_apply, ``andThen_ok, ``andThen_err, ``UInt64.not_lt, ``UInt64.not_le,
  ``UInt64.add_assoc, ``UInt64.add_comm, ``add_left_comm', ``fold_lits, ``sub_lit, ``UInt64.toNat_add,
  ``nextCursor_eq, ``skipAccounts_eq']

/-- `n`'s unfolding as a rewrite with a proof. As a definitional step simp would also make it inside code the run
has not reached (in the continuation of a bind, which `andThen_congr` keeps it from rewriting), and unfold every
path of the program at every exit. -/
def addUnfold (thms : SimpTheorems) (n : Name) : MetaM SimpTheorems := do
  unless (← getEnv).contains n do throwError "no definition {n}"
  let some e ← getUnfoldEqnFor? n (nonRec := true) | return thms
  let ci ← getConstInfo e
  let pf := mkApp2 (mkConst ``id [.zero]) ci.type (mkConst e (ci.levelParams.map mkLevelParam))
  thms.add (.other n) ci.levelParams.toArray pf

/-- A generalized register that turned out a numeral on this path (`hj : 1 = c`): `c` replaced by it. -/
partial def substLits (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if let some (_, l, r) := d.type.eq? then
      if r.isFVar && l.isAppOfArity ``OfNat.ofNat 3 then
        if let some g' ← (try some <$> subst g d.fvarId catch _ => pure none) then return ← substLits g'
  return g

/-- The source run along the goal's path, with the build's facts (the hypotheses). -/
def evalSrc (ns : Name) (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let mut thms ← getSimpTheorems
  thms ← thms.addConst ``bind_apply (post := false)
  for n in libThms do thms ← thms.addConst n
  for n in libDefs ++ (← nsDefs ns).map (·.getId) do thms ← addUnfold thms n
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then
      thms ← thms.add (.fvar d.fvarId) #[] d.toExpr
      -- `a < b` also settles `b ≤ a`, and `a ≤ b` settles `b < a`: the source may test the other way round
      let ty ← instantiateMVars d.type
      for (r, l) in [(``LT.lt, ``not_le_of_lt'), (``LE.le, ``not_lt_of_le')] do
        if ty.isAppOfArity r 4 && (ty.getArg! 0).isConstOf ``UInt64 then
          thms ← thms.add (.other (d.userName ++ `cmp)) #[] (← mkAppM l #[d.toExpr])
      for (r, l) in [(``LT.lt, ``le_of_not_lt'), (``LE.le, ``lt_of_not_le')] do
        if ty.isAppOfArity ``Not 1 && (ty.getArg! 0).isAppOfArity r 4 && ((ty.getArg! 0).getArg! 0).isConstOf ``UInt64 then
          thms ← thms.add (.other (d.userName ++ `cmp)) #[] (← mkAppM l #[d.toExpr])
  let ctx ← Simp.mkContext (config := { implicitDefEqProofs := false }) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simpGoal g ctx (simprocs := #[← Simp.getSimprocs])
  return r.map (·.2)

/-- A cursor kept as a variable: `hj : (if s.readU8 … = 255 then … else …) = c`. -/
def isCursorFact (ty : Expr) : Bool :=
  match ty.eq? with
  | some (_, l, r) => r.isFVar && l.isAppOfArity ``ite 5
  | none => false

/-- The cursor facts rewritten by the other facts (as the source's own cursors will be, so that they still match
when the source computes them). -/
def normCursors (g : MVarId) : MetaM MVarId := g.withContext do
  let mut thms ← getSimpTheorems
  for n in #[``UInt64.add_assoc, ``UInt64.add_comm, ``add_left_comm', ``fold_lits] do thms ← thms.addConst n
  let mut cs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    if isCursorFact (← instantiateMVars d.type) then cs := cs.push d.fvarId
    else thms ← thms.add (.fvar d.fvarId) #[] d.toExpr
  if cs.isEmpty then return g
  let ctx ← Simp.mkContext (config := { implicitDefEqProofs := false }) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simpGoal g ctx (simprocs := #[← Simp.getSimprocs]) (fvarIdsToSimp := cs)
  return (r.map (·.2)).getD g

/-- A word read after a stack write, once the source and build have both
been reduced to operations on memory. -/
theorem m_read_far {m : UInt64 → UInt8} {x a v : UInt64} (h : Far x 8 a 8) :
    M.r64 (M.w64 m a v) x = M.r64 m x :=
  r64_w64_far (s := { mem := m }) h

/-- `Far …` from the layout facts: as naturals, by `omega`. -/
macro "far_tac" : tactic => `(tactic| (unfold Far; simp only [UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow,
  Nat.reduceMod, Nat.add_mod_mod, Nat.mod_add_mod] at *; omega))


/-- `Far x n a m`: two numerals, decided; an account's field `c + k` (or `c`) against a numeral below the input
region, from `c`'s region facts in context (`cursorRegions`, `layoutFacts`). Anything else fails. -/
elab "cpi_far" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Far 4 do throwError "not Far"
  let (x, n, a, m) := (t.getArg! 0, t.getArg! 1, t.getArg! 2, t.getArg! 3)
  let lit (e : Expr) : Option Nat := if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit? else e.rawNatLit?
  let some nv := n.nat? <|> n.rawNatLit? | throwError "not far"
  let some mv := m.nat? <|> m.rawNatLit? | throwError "not far"
  let some av := lit a | throwError "not far"
  if let some xv := lit x then
    unless (xv + nv ≤ av || av + mv ≤ xv) && xv + nv ≤ 2 ^ 64 && av + mv ≤ 2 ^ 64 && xv < 2 ^ 64 && av < 2 ^ 64 do
      throwError "not far"
    runT `(tactic| exact far_lit (by decide) (by decide) (by decide))
    return
  -- `c + k`, `k + c` or `c`
  let (c, k, kv, swap) ← if x.isAppOfArity ``HAdd.hAdd 6 then
      match lit (x.getArg! 5), lit (x.getArg! 4) with
      | some kv, _ => pure (x.getArg! 4, x.getArg! 5, kv, false)
      | none, some kv => pure (x.getArg! 5, x.getArg! 4, kv, true)
      | _, _ => throwError "not far"
    else pure (x, mkNatLit 0, 0, false)
  unless av + mv ≤ 17179869184 && kv + nv ≤ 16777216 do throwError "not far"
  -- `c`'s region facts
  let isToNat (e : Expr) := e.isAppOfArity ``UInt64.toNat 1 && e.getArg! 0 == c
  let mut h1 := none
  let mut h2 := none
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``LE.le 4 && isToNat (ty.getArg! 3) && lit (ty.getArg! 2) == some 17179869184 then
      h1 := some d.toExpr
    if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 2).isAppOfArity ``HAdd.hAdd 6 && isToNat ((ty.getArg! 2).getArg! 4)
        && lit ((ty.getArg! 2).getArg! 5) == some 16777216 && lit (ty.getArg! 3) == some 18446744073709551616 then
      h2 := some d.toExpr
  let (some e1, some e2) := (h1, h2) | throwError "not far"
  let pf ← if x.isAppOfArity ``HAdd.hAdd 6 then
      pure (mkAppN (mkConst (if swap then ``far_input' else ``far_input)) #[c, k, a, n, m, e1, e2])
    else pure (mkAppN (mkConst ``far_input0) #[c, a, n, m, e1, e2])
  let pfS ← Term.exprToSyntax pf
  runT `(tactic| exact $pfS (by decide) (by decide))

/-- A memory a call reads, the source's or the build's, in one form: each read past the writes the numbers keep apart
(`Far`) is a read of the memory before them; a stack buffer's bytes, evaluated. -/
syntax "cpi_reads" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| cpi_reads $[$l]?) => `(tactic| (
    try simp only [writeU8_mem, writeU16_mem, writeU32_mem, writeU64_mem, rd64_mem, rd8_mem, UInt64.add_assoc,
      fold_lits, UInt64.reduceAdd, UInt64.reduceToNat, toU64_lit, UInt64.reduceOfNat, UInt64.reduceMul] $[$l]?
    try simp (disch := cpi_far) only [mw8_far, mw16_far, mw32_far, mw64_far, r64w8_far, r64w16_far, r64w32_far,
      r64w64_far, bytesAt_w8_far, bytesAt_w16_far, bytesAt_w32_far, bytesAt_w64_far, mr64_w64_same,
      UInt64.reduceAdd, UInt64.reduceToNat] $[$l]?))

/-- `cpi_reads`, then the bytes of stack buffers, evaluated. -/
macro "cpi_norm" : tactic => `(tactic| (
  cpi_reads
  try simp only [bytesAt_w8_succ, bytesAt_w16_succ, bytesAt_w32_succ, bytesAt_w64_succ, UInt64.reduceAdd, UInt64.reduceToNat] at ⊢
  try simp (disch := cpi_far) only [mw8_far, mw16_far, mw32_far, mw64_far] at ⊢
  try simp (config := { decide := true }) only [w8_at, w16_at, w32_at, w64_at, beq_self_eq_true, ite_true,
    ite_false, UInt64.reduceAdd] at ⊢))

/-- The build's path facts and the goal: a read past a store the numbers keep apart (a spilled register's stack
slot, an account's field) is a read of the memory before it (the calls' facts `hI` left as they are). -/
def farFacts : TacticM Unit := withMainContext do
  let mut hs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.userName == `hI || !(← isProp d.type) then continue
    hs := hs.push (← Term.exprToSyntax d.toExpr)
  if hs.isEmpty then return
  runT `(tactic| try simp (disch := cpi_far) only [r8_w8_far, r8_w16_far, r8_w32_far, r8_w64_far, r16_w8_far,
    r16_w16_far, r16_w32_far, r16_w64_far, r32_w8_far, r32_w16_far, r32_w32_far, r32_w64_far, r64_w8_far, r64_w16_far,
    r64_w32_far, r64_w64_far, Kit.readU64_writeU64_same, keyEqB_w8, keyEqB_w16, keyEqB_w32, keyEqB_w64, UInt64.add_assoc,
    UInt64.reduceAdd] at $hs*)

/-- The account cursor `hj : (if s.readU8 x = 255 then … else …) = c` whose `x` is the first account or a cursor
already placed (`known`, with how many accounts the walk has passed there), and `c` not yet placed. -/
def nextCursorFact (known : Array (Expr × Nat)) : TacticM (Option (LocalDecl × Expr × Expr × Nat)) := withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (_, l, c) := ty.eq? | continue
    unless c.isFVar && l.isAppOfArity ``ite 5 && !(known.any (·.1 == c)) do continue
    let cond := l.getArg! 1
    unless cond.isAppOfArity ``Eq 3 && (cond.getArg! 1).isAppOfArity ``SvmState.readU8 2 do continue
    let x := (cond.getArg! 1).getArg! 1
    let k? := if x.nat? == some 17179869192 then some 0 else (known.find? (·.1 == x)).map (·.2)
    if let some k := k? then return some (d, c, x, k)
  return none

/-- Under `InputLaidOut` (`hP`): each account cursor the build kept as a variable (`hj : (if s.readU8 x = 255 then …
else …) = c`, `x` the first account or a cursor before) is where the runtime's walk is after `k` accounts, and so
lies in the input region: `hr1 : 17179869184 ≤ c.toNat`, `hr2 : c.toNat + 2^24 < 2^64`; the facts read past stores with each
(`farFacts`). The account count's bounds the build tested, as naturals. -/
def cursorRegions : TacticM Unit := do
  farFacts
  withMainContext do
  let lctx ← getLCtx
  unless lctx.any (·.type.isAppOf ``InputLaidOut) do return
  -- the account count's bounds, as naturals
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let (neg, t) := if ty.isAppOfArity ``Not 1 then (true, ty.getArg! 0) else (false, ty)
    unless (t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4) && (t.getArg! 0).isConstOf ``UInt64 do continue
    unless (t.find? fun e => e.isAppOfArity ``SvmState.readU64 2 && (e.getArg! 1).nat? == some 17179869184).isSome do continue
    let n ← Term.exprToSyntax d.toExpr
    let l := mkIdent (if t.isAppOfArity ``LT.lt 4 then ``UInt64.lt_iff_toNat_lt else ``UInt64.le_iff_toNat_le)
    if neg then runT `(tactic| have := mt ($l).mpr $n)
    else runT `(tactic| have := ($l).mp $n)
    runT `(tactic| simp only [UInt64.reduceToNat] at this)
  let mut known : Array (Expr × Nat) := #[]
  for _ in [0:64] do
    let some (d, c, x, k) ← nextCursorFact known | break
    known := known.push (c, k + 1)
    withMainContext do
    let some hP := (← getLCtx).findDecl? fun d => if (d.type.isAppOf ``InputLaidOut) then some d else none | return
    let envS ← Term.exprToSyntax ((← instantiateMVars hP.type).getArg! 0)
    let hPS ← Term.exprToSyntax hP.toExpr
    let hjS ← Term.exprToSyntax d.toExpr
    let cS ← Term.exprToSyntax c
    let kS := Syntax.mkNumLit (toString k)
    let k1 := Syntax.mkNumLit (toString (k + 1))
    let st ← saveState
    try
      if k == 0 then
        runT `(tactic| have hk : skipV $envS 0x400000008 1 = $cS := by
          rw [← $hjS]; show nextAcc _ _ = _; unfold nextAcc; simp [UInt64.add_comm])
      else
        let xS ← Term.exprToSyntax x
        runT `(tactic| have hk : skipV $envS 0x400000008 $k1 = $cS := by
          rw [skipV_succ', (by assumption : skipV $envS 0x400000008 $kS = $xS), ← $hjS]; rfl)
      runT `(tactic| obtain ⟨hr1, hr2⟩ : 17179869184 ≤ UInt64.toNat $cS ∧ UInt64.toNat $cS + 16777216 < 18446744073709551616 := by
        rw [← (by assumption : skipV $envS 0x400000008 $k1 = $cS)]; exact (($hPS).2 $k1 (by omega)).1)
      farFacts
    catch _ => st.restore
  -- the walk past the accounts on the build's memory (stores to its stack before it): the walk on the input
  withMainContext do
  let some hP := (← getLCtx).findDecl? fun d => if (d.type.isAppOf ``InputLaidOut) then some d else none | return
  let env ← instantiateMVars (hP.type.getArg! 0)
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    let some (_, l, _) := ty.eq? | continue
    unless l.isAppOfArity ``skipV 3 && l.getArg! 0 != env do continue
    let some (_, k) := known.find? (·.1 == l.getArg! 1) | continue
    let hPS ← Term.exprToSyntax hP.toExpr
    let (mS, cS, nS, dS) := (← Term.exprToSyntax (l.getArg! 0), ← Term.exprToSyntax (l.getArg! 1),
      ← Term.exprToSyntax (l.getArg! 2), ← Term.exprToSyntax d.toExpr)
    let kS := Syntax.mkNumLit (toString k)
    let envS ← Term.exprToSyntax env
    runT `(tactic| try (
      have hag : Agree ($mS).mem ($envS).mem := by
        simp only [writeU8_mem, writeU16_mem, writeU32_mem, writeU64_mem]; agree_tac'
      have hn := skipV_agree $hPS hag $nS $kS $cS (by assumption)
        (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega)
      rw [hn] at $dS:term
      clear hn hag))

/-- After calls of other programs (`hA : Agree M' M`, the source's memory and the build's): each read of the source's
in the input region, past the stores the numbers keep apart, is a read of the build's memory. -/
elab "agree_reads" : tactic => withMainContext do
  let mut ls : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  for d in ← getLCtx do
    if (← instantiateMVars d.type).isAppOfArity ``Agree 2 then
      let h ← Term.exprToSyntax d.toExpr
      ls := ls ++ #[← `(Lean.Parser.Tactic.simpLemma| agree_byte $h), ← `(Lean.Parser.Tactic.simpLemma| agree_mr64 $h),
        ← `(Lean.Parser.Tactic.simpLemma| agree_bytesAt $h)]
  if ls.isEmpty then return
  runT `(tactic| try simp (disch := cpi_far) only [rd8_mem, rd64_mem, writeU8_mem, writeU16_mem, writeU32_mem,
    writeU64_mem, mw8_far, mw16_far, mw32_far, mw64_far, r64w8_far, r64w16_far, r64w32_far, r64w64_far, mr64_w64_same,
    bytesAt_w8_far, bytesAt_w16_far, bytesAt_w32_far, bytesAt_w64_far, $ls,*] at ⊢)

/-- The memories before the two calls agree from the input region up. -/
macro "cpi_agree" : tactic => `(tactic| (simp only [writeU8_mem, writeU16_mem, writeU32_mem, writeU64_mem]; agree_tac'))

/-- The source's account infos point where the runtime lays accounts out (`SerialInfo`). -/
macro "cpi_serial" : tactic => `(tactic| (
  simp only [decodeCpiInvocation, decodeCpiInfos, UInt64.reduceToNat, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, SerialInfo]
  cpi_norm
  simp only [inputStart, UInt64.add_assoc, UInt64.add_comm, add_left_comm', fold_lits, UInt64.reduceAdd,
    UInt64.toNat_add, UInt64.reduceToNat, true_and, and_true]
  omega))

/-- The two invocations have the same contents (`cpiView`): pointers read from the stack buffers, the bytes they
point to read from the input region (the build's and the source's memory agree there) or evaluated. -/
macro "cpi_view" : tactic => `(tactic| (
  simp only [cpiView, decodeCpiInvocation, decodeCpiInfos, metaView, seedView, infoView, UInt64.reduceToNat]
  -- (twice: the signer seeds are a list of lists)
  iterate 2 (
    cpi_reads
    try simp only [UInt64.reduceToNat, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, List.map_append, UInt64.reduceMul, UInt64.reduceAdd, UInt64.add_zero,
      UInt64.mul_zero, toU64_lit, UInt64.reduceOfNat])
  cpi_norm
  agree_reads
  try simp only [infoView, bytesAt_zero, UInt8.toUInt8_toUInt64, UInt64.add_assoc, UInt64.add_comm, add_left_comm',
    fold_lits, UInt64.reduceAdd]))

set_option hygiene false in
/-- The source's call of another program (the first `sysInvokeSignedC … S` in the goal), answered as the build's
first call not yet used was (`hI`, by `src_invoke` under `CpiSeesContents`): the same code, and a memory `M'` that
agrees with the build's from the input region up (`hA`). What `src_invoke` needs: the two memories before the
calls agree there (`agree_tac`), and the two invocations have the same contents (`cpiView`), both read with
`cpi_norm`, and the source's account infos point where the runtime lays accounts out (`SerialInfo`). -/
def srcCpi : TacticM Bool := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some e := t.find? fun e => e.isAppOfArity ``sysInvokeSignedC 6 && !e.hasLooseBVars | return false
  let some hI := ((← getLCtx).decls.toArray.filterMap id).find? (·.userName == `hI) | return false
  let a ← e.getAppArgs.mapM fun x => Term.exprToSyntax x
  let (x1, x2, x3, x4, x5, x6) := (a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!)
  let hIS := mkIdent hI.userName
  let some hH := (← getLCtx).findDecl? fun d => if d.type.isAppOf ``CpiSeesContents then some d else none
    | return false
  let hHS ← Term.exprToSyntax hH.toExpr
  let eS ← Term.exprToSyntax ((← instantiateMVars hI.type).getArg! 1 |>.getArg! 5)
  runT `(tactic| have hH1 : CpiSeesContents ($x6).cpiHandler := by
    simp only [writeU8_cpiHandler, writeU32_cpiHandler, writeU64_cpiHandler]; exact $hHS)
  runT `(tactic| have hH2 : ($x6).cpiHandler = ($eS).cpiHandler := by
    simp only [writeU8_cpiHandler, writeU32_cpiHandler, writeU64_cpiHandler])
  runT `(tactic| obtain ⟨M', hM, hA⟩ := src_invoke (ix1 := $x1) (ip1 := $x2) (il1 := $x3) (sp1 := $x4) (sl1 := $x5)
    (sv := $x6) $hIS hH1 hH2 (by cpi_agree) (by cpi_norm; try decide) (by cpi_view) (by cpi_serial)
    (by simp [decodeCpiInvocation, decodeCpiInfos, inputStart]))
  runT `(tactic| (rw [hM]; clear $hIS hH1 hH2))
  return true

set_option hygiene false in
/-- Under `InputLaidOut` (`RefinesOn`): where the build's account walk ended (`hs : skipV s c m = w`, `c` the cursor
after the first account), the instruction data lies past the first account's data (`ix_above`); then every read past
a write that the numbers keep apart sees the memory before it. -/
def layoutFacts (cpi : Bool := false) : TacticM Unit := withMainContext do
  let lctx ← getLCtx
  let ds ← lctx.getFVarIds.toList.filterMapM fun f => do
    let d := lctx.get! f
    if d.isImplementationDetail then return none
    return some (d, ← instantiateMVars d.type)
  let some (hP, _) := ds.find? (·.2.isAppOf ``InputLaidOut) | return
  for (d, ty) in ds do
    let some (_, l, w) := ty.eq? | continue
    unless l.isAppOfArity ``skipV 3 && w.isFVar do continue
    let c := l.getArg! 1
    let some (hj, _) := ds.find? (fun (_, t) => match t.eq? with
      | some (_, el, er) => er == c && el.isAppOfArity ``ite 5
      | none => false) | continue
    let s ← Term.exprToSyntax (l.getArg! 0)
    let cS ← Term.exprToSyntax c
    let hjS ← Term.exprToSyntax hj.toExpr; let hPS ← Term.exprToSyntax hP.toExpr; let dS ← Term.exprToSyntax d.toExpr
    let st ← saveState
    try
      -- where the walk starts: after `j` accounts (`cursorRegions`' fact), or after the first
      if let some (hk, _) := ds.find? (fun (_, t) => match t.eq? with
          | some (_, el, er) => er == c && el.isAppOfArity ``skipV 3 && (el.getArg! 1).nat? == some 17179869192
          | none => false) then
        let hkS ← Term.exprToSyntax hk.toExpr
        runT `(tactic| have hc0 := $hkS)
      else
        runT `(tactic| have hc0 : skipV $s 0x400000008 1 = $cS := by
          rw [← $hjS]; show nextAcc _ _ = _; unfold nextAcc; simp [UInt64.add_comm])
      runT `(tactic| have hix := ix_above $hPS hc0 $dS
        (by have := UInt64.toNat_lt (($s).readU64 0x400000000)
            simp only [UInt64.toNat_add, UInt64.reduceToNat, ← UInt64.toNat_inj] at *; omega) (by decide))
      runT `(tactic| (simp only [InRegion, Nat.reducePow, *] at hix; obtain ⟨hix1, hix2, hix3⟩ := hix; clear hc0))
      if cpi then farFacts; return
      runT `(tactic| try simp (disch := far_tac) only [r8_w8_far, r8_w16_far, r8_w32_far, r8_w64_far, r16_w8_far, r16_w16_far, r16_w32_far, r16_w64_far,
        r32_w8_far, r32_w16_far, r32_w32_far, r32_w64_far, r64_w8_far, r64_w16_far, r64_w32_far, r64_w64_far] at *)
      return
    catch _ => st.restore

set_option hygiene false in
/-- At an exit: the source run on the same memory, evaluated in order along the path the build took; where the
build's facts do not settle a test of the source (it compares in another order), both ways are taken. -/
def srcLeafWith (ns : Ident) (evalOnly subst : Bool) : TacticM Unit := do
  -- the cursors kept as variables while stepping (`hj : (if …) = c`): first left so, the source's own cursor
  -- rewritten to `c` as it is computed (else every account's cursor holds the ones before it, twice over);
  -- failing that, put back
  let cpi ← withMainContext do return (← getLCtx).any fun d => d.type.isAppOf ``CpiSeesContents
  if cpi then cursorRegions
  layoutFacts cpi
  let laid ← withMainContext do
    return !cpi && (← getLCtx).any fun d => d.userName == `hix1
  if subst then runT `(tactic| try subst_vars)
  -- (an exit code `hc : 17179869184 = r0` put in, never used as a rewrite of that numeral)
  else replaceMainGoal [← normCursors (← substLits (← getMainGoal))]
  -- sums in one order on both sides (the build's facts first, then the source evaluated with them)
  runT `(tactic| try simp (config := { decide := true }) only [UInt64.add_assoc, UInt64.add_comm, add_left_comm',
    fold_lits, sub_lit, UInt64.toNat_add, ite_eq_left_iff, ite_eq_right_iff, imp_false, nextAcc, Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, UInt64.reduceOfNat, UInt64.reduceAdd,
    UInt64.reduceToNat] at *)
  if (← getUnsolvedGoals).isEmpty then return
  let rec go : Nat → MVarId → TacticM (List MVarId)
    | 0, g => return [g]
    | fuel + 1, g => do
      let some g ← (try evalSrc ns.getId g catch _ => pure (some g)) | return []
      setGoals [g]
      if laid then runT `(tactic| try simp (disch := far_tac) only [r8_w8_far, r8_w16_far, r8_w32_far, r8_w64_far, r16_w8_far, r16_w16_far, r16_w32_far, r16_w64_far,
        r32_w8_far, r32_w16_far, r32_w32_far, r32_w64_far, r64_w8_far, r64_w16_far, r64_w32_far, r64_w64_far] at ⊢)
      let [_] ← getUnsolvedGoals | return ← getUnsolvedGoals
      if cpi then runT `(tactic| agree_reads)
      let [g] ← getUnsolvedGoals | return ← getUnsolvedGoals
      -- a call of another program, answered as the build's was
      if ← srcCpi then
        let [g] ← getUnsolvedGoals | return ← getUnsolvedGoals
        return ← go fuel g
      let some c ← headIte | return [g]
      let (g1, g2) ← g.byCases c `hc
      return (← go fuel g1.mvarId) ++ (← go fuel g2.mvarId)
  let gs ← go 64 (← getMainGoal)
  if evalOnly then setGoals gs; return
  let mut left := #[]
  for g in gs do
    setGoals [← substLits g]
    runT `(tactic| try subst_vars)
    -- what is left: the two memories; first with the build's facts as rewrites (cheap), then with all of them
    -- simplified together
    runT `(tactic| try (simp (config := { implicitDefEqProofs := false }) [*, andThen_ok, andThen_err, rawStoreU64,
      rawLoadU64, SolanaM.pure, SolanaM.fail, UInt64.add_assoc, UInt64.add_comm, add_left_comm', fold_lits,
      writeU8_mem, writeU16_mem, writeU32_mem, writeU64_mem, writeBytes_mem]; done))
    runT `(tactic| try simp_all (config := { implicitDefEqProofs := false }) [andThen_ok, andThen_err, rawStoreU64, rawLoadU64, SolanaM.pure, SolanaM.fail, UInt64.not_lt, UInt64.not_le,
      UInt64.add_assoc, UInt64.add_comm, add_left_comm', fold_lits, sub_lit, UInt64.toNat_add, nextAcc, writeU8_mem, writeU16_mem, writeU32_mem, writeU64_mem, writeBytes_mem,
      readU64_mem, readSliceVec_mem, readBytes_mem, r64_w64_same, r64_w64_disjoint])
    if laid then runT `(tactic| all_goals try simp (disch := far_tac) only [m_read_far])
    -- scratch at different places on the two sides: the input region, write by write
    runT `(tactic| all_goals try ((try refine ⟨?_, ?_⟩) <;> first | (simp_all; done) | (agree_tac <;>
      simp_all [UInt64.add_assoc, UInt64.add_comm, add_left_comm'])))
    -- a path the two sides cannot both take: comparisons that contradict, as sums of naturals
    runT `(tactic| all_goals try (simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_add,
      UInt64.toNat_ofNat, ← UInt64.toNat_inj] at *; omega))
    left := left ++ (← getUnsolvedGoals)
  setGoals left.toList

/-- At an exit: the source run and compared, the cursors kept as variables; failing that, put back (not with calls of
other programs, whose answers need the cursors placed in the input region). -/
def srcLeaf (ns : Ident) (evalOnly : Bool) : TacticM Unit := do
  if ← withMainContext do return (← getLCtx).any fun d => d.type.isAppOf ``CpiSeesContents then
    return ← srcLeafWith ns evalOnly false
  let s ← saveState
  try
    srcLeafWith ns evalOnly false
    unless evalOnly || (← getUnsolvedGoals).isEmpty do throwError "left"
  catch _ => s.restore; srcLeafWith ns evalOnly true

elab "src_leaf " ns:ident : tactic => srcLeaf ns false
/-- The source evaluated only (for looking at what a leaf leaves). -/
elab "src_eval " ns:ident : tactic => srcLeaf ns true

/-- A register file as its eleven values (and, past r10, which no instruction names, whatever it was): a run
keeps one value per register, never a chain of updates. -/
def R (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64) (b : Nat → UInt64) : Nat → UInt64
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | 4 => v4
  | 5 => v5
  | 6 => v6
  | 7 => v7
  | 8 => v8
  | 9 => v9
  | 10 => v10
  | i => b i

@[simp] theorem R_0 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 0 = v0 := id rfl
@[simp] theorem R_1 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 1 = v1 := id rfl
@[simp] theorem R_2 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 2 = v2 := id rfl
@[simp] theorem R_3 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 3 = v3 := id rfl
@[simp] theorem R_4 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 4 = v4 := id rfl
@[simp] theorem R_5 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 5 = v5 := id rfl
@[simp] theorem R_6 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 6 = v6 := id rfl
@[simp] theorem R_7 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 7 = v7 := id rfl
@[simp] theorem R_8 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 8 = v8 := id rfl
@[simp] theorem R_9 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 9 = v9 := id rfl
@[simp] theorem R_10 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} : R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b 10 = v10 := id rfl

@[simp] theorem set_R_0 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 0 x = R x v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_1 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 1 x = R v0 x v2 v3 v4 v5 v6 v7 v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_2 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 2 x = R v0 v1 x v3 v4 v5 v6 v7 v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_3 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 3 x = R v0 v1 v2 x v4 v5 v6 v7 v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_4 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 4 x = R v0 v1 v2 v3 x v5 v6 v7 v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_5 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 5 x = R v0 v1 v2 v3 v4 x v6 v7 v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_6 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 6 x = R v0 v1 v2 v3 v4 v5 x v7 v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_7 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 7 x = R v0 v1 v2 v3 v4 v5 v6 x v8 v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_8 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 8 x = R v0 v1 v2 v3 v4 v5 v6 v7 x v9 v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_9 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 9 x = R v0 v1 v2 v3 v4 v5 v6 v7 v8 x v10 b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
@[simp] theorem set_R_10 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 x : UInt64} {b : Nat → UInt64} : set (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) 10 x = R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 x b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl

/-- The registers after a branch whose paths met again. -/
def Rite (c : Prop) [Decidable c] (r1 r2 : Nat → UInt64) : Nat → UInt64 := fun i => if c then r1 i else r2 i
@[simp] theorem Rite_R {c : Prop} [Decidable c] {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : UInt64} {b : Nat → UInt64} :
    Rite c (R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b) (R w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 b) = R (if c then v0 else w0) (if c then v1 else w1) (if c then v2 else w2) (if c then v3 else w3) (if c then v4 else w4) (if c then v5 else w5) (if c then v6 else w6) (if c then v7 else w7) (if c then v8 else w8) (if c then v9 else w9) (if c then v10 else w10) b := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => simp [Rite, R]

theorem start_R (a b : UInt64) : set (set (fun _ => 0) 1 a) 10 b = R 0 a 0 0 0 0 0 0 0 0 b (fun _ => 0) := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl

theorem R_self (r : Nat → UInt64) : R (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (r 10) r = r := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl

/-- Two paths from a branch that meet again at `J` (lean-svm's `nextCursor`, a `min`, …) as one run: the registers,
frames and memory at `J` are the one path's or the other's as the branch went. A run is then stepped once past
the branch, not once per path. -/
theorem halts_join {is : Array Insn} {c : Prop} {_ : Decidable c} {reg : Nat → UInt64} {fr : List Frame} {env : SvmState}
    {o : Out} {a b J : Nat} {r1 r2 : Nat → UInt64} {f1 f2 : List Frame} {e1 e2 : SvmState}
    (h : Halts is ⟨reg, if c then a else b, fr, env⟩ o)
    (h1 : c → Halts is ⟨reg, a, fr, env⟩ o → Halts is ⟨r1, J, f1, e1⟩ o)
    (h2 : ¬c → Halts is ⟨reg, b, fr, env⟩ o → Halts is ⟨r2, J, f2, e2⟩ o) :
    Halts is ⟨Rite c r1 r2, J, if c then f1 else f2, if c then e1 else e2⟩ o := by
  by_cases hc : c
  · have e : Rite c r1 r2 = r1 := funext fun i => by simp [Rite, hc]
    simp only [e, hc, ite_true] at h ⊢; exact h1 hc h
  · have e : Rite c r1 r2 = r2 := funext fun i => by simp [Rite, hc]
    simp only [e, hc, ite_false] at h ⊢; exact h2 hc h

/-- A call that returned, with the callee's scratch registers r1..r5 (and those past r10) unknown. -/
theorem returns_R {is : Array Insn} {f : Frame} {fs : List Frame} {v : UInt64} {env : SvmState} {o : Out}
    (h : Returns is f fs v env o) : ∃ (t1 t2 t3 t4 t5 : UInt64) (b : Nat → UInt64),
      Halts is ⟨R v t1 t2 t3 t4 t5 f.r6 f.r7 f.r8 f.r9 f.r10 b, f.ret, fs, env⟩ o := by
  obtain ⟨r, e0, e6, e7, e8, e9, e10, h⟩ := h
  exact ⟨r 1, r 2, r 3, r 4, r 5, r, by rw [← e0, ← e6, ← e7, ← e8, ← e9, ← e10, R_self]; exact h⟩


/-- The slow helper reads no memory. Its result depends on the three
arguments alone, even if the compiler spilled a register to the stack. -/
theorem slow_choice (a b d : UInt64) :
    (∃ q, ∀ p s, Kit.MD.mulDiv128Slow a b d p s = .ok () (s.writeU64 p q)) ∨
    (∀ p s, Kit.MD.mulDiv128Slow a b d p s = .err Err.arithmeticOverflow s) := by
  unfold Kit.MD.mulDiv128Slow
  simp only [bind, SolanaM.require]
  split
  · exact Or.inl ⟨_, fun _ _ => rfl⟩
  · split
    · exact Or.inl ⟨_, fun _ _ => rfl⟩
    · exact Or.inr fun _ _ => rfl

/-- The source's mulDiv128Slow, run where its stack pointer has moved: the same run. -/
theorem slow_sp (a b d p x : UInt64) (s : SvmState) :
    Kit.MD.mulDiv128Slow a b d p { s with stackSp := x } =
      match Kit.MD.mulDiv128Slow a b d p s with
      | .ok u s' => .ok u { s' with stackSp := x }
      | .err e s' => .err e { s' with stackSp := x } := by
  unfold Kit.MD.mulDiv128Slow
  simp only [rawStoreU64, bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail]
  split
  · rfl
  · split <;> rfl

/-- mulDiv128Slow fails only with the overflow error. -/
theorem slow_err {a b d p e : UInt64} {s s' : SvmState} (h : Kit.MD.mulDiv128Slow a b d p s = .err e s') :
    e = Err.arithmeticOverflow := by
  unfold Kit.MD.mulDiv128Slow at h
  simp only [rawStoreU64, bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail] at h
  split at h
  · cases h
  · split at h <;> cases h; rfl

/-- A branch, split: only at the instruction to go to (`split at h` would split any `if` in the registers). -/
theorem halts_pc_ite {is : Array Insn} {c : Prop} {_ : Decidable c} {r : Nat → UInt64} {a b : Nat} {f : List Frame}
    {e : SvmState} {o : Out} (h : Halts is ⟨r, if c then a else b, f, e⟩ o) :
    (c ∧ Halts is ⟨r, a, f, e⟩ o) ∨ (¬c ∧ Halts is ⟨r, b, f, e⟩ o) := by
  by_cases hc : c
  · exact .inl ⟨hc, by simpa [hc] using h⟩
  · exact .inr ⟨hc, by simpa [hc] using h⟩

set_option hygiene false in
/-- The branch at `h`, split. -/
def splitTac : TacticM Unit := do
  runT `(tactic| (have h' := halts_pc_ite h; clear h; rcases h' with ⟨hc, h⟩ | ⟨hc, h⟩))
  let mut acc := #[]
  for g in ← getUnsolvedGoals do
    setGoals [g]
    runT `(tactic| try simp only [hc, ite_true, ite_false, not_false_eq_true] at h)
    acc := acc ++ (← getUnsolvedGoals)
  setGoals acc.toList

set_option hygiene false in
/-- One instruction of the build, at `h`. -/
def stepTac : TacticM Unit := do
  runT `(tactic| (rw [halts_iff] at h; simp [step, load, store,
    Src.get, alu64, mov32_ones, jumpTaken, syscall, sysSha256, sysGetClock, sysMemcmp] at h))
  -- a path that would fault (a division by zero): what avoids it
  let ty ← withMainContext do
    let some d := (← getLCtx).findFromUserName? `h | return none
    pure (some (← instantiateMVars d.type))
  if let some ty := ty then
    if ty.isAppOf ``And then runT `(tactic| obtain ⟨hc, h⟩ := h)
    else if !(ty.isAppOf ``Halts || ty.isAppOf ``Eq || ty.isAppOf ``False) then
      if let some c := ty.find? (fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars) then
        let (g1, g2) ← (← getMainGoal).byCases (c.getArg! 1) `hc
        let mut gs := []
        for g in [g1.mvarId, g2.mvarId] do
          setGoals [g]
          runT `(tactic| try simp [hc] at h)
          gs := gs ++ (← getUnsolvedGoals)
        setGoals gs

/-- `h : Halts is ⟨_, pc, _, _⟩ o`: its `pc` (a numeral, or `none` while a branch is not yet split). -/
def haltsPc : TacticM (Option (Option Nat)) := withMainContext do
  let some d := (← getLCtx).findFromUserName? `h | return none
  let ty ← instantiateMVars d.type
  unless ty.isAppOfArity ``Halts 3 do return none
  let m := ty.getArg! 1
  unless m.isAppOfArity ``Mach.mk 4 do return none
  return some (m.getArg! 1).nat?

/-- `if s.readU8 c = 255 then … else …`: lean-svm's `nextCursor` (is the account a duplicate?). -/
def isCursor (e : Expr) : Bool :=
  e.isAppOfArity ``ite 5 && (e.getArg! 1).isAppOfArity ``Eq 3 &&
    ((e.getArg! 1).getArg! 1).isAppOfArity ``SvmState.readU8 2 &&
    ((e.getArg! 1).getArg! 2).isAppOfArity ``OfNat.ofNat 3

/-- In `h`, each register that a joined branch left as lean-svm's `nextCursor` (`if s.readU8 c = 255 then …`) becomes a variable `c` with `hj : (if …) = c`, so that terms stay small. -/
def genIte : TacticM Unit := withMainContext do
  let some d := (← getLCtx).findFromUserName? `h | return
  let ty ← instantiateMVars d.type
  unless ty.isAppOfArity ``Halts 3 do return
  let m := ty.getArg! 1
  unless m.isAppOfArity ``Mach.mk 4 do return
  let r := m.getArg! 0
  unless r.isAppOfArity ``R 12 do return
  let vs := r.getAppArgs.filter isCursor
  if vs.isEmpty then return
  let args := vs.toList.eraseDups.toArray.map fun v => { expr := v, xName? := `c, hName? := `hj : GeneralizeArg }
  let (_, _, g) ← (← getMainGoal).generalizeHyp args #[d.fvarId]
  replaceMainGoal [g]

set_option hygiene false in
/-- Step every goal's run until it exits (or reaches `stop`): account walks by their `SkipLoopAt` facts,
branches that meet again (`joins`: branch ↦ meeting point) by `halts_join`, other branches split. -/
partial def symGoals (loops : Array (Nat × Term × Name)) (calls : Array (Nat × Term × Term)) (joins : Array (Nat × Nat)) (stop : Option Nat) : TacticM Unit := do
  let mut acc := #[]
  for g in ← getUnsolvedGoals do
    setGoals [g]
    symOne
    acc := acc ++ (← getUnsolvedGoals)
  setGoals acc.toList
where
  symOne : TacticM Unit := do
    match ← haltsPc with
    | none => return
    | some none => splitTac; symGoals loops calls joins stop
    | some (some pc) =>
      if stop == some pc then return
      if let some (_, sl, dl) := calls.find? (·.1 == pc) then
        -- a call into lean-svm's mulDiv128Slow: what Kit's copy of its source returns
        runT `(tactic| have h' := slow_call $sl $dl (by simp) h)
        runT `(tactic| clear h)
        withMainContext do
          let some d := (← getLCtx).findFromUserName? `h' | throwError "slow_call"
          -- The last argument of Returns.of is the call. Share its result across
          -- the source and build even when their stack contents differ.
          let call := (← instantiateMVars d.type).getAppArgs.back!
          unless call.isAppOfArity ``Kit.MD.mulDiv128Slow 5 do throwError "unexpected slow call"
          let args := call.getAppArgs
          let choice := mkApp3 (mkConst ``slow_choice) args[0]! args[1]! args[2]!
          let g ← (← getMainGoal).assert `choice (← inferType choice) choice
          let (_, g) ← g.intro1P
          replaceMainGoal [g]
        runT `(tactic| rcases choice with ⟨q, hm⟩ | hm <;> simp only [hm, Returns.of] at h' <;>
          obtain ⟨_, _, _, _, _, _, h⟩ := returns_R h')
        runT `(tactic| all_goals try simp only at h)
        symGoals loops calls joins stop
      else if let some (_, l, ``ZeroLoopAt) := loops.find? (·.1 == pc) then
        -- lean-svm's zeroWords loop: the memory `zw`, in one step
        runT `(tactic| have h' := zero_loop $l (by decide) _ _ _ h)
        runT `(tactic| clear h)
        runT `(tactic| obtain ⟨_, _, h⟩ := h')
        runT `(tactic| simp only [Nat.reduceAdd, R_0, R_1, R_2, R_3, R_4, R_5, R_6, R_7, R_8, R_9, R_10,
          set_R_0, set_R_1, set_R_2, set_R_3, set_R_4, set_R_5, set_R_6, set_R_7, set_R_8, set_R_9, set_R_10] at h)
        symOne
      else if let some (_, l, ``NextCallAt) := loops.find? (·.1 == pc) then
        -- a call of the compiled `nextCursor`: its result, a cursor variable
        runT `(tactic| have h' := next_call $l (by decide) _ _ _ (by simp) h)
        runT `(tactic| clear h)
        runT `(tactic| obtain ⟨_, _, h⟩ := h')
        runT `(tactic| simp only [R_0, R_1, R_2, R_3, R_4, R_5, R_6, R_7, R_8, R_9, R_10, set_R_0, set_R_1, set_R_2,
          set_R_3, set_R_4, set_R_5, set_R_6, set_R_7, set_R_8, set_R_9, set_R_10, nextAcc, Nat.reduceAdd] at h)
        genIte
        symOne
      else if let some (_, l, ``SkipCallFact) := loops.find? (·.1 == pc) then
        -- lean-svm's walk calling `nextCursor`: as one step
        runT `(tactic| have h' := skip_call ($l).1 ($l).2 (by decide) _ _ _ (by simp) h)
        runT `(tactic| clear h)
        runT `(tactic| obtain ⟨_, _, _, _, hs, h⟩ := h')
        runT `(tactic| try simp only [R_0, R_1, R_2, R_3, R_4, R_5, R_6, R_7, R_8, R_9, R_10] at hs)
        runT `(tactic| try simp only [set_R_0, set_R_1, set_R_2, set_R_3, set_R_4, set_R_5, set_R_6, set_R_7, set_R_8,
          set_R_9, set_R_10] at h)
        symOne
      else if let some (_, l, ``InvokeAt) := loops.find? (·.1 == pc) then
        -- a call of another program: its code and memory as variables, with the call they came from (`hI`)
        runT `(tactic| have h' := invoke_step $l h)
        runT `(tactic| clear h)
        runT `(tactic| obtain ⟨_, _, hI, h⟩ := h')
        runT `(tactic| simp only [set_R_0, Nat.reduceAdd] at h)
        runT `(tactic| simp only [R_1, R_2, R_3, R_4, R_5] at hI)
        runT `(tactic| cpi_reads at hI)
        symOne
      else if let some (_, l, ``KeyEqAt) := loops.find? (·.1 == pc) then
        -- lean-svm's key comparison: its flag, `keyEqB`, in one step
        runT `(tactic| have h' := key_eq $l (by decide) h)
        runT `(tactic| clear h)
        runT `(tactic| obtain ⟨_, _, _, _, _, h⟩ := h')
        runT `(tactic| simp only [Nat.reduceAdd, UInt64.add_zero, R_0, R_1, R_2, R_3, R_4, R_5, R_6, R_7, R_8, R_9, R_10,
          set_R_0, set_R_1, set_R_2, set_R_3, set_R_4, set_R_5, set_R_6, set_R_7, set_R_8, set_R_9, set_R_10] at h)
        symOne
      else if let some (_, l, k) := loops.find? (·.1 == pc) then
        if k == ``SkipLoop2At then
          runT `(tactic| have h' := skip_loop_set2 $l (by decide) (by decide) (by decide) _ _ _ h)
        else
          runT `(tactic| have h' := skip_loop_set $l (by decide) (by decide) (by decide) _ _ _ h)
        runT `(tactic| clear h)
        runT `(tactic| obtain ⟨_, _, hs, h⟩ := h')
        runT `(tactic| try simp only [R_0, R_1, R_2, R_3, R_4, R_5, R_6, R_7, R_8, R_9, R_10] at hs)
        symOne
      else if let some (_, j) := joins.find? (·.1 == pc) then
        stepTac
        let s ← saveState
        try join j catch _ => s.restore; symGoals loops calls joins stop; return
        symOne
      else
        stepTac; symGoals loops calls joins stop
  join (j : Nat) : TacticM Unit := do
    let J := Syntax.mkNumLit (toString j)
    let n ← mkFreshUserName `j
    let hole (s : String) : TacticM Term := do `(?$(mkIdent (n.appendAfter s)))
    runT `(tactic| have h' := halts_join (J := $J) (r1 := $(← hole "r1")) (f1 := $(← hole "f1"))
      (e1 := $(← hole "e1")) (r2 := $(← hole "r2")) (f2 := $(← hole "f2")) (e2 := $(← hole "e2")) h
      (fun _ h => $(← hole "g1")) (fun _ h => $(← hole "g2")))
    let mut rest := #[]
    for g in ← getGoals do
      let tag ← g.getTag
      if tag == n.appendAfter "g1" || tag == n.appendAfter "g2" then
        setGoals [g]
        symGoals loops calls joins (some j)
        let [g'] ← getUnsolvedGoals | throwError "the paths from a branch do not meet at {j}"
        setGoals [g']
        runT `(tactic| exact h)
      else rest := rest.push g
    setGoals (← rest.filterM fun g => not <$> g.isAssigned).toList
    runT `(tactic| (clear h; have h := h'; clear h'))
    runT `(tactic| try simp only [Rite_R, ite_self] at h)
    genIte


syntax "auto_sym " "[" term,* "]" "[" (num " => " num),* "]" (" calls " "[" (term:max term:max),* "]")?
  (" until " num)? : tactic
elab_rules : tactic
  | `(tactic| auto_sym [$ls,*] [$[$bs => $js],*] $[calls [$[$ss $ds],*]]? $[until $u]?) => do
    let cs ← ((ss.getD #[]).zip (ds.getD #[])).mapM fun (sl, dl) => do
      let ty ← instantiateMVars (← inferType (← Term.elabTerm sl none))
      let some q := (ty.getArg! 1).nat? | throwError "not a SlowAt fact: {sl}"
      return (q, (⟨sl⟩ : Term), (⟨dl⟩ : Term))
    let loops ← ls.getElems.mapM fun l => do
      let ty ← instantiateMVars (← inferType (← Term.elabTerm l none))
      let some pc := (ty.getArg! 1).nat? | throwError "not a SkipLoopAt, KeyEqAt or ZeroLoopAt fact: {l}"
      return (pc, (⟨l⟩ : Term), ty.getAppFn.constName?.getD .anonymous)
    symGoals loops cs (bs.zip js |>.map fun (b, j) => (b.getNat, j.getNat)) (u.map (·.getNat))

/-- `Refines Built.b src`, by `auto_sym` from the build's entry, then `src_leaf` at each exit. With ` laid_out`,
`RefinesOn InputLaidOut`; with ` cpi_calls` (a build that calls other programs), `RefinesOn (fun env => InputLaidOut env ∧
CpiSeesContents env.cpiHandler)`. -/
syntax "refine_auto " ident ident "[" term,* "]" "[" (num " => " num),* "]" (" calls " "[" (term:max term:max),* "]")?
  (" laid_out")? (" cpi_calls")? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| refine_auto $b $ns [$ls,*] [$[$bs => $js],*] $[calls [$[$ss $ds],*]]? $[laid_out%$lo]? $[cpi_calls%$cp]?) => do
    let entry := mkIdent (`Spec.Built ++ (b.getId.appendAfter "_entry"))
    let insns := mkIdent (`Spec.Built ++ (b.getId.appendAfter "_insns"))
    let ss := ss.getD #[]; let ds := ds.getD #[]
    let start ← match lo.isSome, cp.isSome with
      | _, true => `(tactic| (apply refinesOn_of_halts; intro env env' r0 hl hP h; obtain ⟨hP, hH⟩ := hP))
      | true, _ => `(tactic| (apply refinesOn_of_halts; intro env env' r0 hl hP h))
      | _, _ => `(tactic| (apply refines_of_halts; intro env env' r0 hl h))
    `(tactic| ($start:tactic; have hsp := hl.2; clear hl
               simp only [start, $entry:ident, start_R] at h; rw [$insns:ident] at h
               auto_sym [$ls,*] [$[$bs => $js],*] calls [$[$ss $ds],*]
               all_goals (obtain ⟨rfl, rfl⟩ := h; src_leaf $ns)))

end Spec
