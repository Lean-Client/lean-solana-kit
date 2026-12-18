//! Offline synthetic accounts only. No live RPC or transfers.
use litesvm::{types::TransactionResult, LiteSVM};
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::{InstructionError, Transaction, TransactionError};

fn account(owner: Address, lamports: u64, data: Vec<u8>) -> Account {
    Account {
        owner,
        lamports,
        data,
        executable: false,
        rent_epoch: 0,
    }
}
fn put(d: &mut [u8], off: usize, n: u64) {
    d[off..off + 8].copy_from_slice(&n.to_le_bytes());
}
fn send(
    svm: &mut LiteSVM,
    payer: &Keypair,
    holder: &Keypair,
    program: Address,
    keys: [Address; 4],
    signed: bool,
    op: Vec<u8>,
) -> TransactionResult {
    let accounts = keys
        .iter()
        .enumerate()
        .map(|(i, k)| AccountMeta::new_readonly(*k, i == 2 && signed))
        .collect();
    let ix = Instruction {
        program_id: program,
        accounts,
        data: op,
    };
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let signers = if signed {
        vec![payer, holder]
    } else {
        vec![payer]
    };
    let tx = Transaction::new(&signers, msg, svm.latest_blockhash());
    let result = svm.send_transaction(tx);
    svm.expire_blockhash();
    result
}
fn assert_rejected(result: TransactionResult, expected: InstructionError, label: &str) {
    let failure = result.expect_err(label);
    assert_eq!(
        failure.err,
        TransactionError::InstructionError(0, expected),
        "{label}: expected the canary instruction to reject the fixture"
    );
}

#[test]
fn read_only_account_canary() {
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(
        program,
        std::env::var("NATIVE_POOL_CANARY_ELF").expect("compiled ELF required"),
    )
    .unwrap();
    let payer = Keypair::new();
    let holder = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    svm.airdrop(&holder.pubkey(), 10_000_000).unwrap();
    let pool = Address::new_unique();
    let pos = Address::new_unique();
    let vault = Address::new_unique();
    let mint = Address::new_unique();
    let authority = Address::new_unique();
    let token_owner = Address::from([8; 32]);
    let keys = [pool, pos, holder.pubkey(), vault];
    let mut pd = vec![0; 160];
    pd[..8].copy_from_slice(b"LPOOL001");
    pd[8..40].copy_from_slice(mint.as_ref());
    pd[40..72].copy_from_slice(vault.as_ref());
    pd[72..104].copy_from_slice(authority.as_ref());
    for (i, n) in [10_000_000, 1000, 500, 30, 20, 25, 0]
        .into_iter()
        .enumerate()
    {
        put(&mut pd, 104 + i * 8, n);
    }
    let mut hd = vec![0; 80];
    hd[..8].copy_from_slice(b"LPOS0001");
    hd[8..40].copy_from_slice(pool.as_ref());
    hd[40..72].copy_from_slice(holder.pubkey().as_ref());
    put(&mut hd, 72, 10);
    let mut vd = vec![0; 72];
    vd[..32].copy_from_slice(mint.as_ref());
    vd[32..64].copy_from_slice(authority.as_ref());
    put(&mut vd, 64, 550);
    let p = account(program, 10_001_000, pd.clone());
    let h = account(program, 10_000_000, hd.clone());
    let v = account(token_owner, 10_000_000, vd.clone());
    svm.set_account(pool, p.clone()).unwrap();
    svm.set_account(pos, h.clone()).unwrap();
    svm.set_account(vault, v.clone()).unwrap();
    let snapshot = |s: &LiteSVM| keys.map(|k| s.get_account(&k).unwrap());
    let before = snapshot(&svm);
    send(&mut svm, &payer, &holder, program, keys, true, vec![0]).expect("valid observation");
    assert_eq!(snapshot(&svm), before);
    for (signed, op, expected, label) in [
        (
            false,
            vec![0],
            InstructionError::MissingRequiredSignature,
            "holder is not a signer",
        ),
        (
            true,
            vec![1],
            InstructionError::InvalidInstructionData,
            "unexpected opcode",
        ),
        (
            true,
            vec![0, 0],
            InstructionError::InvalidInstructionData,
            "unexpected instruction length",
        ),
    ] {
        assert_rejected(
            send(&mut svm, &payer, &holder, program, keys, signed, op),
            expected,
            label,
        );
        assert_eq!(snapshot(&svm), before, "{label}: fixture accounts changed");
    }
    // Synthetic fixture validation, never a live account or a custody operation.
    let mut invalid = v.clone();
    put(&mut invalid.data, 64, 549);
    svm.set_account(vault, invalid).unwrap();
    let b = snapshot(&svm);
    assert_rejected(
        send(&mut svm, &payer, &holder, program, keys, true, vec![0]),
        InstructionError::InvalidAccountData,
        "short vault balance",
    );
    assert_eq!(snapshot(&svm), b);
    svm.set_account(vault, v.clone()).unwrap();
    let mut invalid = p.clone();
    invalid.lamports -= 1;
    svm.set_account(pool, invalid).unwrap();
    let b = snapshot(&svm);
    assert_rejected(
        send(&mut svm, &payer, &holder, program, keys, true, vec![0]),
        InstructionError::InvalidAccountData,
        "short pool balance",
    );
    assert_eq!(snapshot(&svm), b);
    svm.set_account(pool, p.clone()).unwrap();
    // Overflow fixtures (review): an unchecked wrapping sum would match the
    // vault amount, but the checked additions must reject with
    // ArithmeticOverflow and leave every inspected account unchanged.
    for (tokens, vault_amount, label) in [
        (u64::MAX, 49, "tokens plus claims overflows"),
        (u64::MAX - 30, 19, "adding retired overflows"),
    ] {
        let mut overflow_pool = p.clone();
        put(&mut overflow_pool.data, 120, tokens);
        let mut overflow_vault = v.clone();
        put(&mut overflow_vault.data, 64, vault_amount);
        svm.set_account(pool, overflow_pool).unwrap();
        svm.set_account(vault, overflow_vault).unwrap();
        let b = snapshot(&svm);
        assert_rejected(
            send(&mut svm, &payer, &holder, program, keys, true, vec![0]),
            InstructionError::ArithmeticOverflow,
            label,
        );
        assert_eq!(snapshot(&svm), b, "{label}: fixture accounts changed");
        svm.set_account(pool, p.clone()).unwrap();
        svm.set_account(vault, v.clone()).unwrap();
    }
    let mut overflow_pool = p.clone();
    put(&mut overflow_pool.data, 104, u64::MAX);
    put(&mut overflow_pool.data, 112, 10_001_001);
    svm.set_account(pool, overflow_pool).unwrap();
    let b = snapshot(&svm);
    assert_rejected(
        send(&mut svm, &payer, &holder, program, keys, true, vec![0]),
        InstructionError::ArithmeticOverflow,
        "floor plus sol overflows",
    );
    assert_eq!(snapshot(&svm), b);
    svm.set_account(pool, p).unwrap();
    send(&mut svm, &payer, &holder, program, keys, true, vec![0]).expect("valid observation");
    assert_eq!(snapshot(&svm), before);
    println!("PASS native pool read-only canary: accepted and rejected synthetic observations preserve account bytes and lamports");
}
