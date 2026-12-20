use std::ops::RangeInclusive;
use std::sync::OnceLock;

use lean_xmss::internals::*;
use lean_xmss::*;

/// The key the eras split: `2^16` leaves, 64 nodes at level 10.
const B: u32 = 16;
const SEED: SecretKey = [0x5a; SECRET_KEY_LEN];

fn key() -> &'static LeanXmssExpandedSecretKey {
    static KEY: OnceLock<LeanXmssExpandedSecretKey> = OnceLock::new();
    KEY.get_or_init(|| LeanXmssExpandedSecretKey::pruned(&SEED, B).unwrap())
}

/// Era `k` of `2^e` leaves.
fn era(e: u32, k: u32) -> RangeInclusive<LeafIndex> {
    let first = u64::from(k) << e;
    first as LeafIndex..=(first + (1 << e) - 1) as LeafIndex
}

fn message(at: LeafIndex) -> Message {
    std::array::from_fn(|i| (i as u32 * 5 + at) as u8)
}

/// The byte count of an era of `2^e` leaves: two leaf ranges, `2^(e - 10)` nodes and `32 - e` siblings.
fn era_len(e: u32) -> usize {
    16 + ((1 << (e - 10)) + LOG_LIFETIME - e as usize) * N
}

/// An era loaded from its bytes has the key's public key and signs at its leaves as the key does, byte for byte, and
/// its signatures verify. Eras of `2^10` to `2^16` leaves (the whole key), first, middle and last. The era's own
/// bytes and the bytes of an era inside it are the key's.
#[test]
fn era_signs_as_the_key() {
    let (sk, pk) = (key(), key().public_key());
    for (e, k) in [(10, 0), (10, 63), (12, 0), (12, 7), (12, 15), (13, 5), (16, 0)] {
        let era = era(e, k);
        let bytes = sk.era_to_bytes(era.clone()).unwrap();
        assert_eq!(bytes.len(), era_len(e), "{era:?}");
        let era_sk = LeanXmssExpandedSecretKey::from_era_bytes(&SEED, &pk, &bytes).unwrap();
        assert_eq!(era_sk.public_key(), pk, "{era:?}");
        assert_eq!(era_sk.leaf_indices(), era, "{era:?}");
        assert_eq!(era_sk.cache_to_bytes(), bytes, "{era:?}");
        let (first, last) = (*era.start(), *era.end());
        for at in [first, first + 1, first + (1 << (e - 1)) + 3, last] {
            let signed = sign(&era_sk, &message(at), at);
            assert_eq!(signed, sign(sk, &message(at), at), "at {at}");
            assert!(verify(&pk, &message(at), &signed), "at {at}");
        }
    }
    let era_sk = LeanXmssExpandedSecretKey::from_era_bytes(&SEED, &pk, &sk.era_to_bytes(era(13, 5)).unwrap()).unwrap();
    assert_eq!(era_sk.era_to_bytes(era(12, 10)), sk.era_to_bytes(era(12, 10)));
    assert_eq!(era_sk.era_to_bytes(era(10, 47)), sk.era_to_bytes(era(10, 47)));
    assert_eq!(era_sk.era_to_bytes(era(12, 9)), None);
    assert_eq!(era_sk.era_to_bytes(era(14, 2)), None);
}

/// An era refuses every leaf outside it: `try_sign` gives none, `sign` panics.
#[test]
fn era_refuses_leaves_outside() {
    let (sk, pk) = (key(), key().public_key());
    let era = era(12, 7);
    let era_sk = LeanXmssExpandedSecretKey::from_era_bytes(&SEED, &pk, &sk.era_to_bytes(era.clone()).unwrap()).unwrap();
    for at in [0, era.start() - 1, era.end() + 1, (1 << B) - 1, 1 << B, LeafIndex::MAX] {
        assert_eq!(try_sign(&era_sk, &message(at), at), None, "at {at}");
        let signed = std::panic::catch_unwind(|| sign(&era_sk, &message(at), at));
        assert!(signed.is_err(), "at {at}");
    }
    let at = *era.start();
    assert_eq!(try_sign(&era_sk, &message(at), at), Some(sign(sk, &message(at), at)));
    assert_eq!(try_sign(sk, &message(1 << B), 1 << B), None);
}

/// A changed byte in an era's nodes, its siblings (one below `b`, one a surrogate above it) or its header gives no
/// key, nor does a cut or extended era, a wrong public key or a wrong seed.
#[test]
fn tampered_era_is_refused() {
    let (sk, pk) = (key(), key().public_key());
    let bytes = sk.era_to_bytes(era(12, 7)).unwrap();
    let load = |bytes: &[u8]| LeanXmssExpandedSecretKey::from_era_bytes(&SEED, &pk, bytes).is_some();
    assert!(load(&bytes));
    let siblings = 16 + 4 * N;
    let at_level = |level: usize| siblings + (level - 12) * N;
    let header = [0, 4, 8, 12];
    for at in [
        16,
        siblings - 1,
        siblings,
        at_level(15) + 7,
        at_level(16),
        bytes.len() - 1,
    ]
    .into_iter()
    .chain(header)
    {
        let mut changed = bytes.clone();
        changed[at] ^= 1;
        assert!(!load(&changed), "byte {at}");
    }
    let with_header = |key: RangeInclusive<LeafIndex>, era: RangeInclusive<LeafIndex>| {
        let ends = [key.start(), key.end(), era.start(), era.end()];
        let mut out: Vec<u8> = ends.iter().flat_map(|i| i.to_le_bytes()).collect();
        out.extend(&bytes[16..]);
        out
    };
    let key_leaves = 0..=(1 << B) - 1;
    assert!(load(&with_header(key_leaves.clone(), era(12, 7))));
    assert!(!load(&with_header(key_leaves.clone(), era(12, 6))));
    assert!(!load(&with_header(key_leaves.clone(), era(12, 16))));
    assert!(!load(&with_header(
        key_leaves.clone(),
        7 << 12 | 1024..=(8 << 12) + 1023
    )));
    assert!(!load(&with_header(0..=(1 << (B + 1)) - 1, era(12, 7))));
    assert!(!load(&with_header(1..=(1 << B) - 1, era(12, 7))));
    assert!(!load(&bytes[..bytes.len() - 1]));
    assert!(!load(&bytes[..bytes.len() - N]));
    assert!(!load(&[&bytes[..], &[0]].concat()));
    assert!(!load(&[&bytes[..], &[0; N]].concat()));
    assert!(!load(&bytes[..15]));
    for at in [0, PUB_KEY_SIZE - 1] {
        let mut other = pk.to_bytes();
        other[at] ^= 1;
        let other = LeanXmssPublicKey::from_bytes(&other);
        assert!(
            LeanXmssExpandedSecretKey::from_era_bytes(&SEED, &other, &bytes).is_none(),
            "byte {at}"
        );
    }
    let mut seed = SEED;
    seed[0] ^= 1;
    assert!(LeanXmssExpandedSecretKey::from_era_bytes(&seed, &pk, &bytes).is_none());
}

/// No era that is not `2^e` aligned leaves, `e` from 10, inside the key.
#[test]
fn era_must_be_an_aligned_era_of_the_key() {
    let sk = key();
    assert_eq!(sk.era_to_bytes(era(9, 0)), None);
    assert_eq!(sk.era_to_bytes(1024..=3071), None);
    assert_eq!(sk.era_to_bytes(0..=3071), None);
    assert_eq!(sk.era_to_bytes(era(12, 16)), None);
    assert_eq!(sk.era_to_bytes(era(17, 0)), None);
    assert_eq!(sk.era_to_bytes(0..=LeafIndex::MAX), None);
    assert_eq!(sk.era_to_bytes(RangeInclusive::new(5, 4)), None);
    let small = LeanXmssExpandedSecretKey::pruned(&SEED, 9).unwrap();
    assert_eq!(small.era_to_bytes(era(10, 0)), None);
}

/// An era from a key's cached nodes ([`LeanXmssKeyContext::era_to_bytes`]) is the key's. A wrong node count gives
/// none.
#[test]
fn era_from_cached_nodes_is_the_keys() {
    let sk = key();
    let ctx = LeanXmssKeyContext::pruned(&SEED, B).unwrap();
    let cache = sk.cache_to_bytes();
    let nodes: Vec<Digest> = cache[8..].as_chunks::<N>().0.to_vec();
    for (e, k) in [(10, 5), (12, 7), (16, 0)] {
        assert_eq!(
            ctx.era_to_bytes(&nodes, era(e, k)),
            sk.era_to_bytes(era(e, k)),
            "{e} {k}"
        );
    }
    assert_eq!(ctx.era_to_bytes(&nodes[1..], era(12, 7)), None);
    assert_eq!(ctx.era_to_bytes(&nodes, era(12, 16)), None);
}

/// The full key over a made-up level 10 (node `j` the first bytes of `j`'s hash, but the seed's above the leaves it
/// signs at), split in eras of `2^25` leaves: the first, a middle and the last era load under its public key and sign
/// as the key loaded from its cache, at their first and last leaves.
#[test]
fn eras_of_the_full_key() {
    let ctx = LeanXmssKeyContext::pruned(&SEED, LOG_LIFETIME as u32).unwrap();
    let mut level: Vec<Digest> = (0..ctx.cached_nodes())
        .map(|j| keccak256::hash(&j.to_le_bytes())[..N].try_into().unwrap())
        .collect();
    let eras = [0, 77, 127].map(|k| era(25, k));
    for at in eras.iter().flat_map(|era| [*era.start(), *era.end()]) {
        let j = at >> 10;
        level[j as usize] = ctx.subtree_root(j);
    }
    let pk = ctx.assemble(&level).unwrap();
    let full = LeanXmssExpandedSecretKey::from_cache_bytes(&SEED, &pk, &ctx.cache_to_bytes(&level)).unwrap();
    for era in eras {
        let bytes = ctx.era_to_bytes(&level, era.clone()).unwrap();
        assert_eq!(bytes.len(), era_len(25));
        assert_eq!(full.era_to_bytes(era.clone()).as_ref(), Some(&bytes));
        let era_sk = LeanXmssExpandedSecretKey::from_era_bytes(&SEED, &pk, &bytes).unwrap();
        assert_eq!(era_sk.leaf_indices(), era);
        for at in [*era.start(), *era.end()] {
            let signed = sign(&era_sk, &message(at), at);
            assert_eq!(signed, sign(&full, &message(at), at), "at {at}");
            assert!(verify(&pk, &message(at), &signed), "at {at}");
        }
        let at = era.start().wrapping_sub(1);
        assert_eq!(try_sign(&era_sk, &message(at), at), None);
    }
}
