use lean_xmss::internals::*;
use lean_xmss::*;

/// A key built in parts is the pruned key, for `b` below, at and above the cached level: the cached nodes, built in
/// reverse order, give its public key and cache, through `assemble` and through a fold fed one node at a time, and
/// the cache loads. A wrong node count gives no key.
#[test]
fn key_in_parts_is_the_pruned_key() {
    let seed = [0x42; SECRET_KEY_LEN];
    for b in [0, 3, 10, 11, 13] {
        let sk = LeanXmssExpandedSecretKey::pruned(&seed, b).unwrap();
        let pk = sk.public_key();
        let ctx = LeanXmssKeyContext::pruned(&seed, b).unwrap();
        assert_eq!(ctx.public_param(), *pk_public_param(&pk), "b = {b}");
        let count = ctx.cached_nodes();
        let mut nodes = vec![[0; N]; count as usize];
        for j in (0..count).rev() {
            nodes[j as usize] = ctx.subtree_root(j);
        }
        assert_eq!(ctx.assemble(&nodes), Some(pk), "b = {b}");
        let mut fold = ctx.fold();
        for node in &nodes {
            fold.push(node);
        }
        assert_eq!(fold.finish(), Some(pk), "b = {b}");
        let cache = ctx.cache_to_bytes(&nodes);
        assert_eq!(cache, sk.cache_to_bytes(), "b = {b}");
        assert!(LeanXmssExpandedSecretKey::from_cache_bytes(&seed, &pk, &cache).is_some());
        assert_eq!(ctx.assemble(&nodes[1..]), None, "b = {b}");
        assert_eq!(ctx.assemble(&[nodes.clone(), vec![[0; N]]].concat()), None, "b = {b}");
    }
    assert!(LeanXmssKeyContext::pruned(&seed, LOG_LIFETIME as u32 + 1).is_none());
}

/// Up to the full key, the fold of a made-up cached level gives the root the key's tree gives over it: the cache
/// loads under the folded public key, and not under another root.
#[test]
fn fold_is_the_tree_over_any_cached_level() {
    let seed = [0x17; SECRET_KEY_LEN];
    for b in [16, LOG_LIFETIME as u32] {
        let ctx = LeanXmssKeyContext::pruned(&seed, b).unwrap();
        let level: Vec<Digest> = (0..ctx.cached_nodes()).map(made_up_node).collect();
        let pk = ctx.assemble(&level).unwrap();
        let cache = ctx.cache_to_bytes(&level);
        assert!(
            LeanXmssExpandedSecretKey::from_cache_bytes(&seed, &pk, &cache).is_some(),
            "b = {b}"
        );
        let mut other = pk.to_bytes();
        other[PUB_KEY_SIZE - 1] ^= 1;
        let other = LeanXmssPublicKey::from_bytes(&other);
        assert!(
            LeanXmssExpandedSecretKey::from_cache_bytes(&seed, &other, &cache).is_none(),
            "b = {b}"
        );
    }
}

/// A made-up node: the first bytes of `j`'s hash.
fn made_up_node(j: u32) -> Digest {
    keccak256::hash(&j.to_le_bytes())[..N].try_into().unwrap()
}
