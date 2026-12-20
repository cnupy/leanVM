//! A key built in parts: each node of level 10 on its own, on any thread and in any order, then the levels
//! above, folded one node at a time. The parts give the key and cache `LeanXmssExpandedSecretKey::pruned` gives.

use core::ops::RangeInclusive;

use crate::scheme::pruned_leaves;
use crate::*;

/// What building a key's parts needs: the seed, `b` and the public parameter, not `SK.prf`. Dropping it wipes the
/// seed (best effort).
pub struct LeanXmssKeyContext {
    seed: SecretKey,
    pp: PublicParam,
    b: u32,
}

impl Drop for LeanXmssKeyContext {
    fn drop(&mut self) {
        wipe(&mut self.seed);
    }
}

impl LeanXmssKeyContext {
    /// The context of the key of `seed` pruned at `b`, the leaf indices `0..2^b`. `None` if `b > 32`.
    pub fn pruned(seed: &SecretKey, b: u32) -> Option<Self> {
        let (pp, mut sk_prf) = key_values(seed, &pruned_leaves(b)?);
        wipe(&mut sk_prf);
        Some(Self { seed: *seed, pp, b })
    }

    /// The public parameter, the public key's first bytes.
    pub fn public_param(&self) -> PublicParam {
        self.pp
    }

    /// The number of nodes at level 10: `2^(b - 10)`, at least 1.
    pub fn cached_nodes(&self) -> u32 {
        cached_nodes(self.b) as u32
    }

    /// Node `j` at level 10: the root of the subtree over the leaf indices `2^10 j..2^10 (j + 1)`, a
    /// surrogate in place of each subtree with none below `2^b`. Hashes `2^min(b, 10)` one-time keys.
    ///
    /// # Panics
    ///
    /// When `j` is not below [`Self::cached_nodes`].
    pub fn subtree_root(&self, j: u32) -> Digest {
        assert!(j < self.cached_nodes(), "node {j} is not on the cached level");
        subtree(&self.pp, &self.seed, self.b, j << CACHED_LEVEL)[CACHED_LEVEL][0]
    }

    /// A fold of the nodes at level 10 into the public key.
    pub fn fold(&self) -> LeanXmssRootFold<'_> {
        LeanXmssRootFold {
            ctx: self,
            pushed: 0,
            left: [[0; N]; LOG_LIFETIME - CACHED_LEVEL],
            waiting: 0,
            root: None,
        }
    }

    /// The public key over `cached`, the nodes at level 10 in order. `None` if their count is wrong.
    pub fn assemble(&self, cached: &[Digest]) -> Option<LeanXmssPublicKey> {
        let mut fold = self.fold();
        cached.iter().for_each(|node| fold.push(node));
        fold.finish()
    }

    /// The cache of the key over `cached`, which `LeanXmssExpandedSecretKey::from_cache_bytes` loads.
    pub fn cache_to_bytes(&self, cached: &[Digest]) -> Vec<u8> {
        cache_bytes(self.b, cached)
    }

    /// One era of the key over `cached`, which `LeanXmssExpandedSecretKey::from_era_bytes` loads: see
    /// `LeanXmssExpandedSecretKey::era_to_bytes`. `None` if the count of `cached` is wrong or `era` is not an era of
    /// the key. Holds the tree from level 10 up: twice `cached`.
    pub fn era_to_bytes(&self, cached: &[Digest], era: RangeInclusive<LeafIndex>) -> Option<Vec<u8>> {
        if cached.len() != cached_nodes(self.b) {
            return None;
        }
        Tree::over(&self.pp, &self.seed, self.b, cached.to_vec()).era_to_bytes(&self.pp, &self.seed, era)
    }
}

/// The leaf indices, then the nodes at level 10.
pub(crate) fn cache_bytes(b: u32, cached: &[Digest]) -> Vec<u8> {
    let leaves = pruned_leaves(b).expect("a key's b is at most 32");
    let mut out = [leaves.start().to_le_bytes(), leaves.end().to_le_bytes()].concat();
    out.extend(cached.as_flattened());
    out
}

/// The public key over the nodes at level 10, pushed in order. It holds at most one node per level.
pub struct LeanXmssRootFold<'a> {
    ctx: &'a LeanXmssKeyContext,
    pushed: u32,
    /// The left children still waiting for their sibling, the lowest last.
    left: [Digest; LOG_LIFETIME - CACHED_LEVEL],
    waiting: usize,
    root: Option<Digest>,
}

impl LeanXmssRootFold<'_> {
    /// Takes the next node at level 10, and each parent it completes.
    pub fn push(&mut self, node: &Digest) {
        let (pp, seed) = (&self.ctx.pp, &self.ctx.seed);
        let last = *pruned_leaves(self.ctx.b).expect("a key's b is at most 32").end();
        let (mut value, mut j) = (*node, self.pushed);
        self.pushed = self.pushed.saturating_add(1);
        if self.pushed > self.ctx.cached_nodes() {
            return;
        }
        for level in CACHED_LEVEL..LOG_LIFETIME {
            // A right child's sibling waits; a left child past the last leaf has a surrogate sibling.
            let children = if j % 2 == 1 {
                self.waiting -= 1;
                [self.left[self.waiting], value]
            } else if j == above(last, level) {
                [value, surrogate(pp, seed, level, j + 1)]
            } else {
                self.left[self.waiting] = value;
                self.waiting += 1;
                return;
            };
            (value, j) = (crate::node(pp, level + 1, j / 2, &children), j / 2);
        }
        self.root = Some(value);
    }

    /// The public key. `None` if the count of nodes pushed is not [`LeanXmssKeyContext::cached_nodes`].
    pub fn finish(self) -> Option<LeanXmssPublicKey> {
        (self.pushed == self.ctx.cached_nodes()).then_some(LeanXmssPublicKey {
            merkle_root: self.root?,
            public_param: self.ctx.pp,
        })
    }
}
