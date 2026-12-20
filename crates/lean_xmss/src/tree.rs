//! The Merkle tree over the `2^32` one-time keys. A key pruned at `b` has the leaves `0..2^b`. On each level from `b`
//! to 31, node `1` is a surrogate: a node derived from the seed, in place of the missing subtree.

#[cfg(feature = "alloc")]
use core::ops::RangeInclusive;

#[cfg(feature = "alloc")]
use crate::scheme::pruned_leaves;
use crate::*;

/// The lowest level a [`Tree`] stores, whose nodes each have `2^10` leaves under them.
pub(crate) const CACHED_LEVEL: usize = 10;

/// The Merkle node at height `level` and index `j`: `Th(P, ADRSc(TREE, 0, level, j), left | right)`.
pub fn node(pp: &PublicParam, level: usize, j: u32, children: &[Digest; 2]) -> Digest {
    th_digests(pp, &node_adrs(level, j), children)
}

/// The address of node `j` at `level`.
pub fn node_adrs(level: usize, j: u32) -> Adrs {
    adrs(ADRS_TREE, 0, level as u32, j)
}

/// The root that `leaf`, at leaf index `e`, and its `path` reach.
pub(crate) fn tree_fold(pp: &PublicParam, e: LeafIndex, leaf: Digest, path: &[Digest]) -> Digest {
    keccak256::path_fold(leaf, e as usize, path, |level, j, children| {
        node(pp, level, j as u32, children)
    })
}
// `e as usize` keeps every bit of a leaf index.
const _: () = assert!(usize::BITS >= LeafIndex::BITS);

/// The index of the node of `level` above `leaf`.
pub(crate) fn above(leaf: LeafIndex, level: usize) -> u32 {
    (u64::from(leaf) >> level) as u32
}

/// Node `j` of `level`: `nodes[j - first]` if it exists, else the surrogate.
#[cfg(feature = "alloc")]
fn node_or_surrogate(pp: &PublicParam, seed: &SecretKey, nodes: &[Digest], first: u32, level: usize, j: u32) -> Digest {
    let real = j.checked_sub(first).and_then(|k| nodes.get(k as usize));
    real.copied().unwrap_or_else(|| surrogate(pp, seed, level, j))
}

/// The surrogate node `j` of `level`: the first `n` bytes of SHAKE256 of `P | ADRSc(SURROGATE, 0, level, j) | S`.
#[cfg(feature = "alloc")]
pub(crate) fn surrogate(pp: &PublicParam, seed: &SecretKey, level: usize, j: u32) -> Digest {
    let mut out = [[0; N]];
    secrets(pp, seed, &adrs(ADRS_SURROGATE, 0, level as u32, j), &mut out);
    out[0]
}

/// Levels `from..=to`, built up from `base`: the nodes of level `from`, starting at node `first`.
#[cfg(feature = "alloc")]
fn levels(
    pp: &PublicParam,
    seed: &SecretKey,
    first: u32,
    from: usize,
    to: usize,
    base: Vec<Digest>,
) -> Vec<Vec<Digest>> {
    let mut levels = vec![base];
    for level in from + 1..=to {
        let below = levels.last().unwrap();
        let (first_below, first) = (first >> (level - 1 - from), first >> (level - from));
        let child = |c| node_or_surrogate(pp, seed, below, first_below, level - 1, c);
        // As `node` computes them, one batch per level.
        let nodes = (first..first + below.len().div_ceil(2) as u32)
            .map(|j| (node_adrs(level, j), [child(2 * j), child(2 * j + 1)]));
        levels.push(th_many(pp, Vec::from_iter(nodes).into_iter()));
    }
    levels
}

/// The number of nodes at [`CACHED_LEVEL`]: `2^(b - CACHED_LEVEL)`, at least 1.
#[cfg(feature = "alloc")]
pub(crate) fn cached_nodes(b: u32) -> usize {
    1 << (b as usize).saturating_sub(CACHED_LEVEL)
}

/// Levels `0..=CACHED_LEVEL` under the [`CACHED_LEVEL`] node above `leaf`.
#[cfg(feature = "alloc")]
pub(crate) fn subtree(pp: &PublicParam, seed: &SecretKey, b: u32, leaf: LeafIndex) -> Vec<Vec<Digest>> {
    let first = above(leaf, CACHED_LEVEL) << CACHED_LEVEL;
    let base = wots_public_leaves(pp, seed, first, 1 << (b as usize).min(CACHED_LEVEL));
    levels(pp, seed, first, 0, CACHED_LEVEL, base)
}

/// `e` of an era: `2^e` leaves from a multiple of `2^e`, `e` at least [`CACHED_LEVEL`]. `None` for any other range.
#[cfg(feature = "alloc")]
fn era_level(era: &RangeInclusive<LeafIndex>) -> Option<usize> {
    let (first, last) = (u64::from(*era.start()), u64::from(*era.end()));
    let len = (last + 1).checked_sub(first)?;
    let e = len.trailing_zeros() as usize;
    (len.is_power_of_two() && e >= CACHED_LEVEL && first % len == 0).then_some(e)
}

/// The tree of a key pruned at `b`, or of one era of it. Level `CACHED_LEVEL + k` is `upper[k]`, from node
/// `first >> k`. For the whole key `upper` reaches the root. For an era it stops at the era's root, and `siblings`
/// holds that node's sibling on each level above.
#[cfg(feature = "alloc")]
pub(crate) struct Tree {
    pub(crate) b: u32,
    first: u32,
    upper: Vec<Vec<Digest>>,
    siblings: Vec<Digest>,
}

#[cfg(feature = "alloc")]
impl Tree {
    pub(crate) fn build(pp: &PublicParam, seed: &SecretKey, b: u32) -> Self {
        let cached = (0..cached_nodes(b) as u32)
            .map(|j| subtree(pp, seed, b, j << CACHED_LEVEL)[CACHED_LEVEL][0])
            .collect();
        Self::over(pp, seed, b, cached)
    }

    /// The tree over `cached`, its nodes at [`CACHED_LEVEL`].
    pub(crate) fn over(pp: &PublicParam, seed: &SecretKey, b: u32, cached: Vec<Digest>) -> Self {
        let upper = levels(pp, seed, 0, CACHED_LEVEL, LOG_LIFETIME, cached);
        Self {
            b,
            first: 0,
            upper,
            siblings: Vec::new(),
        }
    }

    /// The tree over the bytes of [`Self::cached`]. `None` if the node count is wrong.
    pub(crate) fn load(pp: &PublicParam, seed: &SecretKey, b: u32, cached: &[u8]) -> Option<Self> {
        let (cached, []) = cached.as_chunks::<N>() else {
            return None;
        };
        (cached.len() == cached_nodes(b)).then(|| Self::over(pp, seed, b, cached.to_vec()))
    }

    /// The tree of `era`, an era of `2^e` leaves of the key pruned at `b`, over `bytes`: its `2^(e - 10)` nodes at
    /// [`CACHED_LEVEL`], then its root's `32 - e` siblings from level `e` up. `None` if `era` is not an era of the
    /// key or the byte count is wrong.
    pub(crate) fn load_era(
        pp: &PublicParam,
        seed: &SecretKey,
        b: u32,
        era: &RangeInclusive<LeafIndex>,
        bytes: &[u8],
    ) -> Option<Self> {
        let e = era_level(era)?;
        let (digests, []) = bytes.as_chunks::<N>() else {
            return None;
        };
        let count = 1 << (e - CACHED_LEVEL);
        if era.end() > pruned_leaves(b)?.end() || digests.len() != count + LOG_LIFETIME - e {
            return None;
        }
        let (nodes, siblings) = digests.split_at(count);
        let first = above(*era.start(), CACHED_LEVEL);
        Some(Self {
            b,
            first,
            upper: levels(pp, seed, first, CACHED_LEVEL, e, nodes.to_vec()),
            siblings: siblings.to_vec(),
        })
    }

    /// Whether the tree is one era, not the whole key's.
    pub(crate) fn is_era(&self) -> bool {
        self.upper.len() <= LOG_LIFETIME - CACHED_LEVEL
    }

    /// The bytes of `era` for [`Self::load_era`], after the key's and the era's leaf indices. `None` if `era` is not
    /// an era inside the tree's leaves.
    pub(crate) fn era_to_bytes(
        &self,
        pp: &PublicParam,
        seed: &SecretKey,
        era: RangeInclusive<LeafIndex>,
    ) -> Option<Vec<u8>> {
        let e = era_level(&era)?;
        let leaves = self.leaves();
        if era.start() < leaves.start() || era.end() > leaves.end() {
            return None;
        }
        let at = (above(*era.start(), CACHED_LEVEL) - self.first) as usize;
        let nodes = &self.upper[0][at..at + (1 << (e - CACHED_LEVEL))];
        let mut out = crate::keygen::cache_bytes(self.b, &[]);
        out.extend([era.start().to_le_bytes(), era.end().to_le_bytes()].as_flattened());
        out.extend(nodes.as_flattened());
        for level in e..LOG_LIFETIME {
            out.extend(self.sibling(pp, seed, level, *era.start()));
        }
        Some(out)
    }

    /// The nodes at [`CACHED_LEVEL`].
    pub(crate) fn cached(&self) -> &[Digest] {
        &self.upper[0]
    }

    /// The root: the top of `upper`, folded up with the siblings.
    pub(crate) fn root(&self, pp: &PublicParam) -> Digest {
        let top = self.upper.len() - 1;
        let (mut value, mut j) = (self.upper[top][0], self.first >> top);
        for (level, sibling) in (CACHED_LEVEL + top..).zip(&self.siblings) {
            let children = if j % 2 == 0 {
                [value, *sibling]
            } else {
                [*sibling, value]
            };
            (value, j) = (node(pp, level + 1, j / 2, &children), j / 2);
        }
        value
    }

    /// The leaf indices the tree holds the nodes of: the key's `0..=2^b - 1`, or the era's.
    pub(crate) fn leaves(&self) -> RangeInclusive<LeafIndex> {
        let first = u64::from(self.first) << CACHED_LEVEL;
        let last = first + ((self.upper[0].len() as u64) << CACHED_LEVEL) - 1;
        let last = last.min(u64::from(
            *pruned_leaves(self.b).expect("a key's b is at most 32").end(),
        ));
        first as LeafIndex..=last as LeafIndex
    }

    /// The sibling of the node of `level` above `leaf`, one of the tree's leaves, for `level` from [`CACHED_LEVEL`].
    fn sibling(&self, pp: &PublicParam, seed: &SecretKey, level: usize, leaf: LeafIndex) -> Digest {
        let k = level - CACHED_LEVEL;
        match k.checked_sub(self.upper.len() - 1) {
            None => node_or_surrogate(pp, seed, &self.upper[k], self.first >> k, level, above(leaf, level) ^ 1),
            Some(i) => self.siblings[i],
        }
    }

    /// The path of `leaf`, one of the tree's leaves.
    pub(crate) fn path(&self, pp: &PublicParam, seed: &SecretKey, leaf: LeafIndex) -> [Digest; LOG_LIFETIME] {
        let lower = subtree(pp, seed, self.b, leaf);
        core::array::from_fn(|level| match level.checked_sub(CACHED_LEVEL) {
            None => {
                let first = above(leaf, CACHED_LEVEL) << (CACHED_LEVEL - level);
                node_or_surrogate(pp, seed, &lower[level], first, level, above(leaf, level) ^ 1)
            }
            Some(_) => self.sibling(pp, seed, level, leaf),
        })
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    /// Node `j` of `level`, computed directly: real if a leaf below `2^b` is under it, else a surrogate.
    fn by_the_rule(pp: &PublicParam, seed: &SecretKey, b: u32, level: usize, j: u32) -> Digest {
        if u64::from(j) > ((1u64 << b) - 1) >> level {
            node_or_surrogate(pp, seed, &[], 0, level, j)
        } else if level == 0 {
            crate::wots::tests::one_key_leaf(pp, seed, j)
        } else {
            let child = |c| by_the_rule(pp, seed, b, level - 1, c);
            node(pp, level, j, &[child(2 * j), child(2 * j + 1)])
        }
    }

    /// `Tree::build` gives the same root as `by_the_rule`, for `b` below, at and above [`CACHED_LEVEL`].
    #[test]
    fn root_follows_the_rule() {
        let seed = [5; 32];
        for b in [0, 1, 3, 10, 11] {
            let (pp, _) = key_values(&seed, &(0..=((1u64 << b) - 1) as LeafIndex));
            let root = Tree::build(&pp, &seed, b).root(&pp);
            assert_eq!(root, by_the_rule(&pp, &seed, b, LOG_LIFETIME, 0), "b = {b}");
        }
    }
}
