# Bounded-height pebble subruns touch few output subtrees

Fix $k \ge 1$ and suppose a [pebble transducer with atoms](pebble-transducers-with-atoms.md) with at most $2k$ pebbles computes the [$k$-alternating square](alternating-square-on-atom-labelled-trees.md). On a fixed input, a subrun is a nonempty contiguous segment of the accepting run. The descendants of a configuration are the subsequent configurations strictly before the first one of no greater stack height (through the end if there is none). These descendant intervals are nested or disjoint and form a forest under immediate descent. Split the run at empty-stack configurations; there is at most one such configuration per dimension-zero state. Add a virtual root to each stretch of positive stack height. Within a stretch, the height of a subrun is the height in edges of the smallest rooted subtree containing it. A subrun *touches* an output subtree when it emits a symbol attributed to a node of that subtree in the output encoding.

For each $\ell \in \{1,\ldots,2k\}$ there are nonnegative integers $c(\ell)$ and $d(\ell)$, depending on the fixed transducer, with the following property. On an input tree of height $k$ whose labels are pairwise distinct atoms and whose nonleaves all have at least $d(\ell)$ children, any subrun of height $\ell$ within one such stretch touches at most $c(\ell)$ output subtrees of height $\ell-1$.

In the induction step, the two input subtrees rooted at the ordered pair labelling an output node are that output subtree's origin pair. Siblings share the first coordinate. Claim 3.7 shows that touching too many output subtrees forces arbitrarily large Cartesian squares of touched origin pairs. The [MSO witness bound](mso-square-of-pairs-has-common-witness.md) in Claim 3.8 gives one head position witnessing linearly many pairs in such a square. With the lower stack fixed, only one child subrun per state can have that head position. Some child subrun would therefore touch unboundedly many pairs, contradicting the preceding height bound.

## Depends on

- [Pebble transducers with atoms](pebble-transducers-with-atoms.md)
- [Alternating squaring of atom-labelled trees](alternating-square-on-atom-labelled-trees.md)

## Proof depends on

- [An MSO-definable square of pairs has one witness for linearly many pairs](mso-square-of-pairs-has-common-witness.md)

## Sources

- M. Bojańczyk, “On the growth rates of polyregular functions”, LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), Section 3.1.2, Lemma 3.6 and its proof.
