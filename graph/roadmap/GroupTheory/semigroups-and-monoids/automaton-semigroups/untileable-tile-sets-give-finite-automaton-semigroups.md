# Untileable tile sets give finite automaton semigroups

Let $T$ be a finite [NW-deterministic](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) [Wang tile set](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md), and let $\mathcal A_T$ be the [Mealy automaton of $T$](mealy-automaton-of-a-tile-set.md). If there is no [valid Wang tiling](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) $t:\mathbb Z^2\to T$, then the [automaton semigroup](automaton-semigroups.md) $\langle\mathcal A_T\rangle_+$ is finite. This includes the case $T=\varnothing$.

## Depends on

- [Wang tiles and valid tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Mealy automaton of a tile set](mealy-automaton-of-a-tile-set.md)
- [Automaton semigroups and monoids](automaton-semigroups.md)

## Proof depends on

- [Compactness criterion for Wang tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)

## Sources

- P. Gillibert, "The finiteness problem for automaton semigroups is undecidable", *International Journal of Algebra and Computation* 24 (2014), no. 1, 1–9, doi:10.1142/S0218196714500015; read as arXiv:1304.2295v2, <https://arxiv.org/abs/1304.2295v2>: Lemma 3.12 with its proof, Theorem 3.2, Definition 3.8 and Remark 3.10.
