# Aperiodic tile sets and infinite automaton semigroups

Let $\mathcal W$ be a [Wang tile set](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) that is $SW$-deterministic and admits no valid plane tiling invariant under a nonzero translation of $\mathbb Z^2$. Let $\mathcal T=\mathcal T(\mathcal W)=(Q,\Sigma,\delta)$ be its associated [automaton](automaton-semigroups.md), and let $\mathscr S(\mathcal T)$ be its generated semigroup. For $\xi\in\Sigma^\omega$, let $Q^{\ast}\circ\xi$ be the set of images of $\xi$ under all products of states for which they are defined.

The following are equivalent:

1. The semigroup $\mathscr S(\mathcal T)$ is infinite.
2. The tile set $\mathcal W$ admits a valid $\mathbb Z^2$-tiling.
3. There exists an infinite word $\xi\in\Sigma^\omega$ whose orbit $Q^{\ast}\circ\xi$ is infinite.

## Depends on

- [Wang tiles and valid tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Automaton semigroups and monoids](automaton-semigroups.md)

## Proof depends on

- [Finite automaton semigroups have uniformly bounded orbits](finite-automaton-semigroups-have-bounded-orbits.md)
- [Y-recurrent quadrant tilings and periodic plane tilings](y-recurrent-quadrant-tilings-and-periodic-tilings.md)
- [Compactness criterion for Wang tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)

## Expansion

- Define $CD$-determinism of a Wang tile set for $(C,D)\in\{(S,W),(S,E),(N,W),(N,E)\}$: each tile is determined by its colors on the $C$ and $D$ sides (D'Angeli, Rodaro and Wächter, §4, paragraph preceding Lemma 4.5).
- Define $\mathcal T(\mathcal W)$ with state set and alphabet equal to the finite color set of $\mathcal W$ and transition $t_W\xrightarrow{t_S/t_N}t_E$ for each tile $t\in\mathcal W$ (D'Angeli, Rodaro and Wächter, §4, construction preceding Lemma 4.5).
- Prove that $\mathcal W$ is $SW$-deterministic if and only if $\mathcal T(\mathcal W)$ is [deterministic](automaton-semigroups.md) (stated without proof in D'Angeli, Rodaro and Wächter, §4, Lemma 4.5).

## Sources

- D. D'Angeli, E. Rodaro and J. P. Wächter, "Automaton semigroups and groups: on the undecidability of problems related to freeness and finiteness", *Israel Journal of Mathematics* 237 (2020), 15–52, doi:10.1007/s11856-020-1972-5; read as arXiv:1712.07408v3, <https://arxiv.org/abs/1712.07408v3>: §4, the construction preceding Lemma 4.5, Lemma 4.5, and Proposition 4.6 with its proof.
