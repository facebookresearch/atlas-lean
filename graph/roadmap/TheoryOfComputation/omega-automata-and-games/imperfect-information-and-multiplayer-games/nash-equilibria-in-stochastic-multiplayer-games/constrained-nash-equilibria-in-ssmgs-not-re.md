# Constrained Nash equilibria in simple stochastic multiplayer games are not recursively enumerable

Whether a Nash equilibrium with payoff inside given bounds exists in a stochastic multiplayer game is not recursively
enumerable, already for simple stochastic multiplayer games with ten players, for arbitrary as well as for pure strategy profiles.

Let NE and PureNE be the decision problems of
[stochastic multiplayer games and the constrained Nash equilibrium problem](stochastic-multiplayer-games-and-the-constrained.md): given a
finite initialised game $(\mathcal{G}, v_0)$ and rational thresholds $\vec{x}, \vec{y}$, is there a Nash equilibrium (for
PureNE, a pure one) with payoff at least $\vec{x}$ and at most $\vec{y}$, componentwise?

**Theorem (Ummels and Wojtczak).** Neither NE nor PureNE is recursively enumerable, and this holds already for simple stochastic multiplayer games
with $10$ players. In particular both problems are undecidable.

The number of players is fixed at $10$; the arena, the transition probabilities and the thresholds vary. The lower bound holds already for the qualitative variants, which ask whether some Nash equilibrium (for PureNE, some pure one) lets player $0$ win almost surely; they are the special cases of NE and PureNE with thresholds $\vec{x} = (1, 0, \dots, 0)$ and $\vec{y} = (1, \dots, 1)$.

## Remarks

The source's claims beyond the statement above.

For PureNE the source shows (Remark 4.11) undecidability already for $9$ players, by merging players $0$ and $1$ of the game built to prove Theorem 4.9. For Streett–Rabin and Muller objectives, the problems for positional and for stationary strategy profiles are decidable, in NP and in PSPACE respectively (Theorems 4.3 and 4.5), and PureFinNE is recursively enumerable (Section 4.4).

## Depends on

- [Stochastic multiplayer games and the constrained Nash equilibrium problem](stochastic-multiplayer-games-and-the-constrained.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Infinite two-counter computations reduce to Nash equilibria of simple stochastic multiplayer games](two-counter-reduction-to-nash-equilibria.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [The halting problem is not co-recognizable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-co-recognizable-halting.md)
- [Decidable predicates are recognizable by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable-2.md)
- [Recognizability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)

## Sources

- M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer games*, Logical Methods in Computer Science 7(3), paper 20, 2011, doi:[10.2168/LMCS-7(3:20)2011](https://doi.org/10.2168/LMCS-7(3:20)2011); read as arXiv:1109.4017v2, <https://arxiv.org/abs/1109.4017v2>, which is the published version: the problems NE and PureNE and the qualitative variant (Section 4, p. 19), Theorem 4.9 and its proof, a reduction from non-halting of deterministic two-counter machines (Section 4.3, pp. 26–31), Remark 4.11 (p. 31), Theorems 4.3 (p. 20) and 4.5 (p. 23), and the recursive enumerability of PureFinNE (Section 4.4, p. 32).
