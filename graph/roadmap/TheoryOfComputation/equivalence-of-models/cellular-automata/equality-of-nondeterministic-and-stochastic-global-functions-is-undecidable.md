# Equality of non-deterministic and stochastic global functions is undecidable in dimension at least two

Fix an integer $d\ge2$ and a finite nonempty state set $Q$. Consider two [stochastic cellular automata](stochastic-cellular-automata-and-global-functions.md) on $Q^{\mathbb Z^d}$; their finite nonempty random-symbol sets, neighbourhoods and local functions may differ. Both of the following decision problems are undecidable:

1. whether their non-deterministic global functions $N_{F_1}$ and $N_{F_2}$ are equal;
2. whether their stochastic global functions $S_{F_1}$ and $S_{F_2}$ are equal.

For the reduction, given a deterministic cellular automaton $F$ on $Q^{\mathbb Z^d}$, form the stochastic automaton $G(c,s)=F(s)$ with random-symbol set $Q$, and compare it with the white-noise automaton $W(c,s)=s$. Then $N_G=N_W$ exactly when $F$ is surjective, while $S_G=S_W$ exactly when $F_*\nu_Q=\nu_Q$, again exactly when $F$ is surjective. The two equalities are separate problems: the stochastic conclusion uses probability measures, not only reachable-image sets.

## Depends on

- [Stochastic cellular automata and their global functions](stochastic-cellular-automata-and-global-functions.md)
- [Surjectivity is equivalent to preserving the uniform configuration measure](cellular-automaton-surjective-iff-preserves-uniform-measure.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Surjectivity of cellular automata is undecidable in every fixed dimension at least two](cellular-automaton-surjectivity-undecidable-in-dimension-at-least-two.md)

## Sources

- P. Arrighi, N. Schabanel and G. Theyssier, "Stochastic Cellular Automata: Correlations, Decidability and Simulations", *Fundamenta Informaticae* 126(2–3):121–156, 2013, doi:[10.3233/FI-2013-875](https://doi.org/10.3233/FI-2013-875); read as arXiv:1304.7185v2: Theorem 4.1, its proof and Corollary 4.2.
