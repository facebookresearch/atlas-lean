# A moving-head machine is reversible exactly when it is bijective

Fix positive integers $d,n,k$, sites $\mathbb Z^d$, alphabet $\Sigma=\{0,\ldots,n-1\}$ and state set $Q=\{1,\ldots,k\}$. A moving-head machine acts by a finite local rule on configurations $(x,q,h)$ consisting of a tape $x:\mathbb Z^d\to\Sigma$, state $q\in Q$ and head position $h\in\mathbb Z^d$.

A moving-head machine $T$ is bijective on configurations if and only if it is reversible: some moving-head machine $U$ on the same configuration space satisfies $T\circ U=U\circ T=\mathrm{id}$. The inverse rule need not have the same windows as the original rule.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

None.

## Expansion

Separate the extension to tapes with an optional head from the characterization of the resulting maps as subshift endomorphisms fixing the headless configurations and taking no headed configuration to a headless one (Lemma 2.3 and Proposition 2.4). The inverse in the bijective case must itself be given by a finite local rule.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf): Corollary 2.5, p. 9; Definition 2.1, p. 6, and Lemma 2.3 and Proposition 2.4, pp. 7–9.
