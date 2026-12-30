# Centering the tape preserves and reflects injectivity and surjectivity

Fix positive integers $d,n,k$, sites $\mathbb Z^d$, alphabet $\Sigma=\{0,\ldots,n-1\}$ and state set $Q=\{1,\ldots,k\}$. A moving-head machine acts by a finite local rule on configurations $(x,q,h)$ consisting of a tape $x:\mathbb Z^d\to\Sigma$, state $q\in Q$ and head position $h\in\mathbb Z^d$.

Write $C(x,q,h)=(u,q)$, where $u(i)=x(h+i)$. The moving-tape map $S$ associated to a moving-head machine $T$ is $S(x,q)=C(T(x,q,0))$: after the step the new head is the origin.

For every such $T$, the map $T$ is injective if and only if $S$ is injective, and $T$ is surjective if and only if $S$ is surjective. This includes $n=1$.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Configurations and translation shifts](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/group-configurations.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

None.

## Expansion

Separate the description of the fibres of $C$ as simultaneous translations of tape and head from the bijection induced by $T$ between each fibre and its image fibre. Distinguish properties of an individual map from injectivity of the correspondence between machines.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf): Section 2.2, Definition 2.13 and Proposition 2.14, p. 12; Section 2.1, Definition 2.1, p. 6.
