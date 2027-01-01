# Injectivity and reversibility for moving-tape machines

Fix positive integers $d,n,k$, sites $\mathbb Z^d$, alphabet $\Sigma=\{0,\ldots,n-1\}$ and state set $Q=\{1,\ldots,k\}$. A moving-head machine acts by a finite local rule on configurations $(x,q,h)$ consisting of a tape $x:\mathbb Z^d\to\Sigma$, state $q\in Q$ and head position $h\in\mathbb Z^d$.

Write $C(x,q,h)=(u,q)$, where $u(i)=x(h+i)$. The moving-tape map $S$ associated to a moving-head machine $T$ is $S(x,q)=C(T(x,q,0))$: after the step the new head is the origin. Give $\Sigma^{\mathbb Z^d}\times Q$ the product topology of discrete factors and the uniform product probability measure $\mu$: the state and all tape symbols are independent and uniform. A prescribed state and prescribed symbols on a finite set $F$ have joint probability $1/(k n^{|F|})$.

For a moving-tape machine $S$, the following conditions are equivalent:

1. $S$ is injective.
2. $S$ is surjective.
3. $S$ has a two-sided inverse given by a moving-tape machine.
4. For every Borel set $B$, $\mu(S^{-1}(B))=\mu(B)$, where $S^{-1}(B)$ denotes a preimage.
5. For every Borel set $B$, $\mu(S(B))=\mu(B)$.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Configurations and translation shifts](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/group-configurations.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Finite patterns and cylinders](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/finite-patterns-and-cylinders.md)

## Proof depends on

- [Centering the tape preserves and reflects injectivity and surjectivity](centering-preserves-injectivity-and-surjectivity.md)
- [Bijective moving-head machines have finite local inverses](bijective-moving-head-machines-have-finite-local-inverses.md)

## Expansion

Separate the finite partition into cylinders on which the rule acts by a fixed rewrite and translation from the disjointness and coverage criteria for their images. Keep preservation under preimages distinct from preservation under direct images.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf): Theorem 2.19 and its proof, p. 14; Corollary 2.5, p. 9, Definition 2.13 and Proposition 2.14, p. 12, and Section 2.3, pp. 13–14.
