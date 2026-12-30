# The two machine models are isomorphic for a nontrivial full shift

Let $d,k\ge 1$ and $n\ge 2$ be integers. Use the full tape space $\Sigma^{\mathbb Z^d}$ with $\Sigma=\{0,\ldots,n-1\}$ and states $Q=\{1,\ldots,k\}$. A moving-head machine $T$ acts by a finite local rule on triples $(x,q,h)$ of tape, state and head position. Write $C(x,q,h)=(u,q)$, where $u(i)=x(h+i)$. The moving-tape map $S$ associated to a moving-head machine $T$ is $S(x,q)=C(T(x,q,0))$: after the step the new head is the origin.

The assignment $T\mapsto S$ is an isomorphism from the monoid of moving-head machines to the monoid of moving-tape machines, both with composition as product. It restricts to an isomorphism of their groups of reversible machines. The hypothesis $n\ge 2$ is essential: on a one-symbol tape, centering forgets head translations.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Configurations and translation shifts](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/group-configurations.md)
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Multiplication-preserving maps and group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

- [Comp](../comp.md)
- [Is Local id](../is-local-id.md)

## Expansion

Separate the surjective homomorphism given by centering from the proof that two different head displacements can be distinguished on a nontrivial full shift. The latter step uses strong local aperiodicity (Lemma 2.17).

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf): Corollary 2.18 and Lemma 2.17, p. 13; Definition 2.13 and the paragraph after Proposition 2.14, p. 12; Corollary 2.6, p. 9.
