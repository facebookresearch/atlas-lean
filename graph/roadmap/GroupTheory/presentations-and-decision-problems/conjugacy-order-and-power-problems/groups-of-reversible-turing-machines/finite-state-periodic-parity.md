# Independent parities on finitely many periodic tape spaces

Let $d,k\ge 1$ and $n\ge 2$ be integers. Use the full tape space $\Sigma^{\mathbb Z^d}$ with $\Sigma=\{0,\ldots,n-1\}$ and states $Q=\{1,\ldots,k\}$. A reversible finite-state machine is a reversible machine that never changes the tape. Use its moving-tape action on pairs of a tape and a state, recentering the tape at the head after each step. For each integer $t\ge 2$ let $P_t$ be the finite set of tapes invariant under translation by every vector in $t\mathbb Z^d$; the least periods need not be $t$. Let $\varepsilon_t(T)$ be the sign of the permutation induced by the centered machine $T$ on $P_t\times Q$.

For each integer $m\ge 2$, the homomorphism from the group of these centered machines to $\{1,-1\}^{m-1}$ given by $T\mapsto(\varepsilon_2(T),\ldots,\varepsilon_m(T))$ is surjective.

## Depends on

- [Finite State Machines](reversible-finite-state-automata.md)
- [Reversible Machines](reversible-turing-machine-group.md)
- [Configurations and translation shifts](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/group-configurations.md)
- [Sign of a permutation of a finite set](../../../permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-permutation.md)
- [Multiplication-preserving maps and group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

- [The two machine models are isomorphic for a nontrivial full shift](moving-head-and-moving-tape-isomorphism.md)
- [Finite patterns and cylinders](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/finite-patterns-and-cylinders.md), for the tapes on which an involution moves the head
- [The sign of a product of $k$ transpositions is $(-1)^k$](../../../permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-product-of-transpositions.md), for the sign of this involution on periodic tapes

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf): Proof of Theorem 3.5, pp. 16–17, specifically the finite restrictions of the parity homomorphism; Definition 3.3, p. 16, and Corollary 2.18, p. 13. Signs are written multiplicatively here.
