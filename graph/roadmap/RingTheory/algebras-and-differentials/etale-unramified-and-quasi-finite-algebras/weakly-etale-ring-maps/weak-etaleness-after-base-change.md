# Weak étaleness after arbitrary extension of scalars

Let $A\to B$ and $A\to C$ be unital maps of commutative rings, and suppose $A\to B$ is weakly étale. Give $C\otimes_A B$ its $C$-algebra structure through the first factor. Then the ring map $C\to C\otimes_A B$, $c\mapsto c\otimes 1$, is weakly étale. The change of scalars $A\to C$ need not be flat.

## Sources

- O. Gabber and L. Ramero, [*Almost Ring Theory*](https://arxiv.org/pdf/math/0201175v3), arXiv:math/0201175v3 (22 July 2002), Example 2.1.2(ii), p. 7, and Lemma 3.1.2(i), p. 39, applied in the classical limit to weakly étale maps; the change of base is arbitrary.
- B. Bhatt and P. Scholze, [*The pro-étale topology for schemes*](https://arxiv.org/pdf/1309.1198v2), arXiv:1309.1198v2 (17 December 2014), Lemma 4.1.6, p. 27, for stability under base change in the scheme formulation.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.WeaklyEtale.instTensorProduct](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Weakly.lean#L61 "Algebra.WeaklyEtale.instTensorProduct").
