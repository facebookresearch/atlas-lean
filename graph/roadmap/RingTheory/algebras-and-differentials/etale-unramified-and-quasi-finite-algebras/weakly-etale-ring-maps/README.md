# The two flatness conditions for weak étaleness

For a ring map $A\to B$, testing flatness of $B$ over $A$ and testing flatness of $B$ over $B\otimes_A B$ are different questions. Weak étaleness asks for both. The last two articles isolate what survives under base change or composition when one assumes only flatness of the multiplication maps.

## The two flatness conditions

- [The multiplication homomorphism from a tensor square](multiplying-the-tensor-factors.md)
- [Weak étaleness of a homomorphism of commutative rings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Weakly.lean#L35 "Algebra.WeaklyEtale")
- [An étale ring map is weakly étale](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Weakly.lean#L53 "Algebra.WeaklyEtale.instOfEtale")

## Weakly étale maps under base change and composition

- [Weak étaleness after arbitrary extension of scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Weakly.lean#L61 "Algebra.WeaklyEtale.instTensorProduct")
- [The composite of two weakly étale ring maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Weakly.lean#L78 "Algebra.WeaklyEtale.trans")

## The multiplication condition on its own

- [Flatness of the multiplication map after base change](flatness-of-the-base-changed-multiplication.md)
- [Flatness of the multiplication map for a tower of rings](flat-multiplication-in-a-tower.md)


## Sources

- B. Bhatt and P. Scholze, [*The pro-étale topology for schemes*](https://arxiv.org/pdf/1309.1198v2), arXiv:1309.1198v2 (17 December 2014), Definition 2.3.1, p. 11, and Proposition 2.3.3, p. 12, for the relative flatness conditions and étale examples.
- O. Gabber and L. Ramero, [*Almost Ring Theory*](https://arxiv.org/pdf/math/0201175v3), arXiv:math/0201175v3 (22 July 2002), Example 2.1.2(ii), p. 7, and Definition 3.1.1(iii)–(iv) and Lemma 3.1.2(i)–(ii), p. 39, for base change and composition of each condition in the ordinary-ring case.
