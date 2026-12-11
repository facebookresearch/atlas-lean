# Weak étaleness of a homomorphism of commutative rings

Let $A\to B$ be a unital homomorphism of commutative rings. It is **weakly étale** if $B$ is flat as an $A$-module and is also flat as a $B\otimes_A B$-module via the multiplication homomorphism $\mu_{B/A}$. The latter action is given on pure tensors by $(b_1\otimes b_2)\cdot b=b_1b_2b$. No finite-presentation condition is included.

## Sources

- B. Bhatt and P. Scholze, [*The pro-étale topology for schemes*](https://arxiv.org/pdf/1309.1198v2), arXiv:1309.1198v2 (17 December 2014), Definition 2.3.1 and Remark 2.3.2, p. 11, for the two flatness requirements on a map of ordinary commutative rings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.WeaklyEtale](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Weakly.lean#L35 "Algebra.WeaklyEtale").
