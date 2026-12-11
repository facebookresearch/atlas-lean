# An étale ring map is weakly étale

Let $A$ be a commutative ring with identity and $B$ a commutative unital $A$-algebra. If $B$ is étale over $A$, then it is weakly étale over $A$: both $A\to B$ and $B\otimes_A B\to B$ are flat, where the second arrow is multiplication.

## Sources

- B. Bhatt and P. Scholze, [*The pro-étale topology for schemes*](https://arxiv.org/pdf/1309.1198v2), arXiv:1309.1198v2 (17 December 2014), Proposition 2.3.3(1) and the first paragraph of its proof, p. 12, which treats an étale map before passing to filtered colimits.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.WeaklyEtale.instOfEtale](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Weakly.lean#L53 "Algebra.WeaklyEtale.instOfEtale").
