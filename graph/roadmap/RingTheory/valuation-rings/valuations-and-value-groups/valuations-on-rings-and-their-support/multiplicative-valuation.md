# Multiplicative valuations on a ring

Let $R$ be a ring with identity; its multiplication need not be commutative. Let $M$ be a commutative monoid with a total order and an absorbing zero which is its least element. Multiplying by a positive element of $M$ must preserve strict inequalities. An **$M$-valued valuation** on $R$ is a function $v:R\to M$ satisfying

$$
 v(0)=0,\qquad v(1)=1,\qquad v(xy)=v(x)v(y),\qquad v(x+y)\leq\max\{v(x),v(y)\}
$$

for every $x,y\in R$. No continuity is included, and the nonzero elements of $M$ need not have inverses.

## Sources

- Torsten Wedhorn, [*Adic Spaces*](https://arxiv.org/pdf/1910.05934v1), arXiv:1910.05934v1 (October 2019), Definition 1.22, p. 7, for the multiplicative convention on a commutative ring with target an ordered group enlarged by zero.
- Peter Scholze and Jared Weinstein, [*Berkeley Lectures on p-adic Geometry*](https://people.mpim-bonn.mpg.de/scholze/Berkeley.pdf), Annals of Mathematics Studies 207, author PDF of 27 March 2020, Definition 2.3.1, p. 13, for the four algebraic conditions on a continuous valuation. The present definition imposes no topology and allows a general ring and ordered value monoid.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Valuation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Basic.lean#L81 "Valuation").
