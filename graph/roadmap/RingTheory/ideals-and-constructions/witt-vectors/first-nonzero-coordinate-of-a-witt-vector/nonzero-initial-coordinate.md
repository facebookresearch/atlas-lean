# Every nonzero Witt vector is a Verschiebung iterate of a vector with nonzero first coordinate

Fix a prime $p$ and a commutative ring $R$ with identity. Let $x$ be a nonzero element of the $p$-typical Witt ring $W_p(R)$, and let $V$ denote the Verschiebung operator on Witt coordinates. There are an integer $n\geq0$ and a Witt vector $y\in W_p(R)$ such that

$$x=V^n(y)\qquad\text{and}\qquad y_0\ne0.$$

Here $y_0$ is coordinate zero of $y$ and $V^n$ is $n$ successive applications of $V$. No characteristic or non-zero-divisor assumption on $R$ is needed.

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1, 26 September 2014, Theorem 5.5, p. 16, for the convention that Verschiebung inserts a zero coordinate in the $p$-typical case. The existence assertion is credited to the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.verschiebung_nonzero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Domain.lean#L81 "WittVector.verschiebung_nonzero").
