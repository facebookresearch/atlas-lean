# Recovering a Witt vector from its tail after initial zeros

Let $p$ be prime, let $R$ be a commutative ring with identity, and write $x=(x_0,x_1,\ldots)$ for the Witt coordinates of an element of the $p$-typical Witt ring $W_p(R)$. For a nonnegative integer $n$, form the tail $y\in W_p(R)$ by putting $y_j=x_{n+j}$ for every $j\geq0$.

If $x_i=0$ for every $i<n$, then $x=V^n(y)$. Here $V$ is Verschiebung, which inserts a zero at the start of the coordinate sequence, and $V^n$ denotes iteration, with $V^0$ the identity. The coordinate $x_n$ need not be nonzero.

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1, 26 September 2014, Theorem 5.5, p. 16, for the single Verschiebung coordinate shift on the $p$-typical index set. The stated recovery after $n$ initial zeros is the pinned result below.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.eq_iterate_verschiebung](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Domain.lean#L72 "WittVector.eq_iterate_verschiebung").
