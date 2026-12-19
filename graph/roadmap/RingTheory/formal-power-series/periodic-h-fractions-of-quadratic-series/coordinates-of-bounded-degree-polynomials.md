# Coefficient coordinates for polynomials of bounded degree

Let $R$ be a semiring with identity, not necessarily commutative, and let $x$ commute with the coefficients. For an integer $n\ge0$, let $V_n$ be the left $R$-submodule of $R[x]$ consisting of zero and the polynomials of degree less than $n$. Taking coefficients in positions $0,\ldots,n-1$ is an $R$-linear isomorphism

$$
V_n\longrightarrow R^{\{0,\ldots,n-1\}}.
$$

Its inverse sends $(a_i)_{0\le i<n}$ to $\sum_{i=0}^{n-1}a_ix^i$. For $n=0$ the index set is empty and $V_0=\{0\}$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Polynomial.degreeLTEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Basic.lean#L114-L122), with [`Polynomial.mem_degreeLT`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Basic.lean#L87-L88) for the domain.
