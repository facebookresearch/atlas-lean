# Polynomials distinguished at an ideal

Let $I$ be an ideal of a commutative ring $A$ with identity. A polynomial $P\in A[X]$
is **distinguished at $I$** when its leading coefficient is $1$ and each coefficient
$[X^j]P$ with $j<\operatorname{natdeg}(P)$ belongs to $I$. Here the natural degree
of the zero polynomial is $0$. There is no positive-degree condition: in degree zero
the condition on lower coefficients is empty. Neither a proper ideal nor a nonzero
ring is required; in the zero ring the leading coefficient $0$ is also $1$.

## Sources

- Jesse Elliott, *Factoring formal power series over principal ideal domains*, Trans. Amer. Math. Soc. 366 (2014), no. 8, 3997–4019. In [arXiv:1107.4860v4](https://arxiv.org/pdf/1107.4860v4), §1, p. 2, the definition of a Weierstrass polynomial uses its degree. The natural-degree convention, including the zero ring, is that of the Mathlib definition below.
- Pinned formal statement: [Polynomial.IsDistinguishedAt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Eisenstein/Distinguished.lean#L30 "Polynomial.IsDistinguishedAt").
