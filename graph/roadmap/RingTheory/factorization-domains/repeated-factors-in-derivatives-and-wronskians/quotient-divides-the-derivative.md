# The quotient by the radical divides the formal derivative

Let $k$ be a field with decidable equality. For nonzero $f\in k[X]$, form $r(f)$ by taking one copy of each distinct monic irreducible factor and multiplying those copies. An empty product is $1$; set $r(0)=1$ as well. Put $q(f)=f/r(f)$, the polynomial quotient, so $q(0)=0$.

For every $f\in k[X]$ there is a polynomial $h\in k[X]$ such that

$$f'=q(f)h,$$

where $f'$ denotes the formal derivative. There is no assumption that $f'$ is nonzero or that the characteristic of $k$ is zero. This specifies a divisor of $f'$, not the greatest common divisor of $f$ and $f'$.

## Sources

- J. Baek and S. Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (27 August 2024), §3, Lemma 1, p. 4, for nonzero input; the displayed divisibility theorem on p. 8 also allows the zero polynomial.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [divRadical_dvd_derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Radical.lean#L39 "divRadical_dvd_derivative").
