# Taking the radical does not increase the degree of a nonzero polynomial

Let $k$ be a field with decidable equality. For nonzero $f\in k[X]$, form $r(f)$ by taking one copy of each distinct monic irreducible factor and multiplying those copies. An empty product is $1$; set $r(0)=1$ as well.

If $f\ne0$, then $\deg r(f)\leq\deg f$. Here degree takes values in the natural numbers augmented by $-\infty$, with $\deg 0=-\infty$. The nonzero hypothesis matters for this convention: $r(0)=1$ has degree $0$, not $-\infty$.

## Sources

- J. Baek and S. Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (27 August 2024), Definition 1, p. 2, and the discussion of polynomial normalization and constants, p. 6, for the choice of factors and the value at zero. The degree bound is credited to the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [degree_radical_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Radical.lean#L30 "degree_radical_le").
