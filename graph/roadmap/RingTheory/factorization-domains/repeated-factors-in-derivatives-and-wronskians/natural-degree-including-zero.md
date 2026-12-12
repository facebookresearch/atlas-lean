# The radical bound for natural degrees includes the zero polynomial

Let $k$ be a field with decidable equality. Write $d(f)$ for the natural-number degree of $f\in k[X]$: it is the usual degree when $f\ne0$, and $d(0)=0$. Let $r(f)$ be the product of the distinct monic irreducible factors of a nonzero $f$, with $r(f)=1$ for constants, including zero. Then for every $f$,

$$d(r(f))\leq d(f).$$

In particular, for $f=0$ both sides are $0$: the left side is the degree of the constant $1$, while the right uses the convention for the zero polynomial.

## Sources

- J. Baek and S. Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (27 August 2024), Definition 1, p. 2, and the paragraph following the normalized-factor construction on p. 6, for the radical and its value on constants. The natural-degree inequality, including its zero case, is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [natDegree_radical_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Radical.lean#L33 "natDegree_radical_le").
