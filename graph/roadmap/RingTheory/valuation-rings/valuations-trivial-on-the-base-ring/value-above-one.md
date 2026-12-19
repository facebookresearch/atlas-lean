# Above value one the degree determines a polynomial value

Let $A$ be a commutative semiring, $B$ a unital ring with an $A$-algebra structure, and $\iota:A\to B$ its structure map. Let $v$ be a multiplicative nonarchimedean valuation on $B$ with values in a linearly ordered commutative group with zero. Suppose $v(\iota(a))=1$ for every nonzero $a\in A$. Suppose $w\in B$ satisfies $v(w)>1$. If $p\in A[X]$ is nonzero of degree $d$, then

$$v\bigl(p(w)\bigr)=v(w)^d,$$

where $p(w)$ is evaluated using $\iota$ on coefficients. Nonzero constant polynomials are included, with $d=0$; the hypothesis on $w$ is strict.

## Sources

- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), Universiteit Leiden, version of 23 September 2026, §1, Theorem 1.22 and its proof, p. 15, for the degree valuation on a rational function field when the indeterminate has value greater than one. The pinned formula is for evaluation at any such element in a ring algebra, not just the indeterminate.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/IsTrivialOn.lean#L45 "Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X").
