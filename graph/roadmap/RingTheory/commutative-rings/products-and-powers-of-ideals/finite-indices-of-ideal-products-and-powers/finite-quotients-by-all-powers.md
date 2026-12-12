# All powers of a finitely generated finite-index ideal have finite quotient

Let $I$ be a finitely generated ideal of a commutative ring $R$ with identity. If $R/I$ is finite as a set, then $R/I^n$ is finite as a set for every integer $n\geq 0$. These are ordinary ideal powers; $I^0=R$, so the quotient for $n=0$ has one element. No Noetherian hypothesis on $R$ is imposed.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (20.11), p. 118, for the filtration by ordinary powers of an ideal. The assertion of finiteness as a set under the stated hypotheses is the pinned theorem, not a claim about finite module length.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Ideal.finite_quotient_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Index.lean#L102 "Ideal.finite_quotient_pow").
