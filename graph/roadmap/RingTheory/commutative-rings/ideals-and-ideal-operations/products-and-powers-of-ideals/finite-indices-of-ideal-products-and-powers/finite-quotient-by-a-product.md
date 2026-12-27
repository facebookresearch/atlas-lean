# A product of finitely generated finite-index ideals has finite quotient

Let $R$ be a commutative ring with identity. Let $(I_j)_{j\in J}$ be a family of ideals of $R$, and choose a finite subset $F\subseteq J$. Suppose that for each $j\in F$ the ideal $I_j$ is finitely generated and the set $R/I_j$ is finite. Then

$$R\Big/\prod_{j\in F} I_j$$

is finite as a set. The ideals need not be distinct or pairwise comaximal; the conclusion is finiteness, not a decomposition of the quotient as a product of rings. For $F=\varnothing$ the ideal product is the unit ideal and the quotient has one element.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Ideal.finite_quotient_prod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Index.lean#L91 "Ideal.finite_quotient_prod").
