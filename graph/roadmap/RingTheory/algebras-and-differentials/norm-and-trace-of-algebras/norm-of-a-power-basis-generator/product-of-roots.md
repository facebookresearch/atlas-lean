# The norm of a power-basis generator from roots counted with multiplicity

Let $R$ be a commutative ring with identity and $S$ a unital $R$-algebra. Suppose $\alpha\in S$ gives a power basis: the family $(\alpha^j)_{0\le j<d}$ is an $R$-basis of $S$. Put $m(X)=\operatorname{minpoly}_R(\alpha)$.

Let $F$ be a field with structure map $\iota:R\to F$. Assume that the image of $m$ in $F[X]$ splits into linear factors. Then

$$\iota\bigl(N_{S/R}(\alpha)\bigr)=\prod_{j=1}^{d} r_j,$$

where $r_1,\ldots,r_d$ list the roots of the mapped polynomial **with multiplicity**. The empty product is one. Separability is not a hypothesis, and $F$ is not required to contain $S$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 5, Corollary 5.45, p. 83, for a finite extension of fields with the roots listed in a splitting field containing the extension. For a generator the index of its generated subfield is one. The pinned statement uses the mapped polynomial in an arbitrary field with the specified splitting.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.PowerBasis.norm_gen_eq_prod_roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Norm/Basic.lean#L69 "Algebra.PowerBasis.norm_gen_eq_prod_roots").
