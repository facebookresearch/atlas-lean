# Localizing the discriminant of a specified basis

Let $R$ be a commutative ring with identity, $S$ a commutative $R$-algebra, and $b=(b_i)_{i\in I}$ an $R$-basis of $S$ indexed by a finite set. Its discriminant is the element

$$\Delta_R(b)=\det\!\left(\operatorname{Tr}_{S/R}(b_i b_j)\right)_{i,j\in I}.$$

Take any multiplicative subset $U\subseteq R$. Write $\lambda:R\to R_U$ and $\sigma:S\to S_U$ for the localization maps at $U$ and its image in $S$, respectively. With the induced $R_U$-algebra structure on $S_U$ and the basis $b_U=(\sigma(b_i))_{i\in I}$, one has

$$\Delta_{R_U}(b_U)=\lambda\bigl(\Delta_R(b)\bigr).$$

This is an equality of elements for the stated bases, not just an equality of the principal ideals they generate. Neither separability nor nonvanishing of the discriminant is assumed.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Chapter 2, “Discriminants,” p. 33, display before Lemma 2.23, for the matrix of pairwise product traces and its determinant in a finite free ring extension. The localization identity is the pinned theorem below.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.discr_localizationLocalization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/NormTrace.lean#L113 "Algebra.discr_localizationLocalization").
