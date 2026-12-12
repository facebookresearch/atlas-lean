# Localizing the trace matrix of a basis

Let $S$ be a commutative algebra over a commutative ring $R$ with identity, and let $b=(b_i)_{i\in I}$ be a finite $R$-basis of $S$. For a multiplicative subset $U\subseteq R$, localize $R$ at $U$ and $S$ at its image. Denote the resulting maps by $\lambda:R\to R_U$ and $\sigma:S\to S_U$. Give $S_U$ its induced $R_U$-algebra structure and use the basis $b_U=(\sigma(b_i))_{i\in I}$.

The trace matrix for $b_U$ is the entrywise image under $\lambda$ of the trace matrix for $b$. Explicitly, for $i,j\in I$,

$$\operatorname{Tr}_{S_U/R_U}\bigl(\sigma(b_i)\sigma(b_j)\bigr)=\lambda\bigl(\operatorname{Tr}_{S/R}(b_i b_j)\bigr).$$

Here the algebra trace of an element is the trace of multiplication by it. No nondegeneracy of the trace pairing is required.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Chapter 2, “Discriminants,” p. 33, display before Lemma 2.23, for the matrix of pairwise product traces and its determinant in a finite free ring extension. The localization identity is the pinned theorem below.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.traceMatrix_localizationLocalization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/NormTrace.lean#L99 "Algebra.traceMatrix_localizationLocalization").
