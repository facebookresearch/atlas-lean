# Detecting finite presentation of an algebra after extending scalars

Let $R$ be a commutative ring with identity, $A$ a commutative $R$-algebra, and $T$ a commutative $R$-algebra that is faithfully flat over $R$. Suppose $T\otimes_R A$, with scalars from the first factor, has a presentation over $T$ by finitely many polynomial variables and finitely many relations. Then $A$ has such a presentation over $R$: there are finite lists of variables and polynomials with

$$A\ \cong\ R[X_1,\ldots,X_n]/(g_1,\ldots,g_m)$$

as $R$-algebras. Neither finite presentation of $T$ over $R$ nor Noetherianity of $R$ is assumed. The conclusion is existence of a finite presentation, not descent of a prescribed list of coefficients in $T$.

## Sources

- The Stacks Project, [Lemma 10.126.2 (Tag 00QQ)](https://stacks.math.columbia.edu/tag/00QQ), statement revision `28e4268348600918c4e23be5a18b89123df0562a`, for the implication descending finite algebra presentation from the tensor product.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Descent.lean#L98 "Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat").
