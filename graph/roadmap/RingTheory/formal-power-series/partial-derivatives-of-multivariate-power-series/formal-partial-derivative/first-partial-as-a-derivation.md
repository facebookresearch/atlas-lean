# Formal differentiation in one chosen variable

Let $R$ be a commutative semiring with identity and $I$ any set of variables. Write $A=R[[X_j:j\in I]]$ for the formal series with a coefficient for each finitely supported exponent vector $I\to\mathbb N$. For $i\in I$, the **formal partial derivative** $D_i:A\to A$ differentiates each monomial in $X_i$, leaving its other variable factors fixed. A term not involving $X_i$ contributes zero; a factor $X_i^k$ with $k>0$ is replaced by $kX_i^{k-1}$. Coefficients from $R$ are held constant. This operator is an $R$-derivation: it is $R$-linear, annihilates constants and satisfies $D_i(fg)=fD_i(g)+gD_i(f)$.

## Related results

- [Iterated partial derivative of a multivariate power series](../iterated-pderiv.md)
- [Partial derivative of a formal linear form](../pderiv-linear-form.md)
- [Chain rule for substitution into a power series](../../formal-differential-equations-and-cole-hopf-series/pderiv-subst.md)

## Sources

- B. Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7 (1 August 2026), Definition 8.12 and Lemma 8.13, p. 47, for differentiation in a selected variable in finitely many variables over a field, with the displayed product rule there over the complex numbers. The declaration allows arbitrary variable sets over commutative semirings.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00RN](https://stacks.math.columbia.edu/tag/00RN), the definition of a relative derivation for rings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.pderiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Derivative.lean#L116 "MvPowerSeries.pderiv").
