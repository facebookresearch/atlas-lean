# Absolute continuity of conditional measures from a product reference

Let $A$ be a measurable space and $Y$ a nonempty standard Borel space. Let $P$ be a finite measure on $A\times Y$, with first marginal $P_A$. Let $R$ on $A$ and $L$ on $Y$ be s-finite measures, meaning countable sums of finite measures.

Write $K(a,\cdot)$ for the conditional probability on $Y$ obtained by disintegrating $P$ over $P_A$. If $P$ is absolutely continuous with respect to $R\otimes L$, then $K(a,\cdot)$ is absolutely continuous with respect to $L$ for $P_A$-almost every $a$.

## Depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Regular conditional distribution](../../foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Product measure by vertical sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)

## Proof depends on

- Finite measures equivalent to s-finite measures (`exists_isFiniteMeasure_absolutelyContinuous`).
- Absolute continuity of kernels from that of their composition products (`Measure.AbsolutelyContinuous.kernel_of_compProd`).

## Sources

- Gaussian replacement, [`OAI.CurrentProjection.ae_condKernel_ac_of_joint_ac`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L644-L654) (Lean, revision `3344da59`).
- Mathlib: [equivalent finite measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean#L83-L84) and [absolute continuity of finite kernels](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/AbsolutelyContinuous.lean#L37-L79).
