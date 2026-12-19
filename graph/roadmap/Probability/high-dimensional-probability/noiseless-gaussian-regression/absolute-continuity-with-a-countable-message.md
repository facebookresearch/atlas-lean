# Adjoining a countable message preserves absolute continuity

Let $A,Y$ be measurable spaces and $\mathcal W$ a countable measurable space with measurable singletons. Let $P$ be a finite measure on $(A\times Y)\times\mathcal W$, with marginal $P_{A,Y}$ on the first two coordinates. Let $R$ on $A$ and $L$ on $Y$ be s-finite measures, that is, countable sums of finite measures.

Suppose $P_{A,Y}$ is absolutely continuous with respect to $R\otimes L$. Then the image of $P$ under $((a,y),w)\mapsto((a,w),y)$ is absolutely continuous with respect to $(R\otimes\#_{\mathcal W})\otimes L$, where $\#_{\mathcal W}$ denotes counting measure.

## Depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Counting measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/counting-measure.md)

## Proof depends on

- [Product measure by horizontal sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-horizontal.md)
- [Countable subadditivity](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

- Gaussian replacement, [`OAI.CurrentProjection.adjoin_countable_ac`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L656-L664) (Lean, revision `3344da59`).
- [Domination by the marginal times counting measure](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L14-L35) and [permutation of the last two coordinates](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L183-L209).
