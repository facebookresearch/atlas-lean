# Absolute continuity of a joint image from its sections

Let $A,S,Y$ be measurable spaces with respective s-finite measures $\mu,\nu,L$, each a countable sum of finite measures. Let $f:A\times S\to Y$ be measurable. Write $h_*\eta$ for the image of a measure $\eta$ under a measurable map $h$, and $\ll$ for absolute continuity.

If $(s\mapsto f(a,s))_*\nu\ll L$ for $\mu$-almost every $a$, then for $T(a,s)=(a,f(a,s))$ one has

$$
T_*(\mu\otimes\nu)\ll\mu\otimes L.
$$

## Depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Product measure by vertical sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)
- [Vanishing of a nonnegative function with integral zero](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)

## Sources

- Gaussian replacement, [`OAI.CurrentProjection.map_fiber_ac_prod`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L620-L642) (Lean, revision `3344da59`).
