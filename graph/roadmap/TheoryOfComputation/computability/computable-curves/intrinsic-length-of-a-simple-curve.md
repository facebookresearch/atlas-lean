# Intrinsic length of a simple curve

A curve in $\mathbb R^n$ is the range $\Gamma$ of a continuous map from an interval $[a,b]$, with $a<b$. Such a map is a *parametrization* of $\Gamma$. The curve is *simple* if it has a one-to-one parametrization.

Fix a one-to-one parametrization $f:[a,b]\to\mathbb R^n$ of a simple curve $\Gamma$. Its length is

$$
\mathcal L(\Gamma)=\sup_{a=t_0<\cdots<t_m=b}
  \sum_{i=0}^{m-1}\lVert f(t_{i+1})-f(t_i)\rVert .
$$

The supremum runs over all finite dissections of the interval and does not depend on which one-to-one parametrization was chosen. The curve is *rectifiable* if this length is finite. For simple curves this length is also the one-dimensional Hausdorff measure $\mathcal H^1(\Gamma)$.

## Depends on

- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Proof depends on

None.

## Sources

- X. Gu, J. H. Lutz and E. Mayordomo, [“Curves that must be retraced”](https://doi.org/10.1016/j.ic.2011.01.004), *Information and Computation* **209** (2011), 992–1006, [§2, length of a simple curve](https://arxiv.org/abs/0802.4312v2).
