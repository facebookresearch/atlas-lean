# Radial length bound for rectifiable surface paths

Let $p$ be a point of a smooth embedded surface $S\subset\mathbb R^3$ without boundary, with the induced metric. For $v\in T_pS$, write $\exp_p(v)$ for the time-one endpoint of the geodesic starting at $p$ with velocity $v$, when defined.

There is a $\delta>0$ such that for every $v$ with $\|v\|<\delta$ the radial geodesic $t\mapsto\exp_p(tv)$ on $[0,1]$ is defined and has length $\|v\|$. Every continuous rectifiable path $\gamma:[0,1]\to S$ from $p$ to $\exp_p(v)$ satisfies

$$
L(\gamma)\geq\|v\|,
$$

where $L$ is the supremum of the sums of Euclidean chord lengths over finite partitions. The comparison does not require the path to be piecewise smooth or to stay in the coordinate patch. It includes $v=0$, with constant radial path.

## Depends on

- [Smooth embedded surfaces](../smooth-embedded-surface-patches/recognising-a-sheet.md)
- [The induced metric](../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/first-fundamental-form-of-a-surface.md)
- [Length by variation and the induced length distance](../../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md)
- [The exponential and radial geodesics](../../../differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/normal-coordinates/time-one-domain.md)

## Proof depends on

- [Normal neighbourhoods](../../../differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/normal-coordinates/differential-at-zero.md)
- [Radial orthogonality](../../../differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/radial-minimisation/radial-gauss-lemma.md)
- [Length dominates chord distance](../../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/edist-le-induced-length-edist.md)
- [Length of the smooth radial path](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [Absolute continuity of Lipschitz functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/lipschitz-functions/lipschitz-with-iff-absolutely-continuous.md)
- [Integration of the derivative of an absolutely continuous function](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§2A, 2D and 2G, pp. 16–17, 19 and 24 (length, arclength parametrisation and the infimum over paths), §15A, Lemma 15.2, p. 123 (speed and scaling), §15E, Proposition 15.12, local converse, and Corollary 15.14, pp. 128–129 (short radial geodesics minimise for this distance), and [§18B, pp. 150–151](https://arxiv.org/pdf/2012.11814v7#page=150) (radial speed estimate in the proof of Proposition 15.12).
