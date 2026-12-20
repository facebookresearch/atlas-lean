# Zero capacity at a fixed positive threshold for scaled averages

Let $n\ge1$ be an integer, $1<p<\infty$, $f\in L^p(\mathbb R^n)$ and $\varepsilon>0$. Write $B(x,r)$ for the open Euclidean ball of radius $r>0$ and $|B(x,r)|$ for its Lebesgue volume. Set

$$
E_\varepsilon=\left\{x\in\mathbb R^n:\limsup_{r\downarrow0}
\frac{r^p}{|B(x,r)|}\int_{B(x,r)}|f(y)|^p\,dy>\varepsilon\right\}.
$$

Then $\operatorname{Cap}_p(E_\varepsilon)=0$, where $\operatorname{Cap}_p$ is the inhomogeneous Sobolev capacity with energy $\int_{\mathbb R^n}(|v|^p+|\nabla v|^p)$ and admissible functions at least one almost everywhere on an open neighborhood of the set.

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): defines the real powers appearing in the statement.
- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): capacity is defined by an infimum in the extended nonnegative reals.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Inhomogeneous Sobolev capacity](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/inhomogeneous-sobolev-capacity.md)

## Proof depends on

- [Fivefold covering by disjoint open balls](../../fivefold-covering-by-disjoint-open-balls.md): for each integer $k\ge1$, restrict centers to $E_\varepsilon\cap B(0,k)$ and radii to $0<r\le\delta<1/5$ so the original union is bounded.
- [Power bound for the Sobolev capacity of a ball](../../../../Analysis/potential-theory/capacity-and-asymmetry/inhomogeneous-sobolev-capacity-balls-and-points/power-bound-for-the-sobolev-capacity-of-a-ball.md): the radii of the fivefold dilates are at most one.
- [Sobolev capacity is an outer measure](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/sobolev-capacity-is-an-outer-measure.md)
- [Measure](../../../measures/measures-and-countable-additivity/measures/measure.md)
- [Lower integral on a countable disjoint union](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lower-integral-on-a-countable-disjoint-union.md)
- [Integral of a nonnegative integrable function](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md)
- [Lower integral on sets of small measure](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/small-set-integral.md)
- [Lebesgue measure under an invertible affine map](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026 (PDF of 20 September 2026), [§4.4, proof of Lemma 4.30, step (2), pp. 110–111](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=113); [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95), [Theorem 4.4, pp. 94–95](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=97) and [§4.2, Lemma 4.11, p. 99](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=102).
