# Sobolev ball averages on Euclidean space

Let $n\ge 1$, $1<p<\infty$ and $u\in W^{1,p}(\mathbb R^n)$ be real. Write $B(x,r)$ for the open Euclidean ball of radius $r>0$ and $|B(x,r)|$ for its Lebesgue volume. Use the inhomogeneous Sobolev $p$-capacity $\operatorname{cap}_p$ on $\mathbb R^n$, with both the function and its weak gradient in the energy.

There is a set $N\subseteq\mathbb R^n$ with $\operatorname{cap}_p(N)=0$ such that at every $x\notin N$ the ball averages have a finite limit

$$
u^*(x)=\lim_{r\downarrow 0}\frac{1}{|B(x,r)|}\int_{B(x,r)}u(y)\,dy
$$

and the mean absolute deviation from this value tends to zero:

$$
\lim_{r\downarrow 0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|u(y)-u^*(x)|\,dy=0.
$$

Every extension of $u^*$ to $\mathbb R^n$ agrees with $u$ Lebesgue-almost everywhere and is $p$-quasicontinuous. That is, for each $\varepsilon>0$ there is an open $G\subseteq\mathbb R^n$ with $\operatorname{cap}_p(G)<\varepsilon$ on whose complement the extension is finite and continuous in the subspace topology.

## Depends on

- [Euclidean space](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Sobolev space on Euclidean space](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Inhomogeneous Sobolev capacity](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/inhomogeneous-sobolev-capacity.md)
- [Quasieverywhere with respect to Sobolev capacity](../../../../Analysis/potential-theory/quasicontinuity-of-sobolev-functions/quasieverywhere-with-respect-to-sobolev-capacity.md)
- [Sobolev quasicontinuity](../../../../Analysis/potential-theory/quasicontinuity-of-sobolev-functions/sobolev-quasicontinuity.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Spatial mean](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Meyers–Serrin theorem](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md): smooth approximation in the Sobolev norm.
- [Capacitary weak bound for the centered maximal function](capacitary-weak-bound-for-the-centered-maximal-function.md): the maximal superlevel sets of the approximation errors have summable capacities.
- [Norm of an integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): comparison of the smooth values with the averages of $u$.
- [Sobolev capacity is an outer measure](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/sobolev-capacity-is-an-outer-measure.md): monotonicity and countable subadditivity for exceptional sets.
- [Geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): the bounds on the tail unions tend to zero.
- [Cauchy criterion on the real line](../../../../Analysis/sequences-and-series/limits-of-real-sequences/cauchy-convergence.md)
- [Uniform convergence to a pointwise limit of a uniformly Cauchy family](../../../../Analysis/banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/pointwise-to-uniform.md)
- [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md): continuity off each exceptional tail union.
- [Outer regularity of Sobolev capacity](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/outer-regularity-of-sobolev-capacity.md): open exceptional sets in the quasicontinuity condition.
- [Lebesgue outer measure is bounded by Sobolev capacity](../../../../Analysis/potential-theory/capacity-and-asymmetry/inhomogeneous-sobolev-capacity-balls-and-points/lebesgue-outer-measure-and-sobolev-capacity.md): the capacity-zero exception is Lebesgue null.
- [Lebesgue differentiation theorem for doubling measures](../lebesgue-differentiation-theorem/ae-tendsto-average.md): almost-everywhere identification of the limit with $u$.
- [Null spheres for additive Haar measures](null-spheres-for-additive-haar-measures.md): the boundary in the closed-ball formulation of differentiation.
- [Zero capacity of an exceptional set for scaled local averages](zero-capacity-exceptional-set-for-scaled-local-averages.md): applied to the length of the weak gradient.
- [Poincaré estimate for Sobolev ball averages](poincare-estimate-for-sobolev-ball-averages.md): mean oscillation about the ball average.
- [Triangle inequality for the $L^p$ seminorm](../../../lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md): comparison with the limiting value.
- [Hölder's inequality](../../../lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): passage to the first absolute moment.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§4.4, Theorem 4.31, pp. 111–114](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=114), including the common exceptional set in the proof of (3), pp. 113–114. For the averages see [§3.2, p. 70](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=73) and [§4.4, pp. 109–110](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=112).
- Kinnunen, same edition, [Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95), [Theorem 4.4 and Remark 4.5, pp. 94–95](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=97), [Lemma 4.9, p. 98](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=101), [Definition 4.21, p. 105](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=108) and [Definition 4.23 and Remark 4.24, p. 107](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110).
