# Nonremovability of a full hyperplane disk

Let $n\ge2$, $1\le p<\infty$, $B=\{x\in\mathbb R^n:|x|<1\}$ and $E=B\cap\{x_2=0\}$. This full hyperplane disk is relatively closed in $B$ and Lebesgue-null in $\mathbb R^n$, but $0<\mathcal H^{n-1}(E)<\infty$. Define on $B\setminus E$

$$
u(x)=\begin{cases}1,&x_2>0,\\0,&x_2<0.\end{cases}
$$

The function belongs to $W^{1,p}(B\setminus E)$, with zero weak gradient on the two open half-balls. No element of $W^{1,p}(B)$ equals it almost everywhere on $B\setminus E$. Thus the full disk is not removable for the unrestricted Sobolev space, regardless of the values placed on the disk.

## Depends on

- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): relative closedness means closedness in the open domain with its induced topology.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Hausdorff measure](../d-dimensional-hausdorff-measure/hausdorff-measure.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Hausdorff Measure ball zero one](../../euclidean-hausdorff-measure/hausdorff-measure-ball-zero-one.md): the open unit ball of $\mathbb R^{n-1}$ has positive finite intrinsic $(n-1)$-dimensional Hausdorff measure. Inserting a zero second coordinate maps that ball isometrically onto $E$, so its ambient $(n-1)$-dimensional Hausdorff measure is also positive and finite. No choice of positive normalization affects this conclusion.
- [Product integral as an iterated integral](../../../integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): The normal section of $E$ at each base point is empty or a singleton and has one-dimensional measure zero; hence $E$ is Lebesgue-null in the ball. If a representative agreed with $u$ almost everywhere, on almost every line parallel to $e_2$ with base point in the open projected disk it would equal zero almost everywhere below the hyperplane and one almost everywhere above. That family of transverse base points has positive measure.
- [Weak derivative of order `m` on a set](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md): on the punctured ball the function is locally constant. A compactly supported smooth test stays away from the disk, so integration of its partial derivative on each half-ball gives zero. The function is bounded on a finite-volume domain, with zero weak partials there.
- [Absolutely continuous function on an interval](../../../real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): a Sobolev representative must also have absolutely continuous slices on almost every such transverse line, locally inside $B$ (Theorem 2.36). A continuous slice on a segment crossing $x_2=0$ would have to be identically zero on the lower half and identically one on the upper half, which is impossible.

## Expansion

Supply the forward direction of the local coordinate-line characterization (Theorem 2.36) applied to a putative Sobolev extension across the full disk.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.6, Remark 2.41, p. 60, full hyperplane-disk example](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=63); [Theorem 2.36, p. 55](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=58).
- Pinned Mathlib: [isometric images preserve the Hausdorff measure at nonnegative dimension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L824-L829); [absolute continuity implies continuity on a compact interval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean#L261-L263).
