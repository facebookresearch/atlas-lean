# Nonremovability of a full hyperplane disk

Let $n\ge2$, $1\le p<\infty$, $B=\{x\in\mathbb R^n:|x|<1\}$ and $E=B\cap\{x_2=0\}$, numbering coordinates from one. This full hyperplane disk is relatively closed in $B$ and Lebesgue-null in $\mathbb R^n$, but $0<\mathcal H^{n-1}(E)<\infty$. Define on $B\setminus E$

$$
u(x)=\begin{cases}1,&x_2>0,\\0,&x_2<0.\end{cases}
$$

The function belongs to $W^{1,p}(B\setminus E)$, with zero weak gradient on the two open half-balls. No element of $W^{1,p}(B)$ equals it almost everywhere on $B\setminus E$. Thus the full disk is not removable for the unrestricted Sobolev space, regardless of the values placed on the disk.

## Depends on

- [Euclidean space $\mathbb R^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): relative closedness means closedness in the open domain with its induced topology.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Hausdorff measure](../d-dimensional-hausdorff-measure/hausdorff-measure.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative of order `m` on a set](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md): the weak gradient consists of the first weak partials on the indicated open set.
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Hausdorff Measure ball zero one](../../euclidean-hausdorff-measure/hausdorff-measure-ball-zero-one.md): the open unit ball of $\mathbb R^{n-1}$ has positive finite intrinsic $(n-1)$-dimensional Hausdorff measure. Inserting a zero second coordinate maps that ball isometrically onto $E$, so its ambient $(n-1)$-dimensional Hausdorff measure is also positive and finite. No choice of positive normalization affects this conclusion.
- [Integration by parts on $\mathbb R^n$](../../../../Probability/stochastic-calculus/fokker-planck-equation/integral-mul-pderiv-eq-neg.md): a smooth test compactly supported in $B\setminus E$ restricts to each half-ball and extends from there by zero to a smooth compactly supported test. Pair each such test with the corresponding constant value of $u$. This gives zero weak partials, and $u$ is bounded on a set of finite volume.
- [Nikodym’s characterization by absolute continuity on coordinate lines](../../../real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/nikodym-characterization-on-coordinate-lines.md): a putative extension $U\in W^{1,p}(B)$ is locally Sobolev on $B$ by restriction. Apply the forward implication with $V=B(0,1/2)$, whose closure is compact in $B$, to obtain $v=U$ almost everywhere in $V$. Let $e_2$ be the second coordinate unit vector. For Lebesgue-almost every $z\in e_2^\perp\cong\mathbb R^{n-1}$ with $|z|<1/4$, the slice $t\mapsto v(z+t e_2)$ is absolutely continuous on $[-1/4,1/4]$: the entire segment lies in $V$.
- [Product measure by vertical sections](../../../integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md): in coordinates $(z,t)$ the sections of $E$ are empty or singletons, so $E$ is null. Slice a measurable null set covering the exceptions to $v=u$ in $V\setminus E$ as well. For almost every base point in the same positive-measure ball in $e_2^\perp$, the slice equals zero almost everywhere on $(-1/4,0)$ and one almost everywhere on $(0,1/4)$.
- [Absolutely continuous function on an interval](../../../real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): choose a base point satisfying both conclusions. Continuity forces the slice to equal each constant throughout its open half-interval, giving incompatible one-sided limits at zero.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, PDF dated 20 September 2026), [§2.6, Remark 2.41, p. 60, full hyperplane-disk example](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=63); [Theorem 2.36, forward implication, p. 55](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=58). See also [§1.1, Definition 1.2 and Remarks 1.3(1), (3), pp. 2–3](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=5) and [§1.2, Definition 1.8 and Remarks 1.9(1), pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7) for weak derivatives, restriction and almost-everywhere classes.
- Mathlib, Euclidean volume: [standard coordinates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean#L123-L135), [splitting off a coordinate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Pi.lean#L809-L824), [positivity on balls of positive radius](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L208-L212) and [finiteness on balls](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/Finite.lean#L374-L375).
- Mathlib, the disk and its transverse slices: [Hausdorff measure under isometries at nonnegative dimension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L824-L829), [almost-everywhere assertions on product slices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L440-L446), [continuity from absolute continuity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean#L261-L263) and [agreement of continuous functions on an open set from equality almost everywhere for a measure positive on nonempty open sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L112-L125).
