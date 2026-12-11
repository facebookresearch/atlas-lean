# Fivefold covering by disjoint open balls

Let $n\ge1$ and let $\mathcal F$ be a family of open Euclidean balls $B(x,r)=\{y:|y-x|<r\}$ of positive radius in $\mathbb R^n$. Suppose the union of the family is bounded. There is a finite or countably infinite subfamily $\mathcal G\subseteq\mathcal F$ of pairwise disjoint balls such that

$$
\bigcup_{B\in\mathcal F}B\ \subseteq\ \bigcup_{B\in\mathcal G}5B,
\qquad 5B(x,r)=B(x,5r).
$$

It is the selected **original** balls that are disjoint, not their enlargements. The empty family has the empty selection. Remark 2.16(3) states that the same conclusion holds if only the radii are uniformly bounded, even when the union is unbounded; the notes refer elsewhere for this extension.

Without a bound on the radii the conclusion can fail. The balls $B(0,i)$ for integers $i\ge1$ cover $\mathbb R^n$, but all contain the origin. A disjoint selection has at most one member, and no single $B(0,5i)$ covers $\mathbb R^n$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Least upper bound of a subset](../../Order/ordered-sets/supremum.md): stop if no original ball is disjoint from the selections so far. Otherwise its set of eligible radii is nonempty and bounded above: in positive-dimensional Euclidean space each ball has diameter twice its radius, and the original union is bounded. Completeness of the reals gives a finite supremum $d_i>0$. Its half cannot be an upper bound, so an eligible ball with $r_i>d_i/2$ exists. Selection does not require a largest radius.
- [Euclidean Volume](../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): a positive-radius ball has volume $\omega_n r^n$ with $0<\omega_n<\infty$. The bounded union lies inside one ball of finite volume.
- [Measure](../measures/measures-and-countable-additivity/measures/measure.md): an original ball of radius $r>0$ missed forever stays eligible, so every selected radius exceeds $r/2$. Countable additivity on the pairwise disjoint open balls would then give infinite volume inside the bounded union. In the finite case, a missed ball contradicts the stopping rule.
- [Normed vector space](../../Analysis/banach-spaces/normed-spaces/normed-space.md): let $i$ be the first index whose selected ball meets $B(x,r)$. The original ball was eligible then, so $r\le d_i<2r_i$. For $z$ in the intersection and $y\in B(x,r)$, the norm triangle inequality gives $|y-x_i|\le |y-x|+|x-z|+|z-x_i|<2r+r_i<5r_i$. This proves containment in the open dilate.
- [Separable space](../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): for the bounded-radii extension of Remark 2.16(3), the pinned open-ball covering theorem gives a pairwise disjoint selection at factor five. Each selected ball is nonempty and open, so it contains a point of the countable dense set $\mathbb Q^n$; disjoint balls receive distinct points. Thus the selection is countable even when the original union has infinite volume. This is not an application of the bounded-union volume contradiction.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§2.2, Theorem 2.15 and proof, pp. 41–42](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=44); [Remarks 2.16(3)–(4), pp. 42–43](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=45).
- Pinned Mathlib: the [open-ball Vitali selection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/Vitali.lean#L195-L203) works in a pseudometric space with uniformly bounded radii and any factor strictly greater than three. It places each original ball in a single selected dilate. Specialize to five and use [countability of a pairwise disjoint family of nonempty open sets in a separable space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Bases.lean#L487-L491). These results supply the positive covering conclusion, not the concentric-ball obstruction.
- Inputs for the bounded-union proof: [diameter of a Euclidean open ball](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Basic.lean#L126-L133), [approximation from below of a nonempty real supremum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/ConditionallyCompleteLattice/Basic.lean#L265-L271), and [volume scaling of positive-radius balls](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L445-L447).
