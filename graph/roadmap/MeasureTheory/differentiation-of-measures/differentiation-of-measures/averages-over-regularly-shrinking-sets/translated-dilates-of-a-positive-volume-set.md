# Translated dilates of a positive-volume set

Suppose $A$ is a Lebesgue-measurable subset of the open unit ball of $\mathbb R^n$, $n\ge1$, with $|A|>0$. Fix $x\in\mathbb R^n$. For each $r>0$ put $A_r=x+rA=\{x+rz:z\in A\}$. Then $A_r\subseteq B(x,r)$ and

$$
\frac{|B(x,r)|}{|A_r|}=\frac{|B(0,1)|}{|A|}.
$$

Consequently $A_{r_i}$ shrinks regularly to $x$ along every positive sequence $r_i\to0$. For $A=B(0,1)\setminus B(0,1/2)$ none of the sets $A_{r_i}$ contains $x$.

## Depends on

- [Regular shrinking to a point](regular-shrinking-to-a-point.md): use one bound for the ratio of enclosing-ball volume to set volume throughout the sequence.
- [σ-algebra](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md): the template is Lebesgue measurable.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): volume means ordinary Lebesgue measure in Euclidean coordinates.

## Proof depends on

- [Lebesgue measure under an invertible affine map](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md): the affine equivalence $z\mapsto x+rz$ has determinant $r^n$. Its pushforward scales volume by $r^{-n}$, so the image of a Borel set has volume scaled by $r^n$. The same holds on the Lebesgue completion: the map and its inverse send Borel null sets to Borel null sets.

## Sources

- Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=53), Department of Mathematics, Aalto University, 2026, §2.3, Example 2.30(2), printed pp. 50–51. The displayed ratio depends on the measure of the chosen template, which is held fixed as $r$ varies.
- The pinned [positive-dilation formula for additive Haar measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L377-L379) gives the scale factor on sets, without a Borel-set restriction.
