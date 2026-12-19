# Bounded Sobolev ramps with a step limit

On $I=(0,2)$ consider the real functions $u_i(x)=\min\{1,\max\{0,i(x-1)\}\}$ for integers $i\ge1$. Each is in $W^{1,1}(I)$ and

$$
\|u_i\|_{L^1(I)}+\|u_i'\|_{L^1(I)}\le2,
$$

where $u_i'$ is the weak derivative. In $L^1(I)$ the sequence tends to the function equal to zero on $(0,1]$ and one on $(1,2)$. This limit is not in $W^{1,1}(I)$, and no subsequence of the ramps converges in the $W^{1,1}(I)$ norm.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak partial derivative on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [The space $L^p$ of a measure](../../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [The unit jump on $(0,2)$ is not in $W^{1,1}$](the-unit-jump-is-not-in-w11-on-the-interval.md)

## Proof depends on

- `LipschitzOnWith.absolutelyContinuousOnInterval`: use the $i$-Lipschitz bound for the clipped affine formula on each compact subinterval of $(0,2)$.
- [Interval Sobolev membership from a locally absolutely continuous representative](../../../real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/interval-sobolev-membership-from-a-locally-absolutely-continuous-representative.md): identify the weak derivative with the ordinary derivative off the breakpoints.
- [Lebesgue measure of an open interval](../../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/open-interval.md): the interval on which the derivative is $i$ has length $1/i$.
- [Dominated convergence theorem along a countably generated filter](../../../integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): apply to the absolute differences from the step, bounded by one on the finite interval.
- [Uniqueness of a Hausdorff limit](../../../../Analysis/sequences-and-series/limits-of-real-sequences/unique-limit.md): convergence in the Sobolev norm would give convergence to the same limit in $L^1(I)$.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University (PDF of 20 September 2026), [§2.3, Example 2.22, p. 44](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=47) for the ramps, uniform bound, step limit and failure of norm subsequence convergence. See also [§2.6, Example 2.35(1), p. 55](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=58) for Lipschitz functions and [Remark 2.37(2), p. 56](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=59) for the one-dimensional Sobolev criterion.
- Mathlib, [`LipschitzOnWith.absolutelyContinuousOnInterval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean#L310), for the implication from Lipschitz continuity to absolute continuity on an interval.
