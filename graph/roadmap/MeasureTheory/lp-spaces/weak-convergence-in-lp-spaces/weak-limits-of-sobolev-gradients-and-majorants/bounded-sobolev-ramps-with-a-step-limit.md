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

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the ramps are bounded by one on a finite interval and converge pointwise to the indicated step, identifying the only possible $L^1$ limit.

## Expansion

Supply the exclusion of the jump function from $W^{1,1}((0,2))$ used in Example 2.22 (p. 44).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.3, Example 2.22, p. 44](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=47).
