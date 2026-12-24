# Dyadic Riemann–von Mangoldt formula and local counts for the xi derivative

Let $N_1(a,b)$ be the sum of the analytic multiplicities of all zeros of $\xi'$ with ordinate in $(a,b]$, with no real-part restriction in its definition. There are $C,T_0\in\mathbb R$ such that for every $T\ge T_0$,

$$
\left|N_1(T,2T)-\frac{T}{2\pi}\left(\log\frac{T}{2\pi}+2\log 2-1\right)\right|\le C\log T.
$$

There is an $A\ge1$ with $N_1(t,t+1)\le A\log(|t|+3)$ for every real $t$. These are bounds for the derivative, not for $\xi$ or $\zeta$.

## Depends on

- [Riemann xi function](riemann-xi.md)
- [Derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Zeros in a window](../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/window-zeros.md), with region $\mathbb C$
- [Count with multiplicity](../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/count-with-multiplicity.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [The Riemann xi function is entire](differentiable-riemann-xi.md)
- [Higher derivatives of holomorphic functions](../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/holomorphic-is-infinitely-differentiable.md)
- [Zeros of the xi derivative lie in the open critical strip](zeros-of-the-xi-derivative-in-the-open-critical-strip.md)
- [Infinite order of vanishing and the zero function](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/analytic-order-eq-top-iff-eq-zero.md)
- [Finiteness of zeros in a disc](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/finite-zeros-in-ball-of-not-identically.md)
- [Jensen's formula](../../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/jensen-formula.md)
- [Functional equation of the Riemann xi function](riemann-xi-one-sub.md)
- [Argument principle for a piecewise smooth Jordan contour](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/argument-principle-on-a-piecewise-smooth-jordan-contour.md)
- [The xi function in terms of the completed zeta function](riemann-xi-eq-mul-completed-riemann-zeta.md)
- [Real archimedean gamma factor](../../../../Analysis/special-functions/gamma-function/the-real-archimedean-gamma-factor/deligne-s-gamma-factor-at-a-real-place.md)
- [Lower bound for the gamma function on half-integer vertical lines](../../../../Analysis/special-functions/gamma-function/euler-gamma-function/exists-le-norm-gamma-int-add-half.md)
- [Effective Stirling estimate for the zero-counting phase](../../dirichlet-l-functions/zeros-and-the-generalized-riemann-hypothesis/zeros-of-dirichlet-l-functions/zero-counting-log-gamma-estimate.md)

## Expansion

- The unit-window bound for $\xi'$ at all real heights.
- The folded contour formula for $\xi''/\xi'$ at heights avoiding zeros of $\xi'$.
- The dyadic main term from the real gamma factor and an $O(\log T)$ bound for the remaining change of argument on the right half of the contour, including its horizontal segments.

## Sources

- [Derivative zero configuration and Riemann–von Mangoldt input](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Final.lean#L80-L91)
- [Folded derivative count and main term](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/ZeroCount.lean#L146-L171)
- [Shape of the dyadic and local estimates](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/RvM/Defs.lean#L9-L24)
