# Zeros of the Riemann zeta function between two heights, counted by arguments

Let $2\le T_1<T_2$ be real numbers that are not ordinates of zeros of the Riemann zeta function in the open critical strip. Let $N(T_1,T_2)$ be the number of zeros $\rho$ with $0<\operatorname{Re}\rho<1$ and $T_1<\operatorname{Im}\rho\le T_2$, counted with multiplicity. For $T>0$ put

$$
\theta(T)=\operatorname{Im}\log\Gamma\Bigl(\frac14+\frac{iT}2\Bigr)-\frac T2\log\pi ,
$$

with the logarithm of the gamma function that is holomorphic on $\mathbb C\setminus(-\infty,0]$ and real on the positive real axis, and let $\alpha(T)$ be the [change of the argument of $\zeta$](argument-of-zeta-on-a-horizontal-segment.md) from $2$ through $2+iT$ to $\frac12+iT$. Then

$$
N(T_1,T_2)=\frac1\pi\bigl(\theta(T_2)-\theta(T_1)+\alpha(T_2)-\alpha(T_1)\bigr).
$$

Moreover $\bigl|\theta(T)-\frac T2\log\frac T{2\pi}+\frac T2\bigr|\le1$ for all $T\ge2$.

## Depends on

- [Zeros in a window](window-zeros.md)
- [The open critical strip](open-critical-strip.md)
- [Count with multiplicity](count-with-multiplicity.md)
- [Residues of gamma at the nonpositive integers](../../../../../Analysis/special-functions/gamma-function/meromorphic-continuation-of-the-gamma-function/residues-of-gamma-at-the-nonpositive-integers.md), for the gamma function in $\theta$
- [Change of the argument of the Riemann zeta function on a horizontal segment](argument-of-zeta-on-a-horizontal-segment.md), for $\alpha(T)$

## Proof depends on

- [Argument principle on a piecewise-smooth Jordan contour](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/argument-principle-on-a-piecewise-smooth-jordan-contour.md)
- [Functional equation of the Riemann xi function](../../riemann-xi-function/riemann-xi-one-sub.md)
- [The xi function in terms of the completed zeta function](../../riemann-xi-function/riemann-xi-eq-mul-completed-riemann-zeta.md)
- [Effective Stirling estimate for the zero-counting phase](../../../dirichlet-l-functions/zeros-and-the-generalized-riemann-hypothesis/zeros-of-dirichlet-l-functions/zero-counting-log-gamma-estimate.md), for the last assertion
- [Zeros of the xi function lie in the critical strip](../../riemann-xi-function/riemann-xi-mem-strip.md)

## Expansion

First compare the formula with the count of the zeros between the heights $0$ and $T$ in the cited chapter (not read; unverified). The proof uses the symmetry $\zeta(\bar s)=\overline{\zeta(s)}$, which has no page of its own. A good expansion folds the rectangle with the corners $2+iT_1$, $2+iT_2$, $-1+iT_2$ and $-1+iT_1$ along the critical line.

## Related topics

- [Folded zero count for a primitive Dirichlet character](../../../dirichlet-l-functions/zeros-and-the-generalized-riemann-hypothesis/zeros-of-dirichlet-l-functions/primitive-dirichlet-folded-zero-count.md)

## Sources

- Compare H. Davenport, *Multiplicative Number Theory*, 3rd ed., revised by H. L. Montgomery, Graduate Texts in Mathematics 74, Springer, 2000, Chapter 15 (not read; unverified).
- The form given here and its proof are derived here.
