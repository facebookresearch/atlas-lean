# Local moment scaling for mollified logarithmic chaos

Let $d\ge 1$ be an integer and $D\subset\mathbb R^d$ a bounded domain. Let $h$ be a centered Gaussian random distribution on $D$ with covariance kernel

$$
\log\frac{1}{|x-y|}+g(x,y),
$$

where $g$ is continuous on $D\times D$ and bounded on compact subsets. Fix $0\lt\gamma\lt\sqrt{2d}$ and a nonnegative smooth compactly supported mollifier $\rho$ of integral one. Write $\rho_\varepsilon(u)=\varepsilon^{-d}\rho(u/\varepsilon)$ and $h_\varepsilon(x)=h(\rho_\varepsilon(x-\cdot))$ wherever the test function is supported in $D$. With Lebesgue reference measure, put

$$
M_\varepsilon(dx)=\exp\!\left(\gamma h_\varepsilon(x)-\frac{\gamma^2}{2}\operatorname{Var}(h_\varepsilon(x))\right)\,dx.
$$

Fix a real $p>0$ and write $\xi(p)=dp-\gamma^2p(p-1)/2$. Suppose that for each compact $A\subset D$ there is a $\delta_A>0$ such that the mollifications are defined on $A$ and

$$
\sup_{0\lt\delta\le\delta_A}\mathbb E[M_\delta(A)^p]\lt\infty.
$$

Then for each compact $K\subset D$ there are constants $C\lt\infty$ and $r_0>0$ such that for every $x\in K$ and $0\lt\varepsilon\le r\le r_0$ the mollification is defined throughout the Euclidean ball $B(x,r)$ and

$$
\mathbb E[M_\varepsilon(B(x,r))^p]\le C r^{\xi(p)}.
$$

## Depends on

- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)
- [Rescaling a mollifier](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md)
- [Subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md), for the normalization of the regularized measures.

## Proof depends on

- [Kahane's convexity inequality for Gaussian multiplicative chaos](kahane-convexity-inequality.md), for the convex and concave comparisons of finite Gaussian vectors.
- [Testing a measure with continuous linear functionals](../../distributions/continuous/gaussian-measures-by-their-scalar-projections/testing-a-measure-with-continuous-linear-functio.md)
- [Mean of the log-normal distribution](../../distributions/continuous/gaussian-and-log-normal-laws/log-normal-distribution/integral-id-log-normal-measure.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Sources

- R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*, Probab. Surv. 11 (2014), 315–392, [Project Euclid](https://doi.org/10.1214/13-PS218), Section 2, Theorem 2.11 (not read; unverified), for context on positive moments.
- The conditional local scaling bound is derived here.
