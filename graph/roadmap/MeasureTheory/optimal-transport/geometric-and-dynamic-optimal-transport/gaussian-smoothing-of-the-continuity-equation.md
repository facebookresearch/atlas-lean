# Gaussian smoothing of the continuity equation

Let $d\ge 1$, let $(\mu_t)_{0\le t\le 1}$ be a narrowly continuous curve of Borel probability measures on $\mathbb R^d$, and let $v:[0,1]\times\mathbb R^d\to\mathbb R^d$ be Borel. Write $v_t=v(t,\cdot)$. Assume the [distributional test identity](continuity-equation-weak-solutions.md) for $\partial_t\mu_t+\nabla\cdot(v_t\mu_t)=0$ on $(0,1)\times\mathbb R^d$. The integrability hypothesis here is the weighted bound

$$
\int_0^1\int_{\mathbb R^d}\frac{|v_t(x)|}{1+|x|}\,d\mu_t(x)\,dt<\infty.
$$

Let $\rho$ be the standard Gaussian density on $\mathbb R^d$. For $0<\varepsilon<1$, put $\rho_\varepsilon(z)=\varepsilon^{-d}\rho(z/\varepsilon)$. Smooth the mass and momentum in space:

$$
r_t^\varepsilon(x)=\int_{\mathbb R^d}\rho_\varepsilon(x-y)\,d\mu_t(y),
\qquad d\mu_t^\varepsilon(x)=r_t^\varepsilon(x)\,dx,
$$

$$
v_t^\varepsilon(x)=\frac{\displaystyle\int_{\mathbb R^d}\rho_\varepsilon(x-y)v_t(y)\,d\mu_t(y)}{r_t^\varepsilon(x)}
\qquad\text{for almost every }t.
$$

The density $r_t^\varepsilon$ is smooth and strictly positive for every $t$. The pair $(\mu^\varepsilon,v^\varepsilon)$ satisfies the distributional continuity equation. On each closed ball, the spatial supremum norm and Lipschitz constant of $v_t^\varepsilon$ are integrable in time.

There exists a nonnegative, convex, nondecreasing function $\Theta$ on $[0,\infty)$ such that $\Theta(s)/s\to\infty$ as $s\to\infty$ and

$$
A_\Theta:=\int_0^1\int_{\mathbb R^d}\frac{\Theta(|v_t(x)|)}{1+|x|}\,d\mu_t(x)\,dt<\infty.
$$

For any such $\Theta$, for almost every $t$ and every $x\in\mathbb R^d$,

$$
\Theta(|v_t^\varepsilon(x)|)r_t^\varepsilon(x)
\le \int_{\mathbb R^d}\rho_\varepsilon(x-y)\Theta(|v_t(y)|)\,d\mu_t(y).
$$

With $M=\int_{\mathbb R^d}|z|\rho(z)\,dz$, the weighted estimate is

$$
\int_0^1\int_{\mathbb R^d}\frac{\Theta(|v_t^\varepsilon(x)|)}{1+|x|}\,d\mu_t^\varepsilon(x)\,dt
\le (1+\varepsilon M)A_\Theta.
$$

## Depends on

- [Distributional solutions of the continuity equation](continuity-equation-weak-solutions.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Standard Gaussian density function](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-pdfreal.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Related topics

- [Jensen's inequality for a real random variable](../../integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Dunford–Pettis weak compactness criterion](../../../Analysis/banach-spaces/duality-and-weak-topologies/dunford-pettis-compactness.md)

## Sources

- L. Ambrosio and G. Crippa, [*Continuity equations and ODE flows with non-smooth velocity*](https://cvgmt.sns.it/document/5299/), Proc. Roy. Soc. Edinburgh Sect. A 144 (2014), 1191–1244. Numbering in the authors' Edinburgh text: §1, Remarks 2–3; §2, Remarks 7–8; §3, Theorem 12, proof, Steps 1–2, pp. 11–12, (12)–(13) and the last display on p. 12.
