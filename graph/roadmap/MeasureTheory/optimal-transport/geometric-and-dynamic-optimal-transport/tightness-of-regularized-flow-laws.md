# Tightness and marginals of regularized flow laws

Let $d\ge 1$ and $\Gamma=C([0,1];\mathbb R^d)$ with the uniform norm. Let $(\mu_t)_{0\le t\le 1}$ be a narrowly continuous curve of Borel probability measures on $\mathbb R^d$ and let $v:[0,1]\times\mathbb R^d\to\mathbb R^d$ be Borel. Write $v_t(x)=v(t,x)$. Assume the [distributional test identity](continuity-equation-weak-solutions.md) for $\partial_t\mu_t+\nabla\cdot(v_t\mu_t)=0$ and the weighted bound

$$
\int_0^1\int_{\mathbb R^d}\frac{|v_t(x)|}{1+|x|}\,d\mu_t(x)\,dt<\infty.
$$

For $0<\varepsilon<1$, let $\eta^\varepsilon$ be the [joint law of initial point and trajectory](flow-laws-for-gaussian-regularizations.md) for the Gaussian regularization of $(\mu,v)$.

There are a function $\psi:\mathbb R^d\to[0,\infty)$ tending to infinity as $|x|\to\infty$ and a nonnegative nondecreasing convex function $\Theta$ on $[0,\infty)$ with $\Theta(s)/s\to\infty$ as $s\to\infty$ such that

$$
\sup_{0<\varepsilon<1}\int_{\mathbb R^d\times\Gamma}
\left(\psi(x)+\int_0^1\frac{\Theta(|\dot\gamma(t)|)}{1+|\gamma(t)|}\,dt\right)
\,d\eta^\varepsilon(x,\gamma)<\infty.
$$

The integrand is taken to be $+\infty$ unless $\gamma$ is absolutely continuous and starts at $x$.

The family $\{\eta^\varepsilon:0<\varepsilon<1\}$ is tight. For every sequence $\varepsilon_n\downarrow0$ in $(0,1)$ there is a subsequence along which $\eta^{\varepsilon_n}$ converges narrowly to a probability measure $\eta$ on $\mathbb R^d\times\Gamma$. Every such limit satisfies

$$
(E_t)_\#\eta=\mu_t\qquad(0\le t\le1),\qquad E_t(x,\gamma)=\gamma(t).
$$

Here narrow convergence means convergence against all bounded continuous real functions.

## Depends on

- [Distributional solutions of the continuity equation](continuity-equation-weak-solutions.md)
- [Flow laws for Gaussian regularizations](flow-laws-for-gaussian-regularizations.md)
- [Absolutely continuous function on an interval](../../real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Tight family of probability measures](../../../Probability/convergence-of-measures/tightness-of-probability-measures/is-tight-family.md)

## Proof depends on

- [Gaussian smoothing of the continuity equation](gaussian-smoothing-of-the-continuity-equation.md)
- [Arzelà–Ascoli for curves on a compact interval](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/euler-polygons-and-the-peano-theorem/arzela-ascoli-for-curves-on-a-compact-interval.md)
- [Prokhorov's theorem](../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Metrizability of the space of probability measures](../../measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-separable-space-are-metrizable.md)
- [Continuous mapping theorem](../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous.md)

## Sources

- L. Ambrosio and G. Crippa, [*Continuity equations and ODE flows with non-smooth velocity*](https://cvgmt.sns.it/document/5299/), Proc. Roy. Soc. Edinburgh Sect. A 144 (2014), 1191–1244. Numbering in the authors' Edinburgh text: §3, Theorem 12, compactness criterion and proof, Steps 1–2, pp. 11–13, (11)–(13) and the bounds on the path functional.
