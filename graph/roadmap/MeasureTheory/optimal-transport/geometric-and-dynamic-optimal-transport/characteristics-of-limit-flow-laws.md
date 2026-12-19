# Characteristics of a narrow limit of regularized flow laws

Let $d\ge1$, let $(\mu_t)_{0\le t\le1}$ be a narrowly continuous curve of Borel probability measures on $\mathbb R^d$ and let $v:[0,1]\times\mathbb R^d\to\mathbb R^d$ be Borel. Assume the [distributional test identity](continuity-equation-weak-solutions.md) for $\partial_t\mu_t+\nabla\cdot(v_t\mu_t)=0$, where $v_t(x)=v(t,x)$, and assume

$$
\int_0^1\int_{\mathbb R^d}\frac{|v_t(x)|}{1+|x|}\,d\mu_t(x)\,dt<\infty.
$$

Let $\Gamma=C([0,1];\mathbb R^d)$ with $\|\gamma\|_\infty=\max_{0\le s\le1}|\gamma(s)|$. Suppose the [regularized flow laws](flow-laws-for-gaussian-regularizations.md) $\eta^{\varepsilon_n}$ converge narrowly on $\mathbb R^d\times\Gamma$ to $\eta$ along a sequence $\varepsilon_n\downarrow0$ in $(0,1)$.

For every continuous compactly supported field $c:[0,1]\times\mathbb R^d\to\mathbb R^d$ and every $t\in[0,1]$,

$$
\int_{\mathbb R^d\times\Gamma}
\frac{\left|\gamma(t)-x-\int_0^t c(s,\gamma(s))\,ds\right|}{1+\|\gamma\|_\infty}\,d\eta(x,\gamma)
\le \int_0^1\int_{\mathbb R^d}\frac{|v_s(y)-c(s,y)|}{1+|y|}\,d\mu_s(y)\,ds.
$$

For $\eta$-almost every $(x,\gamma)$, the path $\gamma$ is absolutely continuous and satisfies

$$
\gamma(t)=x+\int_0^t v_s(\gamma(s))\,ds\qquad\text{for every }t\in[0,1].
$$

## Depends on

- [Distributional solutions of the continuity equation](continuity-equation-weak-solutions.md)
- [Flow laws for Gaussian regularizations](flow-laws-for-gaussian-regularizations.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Absolutely continuous function on an interval](../../real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Continuous map](../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Gaussian smoothing of the continuity equation](gaussian-smoothing-of-the-continuity-equation.md)
- [Tightness and marginals of regularized flow laws](tightness-of-regularized-flow-laws.md)
- [Smooth compactly supported functions are dense in $L^p$](../../lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Tonelli's theorem for iterated integrals](../../integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- L. Ambrosio and G. Crippa, [*Continuity equations and ODE flows with non-smooth velocity*](https://cvgmt.sns.it/document/5299/), Proc. Roy. Soc. Edinburgh Sect. A 144 (2014), 1191–1244. Numbering in the authors' Edinburgh text: §3, Definition 10 and Theorem 12, proof, Step 3, (14)–(15), pp. 13–14.
