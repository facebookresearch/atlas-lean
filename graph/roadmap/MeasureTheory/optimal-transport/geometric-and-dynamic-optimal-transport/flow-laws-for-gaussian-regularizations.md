# Flow laws for Gaussian regularizations

Let $d\ge1$. Let $(\mu_t)_{0\le t\le1}$ be a narrowly continuous curve of Borel probability measures on $\mathbb R^d$ and let $v:[0,1]\times\mathbb R^d\to\mathbb R^d$ be Borel. Suppose the [distributional test identity](continuity-equation-weak-solutions.md) holds for $\partial_t\mu_t+\nabla\cdot(v_t\mu_t)=0$, where $v_t(x)=v(t,x)$, and

$$
\int_0^1\int_{\mathbb R^d}\frac{|v_t(x)|}{1+|x|}\,d\mu_t(x)\,dt<\infty.
$$

For $0<\varepsilon<1$, use the Gaussian density $\rho_\varepsilon(z)=\varepsilon^{-d}\rho(z/\varepsilon)$ with $\rho$ the standard Gaussian density. Write $\mu_t^\varepsilon$ for the measure with density $\mu_t*\rho_\varepsilon$ and $v_t^\varepsilon$ for the ratio $((v_t\mu_t)*\rho_\varepsilon)/(\mu_t*\rho_\varepsilon)$ at almost every time, with $*$ denoting spatial convolution.

Write $\Gamma=C([0,1];\mathbb R^d)$ with the uniform norm. For $\mu_0^\varepsilon$-almost every starting point $x$, the flow path $X^\varepsilon(\cdot,x)$ exists on $[0,1]$, is absolutely continuous and satisfies

$$
X^\varepsilon(0,x)=x,\qquad
\frac{d}{dt}X^\varepsilon(t,x)=v_t^\varepsilon(X^\varepsilon(t,x))\quad\text{for almost every }t.
$$

The joint law of the starting point and the path is the Borel probability measure on $\mathbb R^d\times\Gamma$ given by

$$
\eta^\varepsilon=\bigl(x\mapsto(x,X^\varepsilon(\cdot,x))\bigr)_\#\mu_0^\varepsilon,
$$

where $\#$ denotes pushforward. Under the evaluation $E_t(x,\gamma)=\gamma(t)$, it satisfies $(E_t)_\#\eta^\varepsilon=\mu_t^\varepsilon$ for every $t\in[0,1]$.

## Depends on

- [Distributional solutions of the continuity equation](continuity-equation-weak-solutions.md)
- [Standard Gaussian density function](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-pdfreal.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Absolutely continuous function on an interval](../../real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Proof depends on

- [Gaussian smoothing of the continuity equation](gaussian-smoothing-of-the-continuity-equation.md)

## Sources

- L. Ambrosio and G. Crippa, [*Continuity equations and ODE flows with non-smooth velocity*](https://cvgmt.sns.it/document/5299/), Proc. Roy. Soc. Edinburgh Sect. A 144 (2014), 1191–1244. Numbering in the authors' Edinburgh text: §2, (3)–(4) and Remark 8; §3, Definition 10 and Theorem 12, proof, Step 1, (11), pp. 11–12.
