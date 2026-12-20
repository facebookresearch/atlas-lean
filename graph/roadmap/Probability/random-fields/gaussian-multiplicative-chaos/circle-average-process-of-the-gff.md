# Circle averages of the planar GFF

The circle averages $h_\varepsilon(x)$ of the planar zero-boundary GFF have a jointly continuous version with variance $\log(1/\varepsilon) + \log \operatorname{CR}(x; D)$, and are a Brownian motion in $\log(1/\varepsilon)$.

Let $h$ be the continuum zero-boundary GFF on a proper simply connected planar domain $D$, normalized as in Duplantier and Sheffield, so that its covariance is $G_D(x, y) = \log\frac{1}{|x - y|} + \log \operatorname{CR}(x; D) + o(1)$ as $y \to x$, where $\operatorname{CR}(x; D)$ is the conformal radius of $D$ seen from $x$; in particular $h$ is log-correlated. For $\varepsilon > 0$ with $B(x, \varepsilon) \subset D$, the **circle average** $h_\varepsilon(x)$ is obtained by integrating $h$ against uniform measure on $\partial B(x, \varepsilon)$. Then $(x, \varepsilon) \mapsto h_\varepsilon(x)$ has a jointly continuous version, with variance

$$
\operatorname{Var}\bigl(h_\varepsilon(x)\bigr) = \log\frac{1}{\varepsilon} + \log \operatorname{CR}(x; D),
$$

and for fixed $x \in D$ and $t_0 = \log(1/\operatorname{dist}(x, \partial D))$, the process $t \mapsto h_{e^{-(t_0 + t)}}(x) - h_{e^{-t_0}}(x)$ ($t \ge 0$) is a standard real Brownian motion.

## Depends on

- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)
- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)

## Proof depends on

- [Existence of Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)
- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)

## Sources

- B. Duplantier and S. Sheffield, *Liouville quantum gravity and KPZ*, Invent. Math. 185 (2011), 333–393, [Springer](https://doi.org/10.1007/s00222-010-0308-1), Section 3.1, Proposition 3.1 and Proposition 3.3.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492); numbering as in arXiv:2404.16642v2, Chapter 1, Section 1.12, Proposition 1.58, and Chapter 2, Lemma 2.2.
