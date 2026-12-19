# Riesz variation characterizes uniform rectifiability

**Theorem (Mas and Tolsa, Theorem 1.3).** Let $1\le n<d$ be integers, let $\rho>2$, and let $\mu$ be an $n$-dimensional Ahlfors–David regular Radon measure on $\mathbb R^d$. Then $\mu$ is uniformly $n$-rectifiable if and only if there is a finite constant $C$ such that

$$
\|V_\rho(R^\mu f)\|_{L^2(\mu)}\le C\|f\|_{L^2(\mu)}\qquad\text{for every }f\in L^2(\mu).
$$

Here $R^\mu f$ denotes the family of hard truncations. Its member at radius $\epsilon>0$ is

$$
R^\mu_\epsilon f(x)=\int_{|x-y|>\epsilon}\frac{x-y}{|x-y|^{n+1}}f(y)\,d\mu(y).
$$

The variation at $x$ is

$$
V_\rho(R^\mu f)(x)=\sup_{(\epsilon_m)_{m\in\mathbb Z}}\left(\sum_{m\in\mathbb Z}\big|R^\mu_{\epsilon_{m+1}}f(x)-R^\mu_{\epsilon_m}f(x)\big|^\rho\right)^{1/\rho},
$$

where the pointwise supremum ranges over decreasing sequences of positive radii and $|\cdot|$ denotes the Euclidean norm. Thus the estimate measures successive differences before taking the $L^2(\mu)$ norm; it is not merely a uniform bound on the norms of the individual truncations.

## Depends on

- [Ahlfors Regular](../../Analysis/harmonic-analysis/higher-dimensional-riesz-transforms-and-uniform/ahlfors-regular.md)
- [Truncated Riesz Transform](../../Analysis/harmonic-analysis/higher-dimensional-riesz-transforms-and-uniform/truncated-riesz-transform.md)
- [Uniformly Rectifiable](../../Analysis/harmonic-analysis/higher-dimensional-riesz-transforms-and-uniform/uniformly-rectifiable.md)

## Sources

- A. Mas and X. Tolsa, *Variation for the Riesz transform and uniform rectifiability*, Journal of the European Mathematical Society 16 (2014), 2267–2321, <https://doi.org/10.4171/jems/487>, [publisher’s copy](https://ems.press/content/serial-article-files/31998): Section 1, p. 2267 (hard truncations), Definition 1.1, p. 2268 (variation), and Theorem 1.3 and the discussion immediately following it, p. 2270 (characterization and comparison of hypotheses).
