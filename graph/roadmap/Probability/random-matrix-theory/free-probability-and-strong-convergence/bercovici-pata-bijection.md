# Bercovici-Pata bijection and free infinite divisibility

The Bercovici-Pata bijection matches classical and free infinitely divisible laws through their Lévy-Khintchine triplets, and classical and free limit theorems for triangular arrays converge simultaneously.

**Theorem (Bercovici and Pata).** A probability measure $\nu$ on $\mathbb{R}$ is freely infinitely divisible if for every $n$ there is $\nu_n$ with $\nu=\nu_n^{\boxplus n}$; Bercovici and Voiculescu showed this holds if and only if its Voiculescu transform has the form $\varphi_\nu(z)=\gamma+\int_{\mathbb{R}}\frac{1+xz}{z-x}\,\sigma(dx)$ for some $\gamma\in\mathbb{R}$ and finite Borel measure $\sigma$. Every classically infinitely divisible law $\mu$ has a unique representation

$$
\log\hat\mu(t)=i\gamma t+\int_{\mathbb{R}}\Big(e^{itx}-1-\frac{itx}{1+x^2}\Big)\frac{1+x^2}{x^2}\,\sigma(dx),
$$

where the integrand is defined at $x=0$ by its limit $-t^2/2$ (so $\sigma(\{0\})$ is the Gaussian variance). Let $\Lambda$ map such $\mu$ to the freely infinitely divisible law with the same $(\gamma,\sigma)$. Then $\Lambda$ is a bijection, a homomorphism for convolution ($\Lambda(\mu_1*\mu_2)=\Lambda(\mu_1)\boxplus\Lambda(\mu_2)$), and a homeomorphism for weak convergence; it maps Gaussian laws to semicircle laws and Poisson laws to free Poisson laws. Moreover, for every infinitely divisible $\mu$, probability measures $\mu_n$ and integers $k_n\to\infty$,

$$
\mu_n^{*k_n}\Rightarrow\mu\iff\mu_n^{\boxplus k_n}\Rightarrow\Lambda(\mu).
$$

## Expansion

Both convergences are equivalent to the same condition on $\mu_n$: $k_n\frac{x^2}{1+x^2}\mu_n(dx)\to\sigma$ weakly and $k_n\int\frac{x}{1+x^2}\mu_n(dx)\to\gamma$. For the classical side this is the Gnedenko-Kolmogorov criterion; for the free side Bercovici and Pata show that $k_n\varphi_{\mu_n}$ is uniformly close, on Stolz angles, to $k_n\int\frac{1+xz}{z-x}\frac{x^2}{1+x^2}\mu_n(dx)$ plus a drift term, which converge exactly under the same condition, using analytic estimates on reciprocal Cauchy transforms in Stolz angles. Pages needed: the Voiculescu transform and free Lévy-Khintchine representation, and the free accompanying-law approximation.

## Depends on

- [Free additive convolution and additivity of the analytic $R$-transform](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/free-additive-convolution-and-r-transform-additivity.md)
- [The R-transform](../../high-dimensional-probability/free-probability/r-transform.md)
- [Lévy–Khintchin representation on the real line](../../infinite-divisibility-regular-variation/levy-khintchin.md)

## Proof depends on

- [Free additive convolution and additivity of the analytic $R$-transform](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/free-additive-convolution-and-r-transform-additivity.md)
- [The R-transform](../../high-dimensional-probability/free-probability/r-transform.md)
- [Lévy–Khintchin representation on the real line](../../infinite-divisibility-regular-variation/levy-khintchin.md)
- [The free central limit theorem](../../high-dimensional-probability/free-probability/free-central-limit.md)
- [Free Poisson law and the Marchenko–Pastur correspondence](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/free-poisson-marchenko-pastur-correspondence.md)

## Sources

- H. Bercovici and V. Pata, Stable laws and domains of attraction in free probability theory (with an appendix by P. Biane), Annals of Mathematics 149(3) (1999), 1023-1060, main theorem, <https://doi.org/10.2307/121080>
- H. Bercovici and D. Voiculescu, Free convolution of measures with unbounded support, Indiana University Mathematics Journal 42(3) (1993), 733-773, free Lévy-Khintchine representation, <https://doi.org/10.1512/iumj.1993.42.42033>
