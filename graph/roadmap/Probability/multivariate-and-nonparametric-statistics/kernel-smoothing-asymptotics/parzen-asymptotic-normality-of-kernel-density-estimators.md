# Parzen's asymptotic normality of kernel density estimators

The kernel density estimator is asymptotically normal at each continuity point $x$ of the density with $f(x) > 0$, with variance asymptotic to $f(x)\int K^2/(nh)$, and under the smoothness, symmetry and moment conditions below its mean integrated squared error is minimized asymptotically by bandwidths of order $n^{-1/5}$.

**Theorem (Parzen; Rosenblatt).** Let $X_1, X_2, \dots$ be i.i.d. real with density $f$, let $K$ be a bounded probability density with $\int |u| K(u)\,du < \infty$ and $|u|K(u) \to 0$ as $|u| \to \infty$, and let $h = h_n \to 0$ with $n h_n \to \infty$. The kernel density estimator $\hat f_n(x) = (n h)^{-1}\sum_{i=1}^n K((x - X_i)/h)$ satisfies, at every continuity point $x$ of $f$ with $f(x) > 0$,

$$
\frac{\hat f_n(x) - \mathbb{E}\hat f_n(x)}{\sqrt{\operatorname{Var}\hat f_n(x)}} \rightsquigarrow N(0, 1), \qquad n h\, \operatorname{Var}\hat f_n(x) \to f(x)\int K(u)^2\,du .
$$

If moreover $f$ is bounded, twice continuously differentiable with $f'' \in L^2(\mathbb{R})$, and $K$ is symmetric with $\mu_2(K) = \int u^2 K(u)\,du < \infty$, then

$$
\mathbb{E}\int (\hat f_n - f)^2 = \frac{\int K^2}{n h} + \frac{h^4}{4}\mu_2(K)^2 \int (f'')^2 + o\Bigl(\frac{1}{nh} + h^4\Bigr),
$$

minimized asymptotically by $h^\ast = \bigl(\int K^2 / (\mu_2(K)^2 \int (f'')^2)\bigr)^{1/5} n^{-1/5}$, giving mean integrated squared error of order $n^{-4/5}$.

## Expansion

The node needs: Bochner's lemma $h^{-1}\int g(u)K((x-u)/h)\,du \to g(x)\int K$ at continuity points, giving the limits of the mean and of $nh$ times the variance; the Lindeberg–Feller central limit theorem for the triangular array $(nh)^{-1/2}[K((x - X_i)/h) - \mathbb{E}K(\cdot)]$, where boundedness of $K$ and $nh \to \infty$ give the Lindeberg condition; and, for the integrated risk, an $L^2$ argument rather than a pointwise one: by Taylor's formula with integral remainder, $h^{-2}(\mathbb{E}\hat f_n(x) - f(x)) - \tfrac12\mu_2(K)f''(x) = \int K(u)u^2\int_0^1(1-t)\bigl(f''(x - thu) - f''(x)\bigr)\,dt\,du$ (the first-order term vanishes by symmetry), whose $L^2(dx)$ norm tends to zero by Minkowski's integral inequality and continuity of translation in $L^2$ applied to $f''$; the integrated variance is $(nh)^{-1}\int K^2 - n^{-1}\int (K_h * f)^2 = (nh)^{-1}\int K^2 + O(n^{-1})$ for bounded $f$. Adding the two gives the asymptotic mean integrated squared error and its minimizer.

## Depends on

- [Kernel density estimator](../../nonparametric-survival/kernel-bias/kernel-density-estimation/kde.md)
- [Mean-squared-error consistency of the kernel density estimator](../../nonparametric-survival/kernel-bias/kernel-density-estimation/kde-mse-tends-to-zero.md)

## Proof depends on

- [Kernel density estimator](../../nonparametric-survival/kernel-bias/kernel-density-estimation/kde.md)
- [Mean-squared-error consistency of the kernel density estimator](../../nonparametric-survival/kernel-bias/kernel-density-estimation/kde-mse-tends-to-zero.md)
- [Pointwise bias of the KDE vanishes](../../nonparametric-survival/kernel-bias/kde-bias-tendsto-zero.md)
- [Lindeberg–Feller central limit theorem](../../central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Sources

- E. Parzen, "On estimation of a probability density function and mode", *The Annals of Mathematical Statistics*, 1962, Theorems 2A and 4A, <https://doi.org/10.1214/aoms/1177704472>.
- M. Rosenblatt, "Remarks on some nonparametric estimates of a density function", *The Annals of Mathematical Statistics*, 1956, Section 4, <https://doi.org/10.1214/aoms/1177728190>.
- B. W. Silverman, "Density Estimation for Statistics and Data Analysis", *Chapman and Hall*, 1986, Section 3.3, <https://doi.org/10.1201/9781315140919>.
