# Asymptotic normality of the Nadaraya–Watson estimator

The Nadaraya–Watson kernel regression estimator is asymptotically normal at rate $\sqrt{nh}$, with a population smoothing bias $O(h^2)$ that depends on the design density and a variance proportional to the conditional variance divided by the design density.

**Theorem (Nadaraya–Watson asymptotics).** Let $(X_i, Y_i)$ be i.i.d. with $X$ having density $p$, regression function $m(x) = \mathbb{E}[Y \mid X = x]$ and conditional variance $\sigma^2(x) = \operatorname{Var}(Y \mid X = x)$. Fix an interior point $x$ with $p(x) > 0$, $p$ continuously differentiable and $m$ twice continuously differentiable near $x$, $\sigma^2$ continuous at $x$, and $\mathbb{E}[|Y|^{2+\delta} \mid X = \cdot]$ bounded near $x$ for some $\delta > 0$. Let $K$ be a bounded symmetric probability density with compact support and $\mu_2(K) = \int u^2K$, and let $h \to 0$ with $nh \to \infty$ and $nh^5 \to c \in [0, \infty)$. For

$$
\hat m(x) = \frac{\sum_{i=1}^n K((x - X_i)/h) Y_i}{\sum_{i=1}^n K((x - X_i)/h)} \quad \text{when the denominator is positive}, \qquad \hat m(x) = 0 \text{ otherwise},
$$

one has (the zero-denominator event has probability tending to zero because $(nh)^{-1}\sum_i K((x - X_i)/h) \to p(x) > 0$ in probability)

$$
\sqrt{nh}\,\bigl(\hat m(x) - m(x)\bigr) \rightsquigarrow N\Bigl( \sqrt{c}\, \mu_2(K)\Bigl(\frac{m''(x)}{2} + \frac{m'(x)p'(x)}{p(x)}\Bigr),\ \frac{\sigma^2(x)\int K^2}{p(x)} \Bigr).
$$

## Expansion

The node needs: the ratio decomposition $\hat m(x) - m(x) = [\hat g(x) - m(x)\hat p(x)]/\hat p(x)$, valid when $\hat p(x) > 0$, with $\hat p$ the kernel density estimator of $p$ and $\hat g$ the kernel estimate of $mp$; consistency $\hat p(x) \to p(x)$ from the kernel density pages; a bias expansion of $\mathbb{E}[\hat g(x) - m(x)\hat p(x)]$ to order $h^2$ using Taylor expansions of $m$ and $p$; and the Lyapunov central limit theorem for the centred numerator, using the $2+\delta$ conditional moment. Slutsky's lemma combines the pieces.

## Depends on

- [Parzen's asymptotic normality of kernel density estimators](parzen-asymptotic-normality-of-kernel-density-estimators.md)

## Proof depends on

- [Parzen's asymptotic normality of kernel density estimators](parzen-asymptotic-normality-of-kernel-density-estimators.md)
- [Lindeberg–Feller central limit theorem](../../central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Sources

- E. F. Schuster, "Joint asymptotic distribution of the estimated regression function at a finite number of distinct points", *The Annals of Mathematical Statistics*, 1972, Theorem, <https://doi.org/10.1214/aoms/1177692703>.
- J. Fan and I. Gijbels, "Local Polynomial Modelling and Its Applications", *Chapman and Hall*, 1996, Section 3.2, <https://doi.org/10.1201/9780203748725>.
