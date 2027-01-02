# Hellinger accuracy of the Gaussian-mixture NPMLE and empirical Bayes denoising

The nonparametric maximum likelihood estimator of a Gaussian location mixture density attains a nearly parametric Hellinger rate when the dimension is fixed and the means lie in a fixed compact set, and the induced empirical Bayes denoiser nearly matches the oracle Bayes risk.

**Theorem (Saha–Guntuboyina).** Let $n\ge2$, let $X_i\sim N_d(\theta_i,I_d)$ be independent, $i\le n$, let $\bar G_n=n^{-1}\sum_i\delta_{\theta_i}$, $\bar f_n=f_{\bar G_n}$ with $f_G=\int\varphi_d(\cdot-\theta)G(d\theta)$, and let $\hat f_n=f_{\hat G_n}$ for an NPMLE $\hat G_n$ over all probability measures on $\mathbb{R}^d$. For a nonempty compact $S\subseteq\mathbb{R}^d$ let $S^1=\{x:d(x,S)\le1\}$, and for $M\ge\sqrt{10\log n}$ let

$$
\varepsilon_n^2(M,S,\bar G_n)=\mathrm{Vol}(S^1)\frac{M^d}{n}(\sqrt{\log n})^{d+2}+(\log n)\inf_{p\ge(d+1)/(2\log n)}\Bigl(\frac{2\mu_p(d_S,\bar G_n)}{M}\Bigr)^p,\qquad \mu_p(d_S,G)=\Bigl(\int d(\theta,S)^pG(d\theta)\Bigr)^{1/p}.
$$

There is $C_d$ depending only on $d$ such that, for every such $S$ and $M$:

1. $E\,h^2(\hat f_n,\bar f_n)\le C_d\,\varepsilon_n^2(M,S,\bar G_n)$, where $h$ is the Hellinger distance;
2. with $\hat\theta_i=X_i+\nabla\hat f_n(X_i)/\hat f_n(X_i)$ and the oracle rule $\hat\theta_i^*=X_i+\nabla\bar f_n(X_i)/\bar f_n(X_i)$,

$$
\frac1n\sum_{i=1}^nE\|\hat\theta_i-\hat\theta_i^*\|^2\le C_d\,\varepsilon_n^2(M,S,\bar G_n)\,(\sqrt{\log n})^{\max(d-2,6)} .
$$

In particular, if all $\theta_i\in S$ the second term in $\varepsilon_n^2$ vanishes and $M=\sqrt{10\log n}$ gives $\varepsilon_n^2=10^{d/2}\,\mathrm{Vol}(S^1)(\log n)^{d+1}/n$.

Part 2 compares the fitted rule with the oracle rule, not with the means. A risk bound for the means follows with the cross term retained, for instance $\bigl(n^{-1}\sum_iE\|\hat\theta_i-\theta_i\|^2\bigr)^{1/2}\le\bigl(n^{-1}\sum_iE\|\hat\theta_i^*-\theta_i\|^2\bigr)^{1/2}+\bigl(n^{-1}\sum_iE\|\hat\theta_i-\hat\theta_i^*\|^2\bigr)^{1/2}$ by Minkowski's inequality.

## Expansion

For the Hellinger bound, combine a metric-entropy bound for Gaussian mixtures with mixing measures concentrated near $S$ (moment matching with $O_d((\log n)^d)$ atoms per unit cell) with a likelihood-ratio inequality for estimators whose likelihood is at least that of $\bar f_n$, and control mass of $\bar G_n$ far from $S$ by the moments $\mu_p$. For the denoising bound, relate $\|\nabla\hat f_n/\hat f_n-\nabla\bar f_n/\bar f_n\|$ at the observations to the Hellinger distance on the region where $\bar f_n$ is not too small, using derivative bounds for Gaussian mixtures, and bound the contribution of the small-density region by Gaussian tail estimates and regularization of the score.

## Depends on

- [Marginal density of a Gaussian location mixture](../gaussian-mixture-density.md)
- [Tweedie's formula](../gaussian-posterior-mean-eq-add-mul-deriv.md)
- [Kiefer-Wolfowitz consistency of the nonparametric MLE of a mixing distribution](kiefer-wolfowitz-npmle-consistency.md)

## Proof depends on

- [Marginal density of a Gaussian location mixture](../gaussian-mixture-density.md)
- [Tweedie's formula](../gaussian-posterior-mean-eq-add-mul-deriv.md)
- [Kiefer-Wolfowitz consistency of the nonparametric MLE of a mixing distribution](kiefer-wolfowitz-npmle-consistency.md)

## Sources

- S. Saha and A. Guntuboyina, *On the nonparametric maximum likelihood estimator for Gaussian location mixture densities with application to Gaussian denoising*, Annals of Statistics 48(2) (2020), 738–762, Section 2, <https://doi.org/10.1214/19-AOS1817>.
