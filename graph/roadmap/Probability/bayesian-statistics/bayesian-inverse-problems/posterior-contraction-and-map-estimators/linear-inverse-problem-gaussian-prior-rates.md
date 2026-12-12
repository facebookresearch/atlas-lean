# Posterior contraction for linear inverse problems with Gaussian priors

For mildly ill-posed linear inverse problems with Gaussian priors, the unscaled posterior contracts at the minimax rate over Sobolev balls when the prior regularity matches the truth, a prior rescaled at the rate given below attains it whenever beta <= 1+2alpha+2p, and oversmoothing priors can give credible balls whose coverage tends to zero for some truths.

**Theorem (Knapik–van der Vaart–van Zanten).** Observe $Y=K\mu+n^{-1/2}Z$ in the sequence form $Y_i=\kappa_i\mu_i+n^{-1/2}Z_i$, $i\ge1$, with $Z_i$ i.i.d. $N(0,1)$ and singular values $\kappa_i\asymp i^{-p}$ for some $p\ge0$ (so $K$ is compact when $p>0$ and boundedly invertible when $p=0$). Let the prior be $\mu_i\sim N(0,\tau_n^2i^{-1-2\alpha})$ independently, with $\tau_n>0$ and $\alpha>0$, independent of the noise $(Z_i)$, and let $\mu_0\in S^\beta=\{\mu:\sum_ii^{2\beta}\mu_i^2<\infty\}$, $\beta>0$. Then:

1. (Contraction) $E_{\mu_0}\Pi_n(\mu:\|\mu-\mu_0\|_2\ge M_n\varepsilon_n\mid Y)\to0$ for every $M_n\to\infty$, uniformly over $\mu_0$ in balls of $S^\beta$, where

$$
\varepsilon_n=(n\tau_n^2)^{-\left(\frac{\beta}{1+2\alpha+2p}\wedge1\right)}+\tau_n(n\tau_n^2)^{-\frac{\alpha}{1+2\alpha+2p}} .
$$

In particular $\varepsilon_n\asymp n^{-(\alpha\wedge\beta)/(1+2\alpha+2p)}$ for $\tau_n\equiv1$, and $\varepsilon_n\asymp n^{-\beta/(1+2\beta+2p)}$ (the minimax rate) if $\beta\le1+2\alpha+2p$ and $\tau_n\asymp n^{(\alpha-\beta)/(1+2\beta+2p)}$. This is a shrinking rate when $n\tau_n^2\to\infty$ and $\varepsilon_n\to0$; otherwise the statement is only a tail bound.
2. (Credibility, $\tau_n\equiv1$) For the credible ball $\{\mu:\|\mu-E[\mu\mid Y]\|_2\le r_{n,\gamma}\}$ of posterior mass $1-\gamma$, with $0<\gamma<1$ fixed: if $\alpha<\beta$ its coverage tends to $1$ uniformly over $\|\mu_0\|_\beta\le1$; if $\alpha>\beta$ there is a fixed $\mu_0\in S^\beta$ for which its coverage tends to $0$; if $\alpha=\beta$, it tends to $1$ for every fixed $\mu_0\in S^\beta$, while for every $c\in[0,1)$ there are $\mu_0^n$ bounded in $S^\beta$ along which it tends to $c$.

Oversmoothing destroys coverage only for some truths: at $\mu_0=0$ the centred posterior mean has smaller spread than the posterior, so the coverage is at least $1-\gamma$. The failure comes from the bias of the posterior mean for truths with energy at the frequencies the prior suppresses.

## Expansion

Compute the posterior coordinatewise: given $Y$ the $\mu_i$ are independent normal with explicit means and variances depending on $\kappa_i$, $\tau_n$ and $\alpha$. Bound the posterior mean's bias and variance by sums over $i$ that split at the frequency $i\approx(n\tau_n^2)^{1/(1+2\alpha+2p)}$, and bound the posterior spread similarly. Derive the rate statements from these sums and Markov's inequality, and the coverage statements from comparing the credible radius with the bias.

## Depends on

- [Gaussian conjugacy for linear inverse problems in Hilbert space](gaussian-conjugacy-for-linear-inverse-problems.md)

## Proof depends on

- [Gaussian conjugacy for linear inverse problems in Hilbert space](gaussian-conjugacy-for-linear-inverse-problems.md)

## Sources

- B. T. Knapik, A. W. van der Vaart and J. H. van Zanten, *Bayesian inverse problems with Gaussian priors*, Annals of Statistics 39(5) (2011), 2626–2657, Section 4, <https://doi.org/10.1214/11-AOS920>.
