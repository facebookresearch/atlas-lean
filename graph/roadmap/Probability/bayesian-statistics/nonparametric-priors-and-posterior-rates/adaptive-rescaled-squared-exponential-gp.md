# Adaptive posterior rates with a rescaled squared-exponential Gaussian process

A squared-exponential Gaussian process with a random inverse-Gamma length scale yields posteriors that contract at the minimax rate, up to logarithms, simultaneously for all Holder smoothness levels.

**Theorem (van der Vaart–van Zanten).** Let $W=(W_t)_{t\in\mathbb{R}^d}$ be the centered stationary Gaussian process on $\mathbb{R}^d$ with covariance $E[W_sW_t]=\exp(-\|s-t\|^2)$, let $A$ be independent of $W$ with $A^d$ Gamma-distributed, and let $X_1,\dots,X_n$ be i.i.d. from a continuous positive density $f_0$ on $[0,1]^d$. Use as prior the law of

$$
t\mapsto\frac{e^{W_{At}}}{\int_{[0,1]^d}e^{W_{As}}ds},\qquad t\in[0,1]^d,
$$

and let $w_0=\log f_0$ and $h$ be the Hellinger distance. Then $\Pi\bigl(f:h(f,f_0)\ge M\varepsilon_n\mid X_1,\dots,X_n\bigr)\to0$ in probability for every large $M$, with:

1. $\varepsilon_n=n^{-\alpha/(2\alpha+d)}(\log n)^{(4\alpha+d)/(4\alpha+2d)}$ if $w_0\in C^\alpha([0,1]^d)$ for some $\alpha>0$;
2. $\varepsilon_n=n^{-1/2}(\log n)^{d+1}$ if $w_0$ is the restriction to $[0,1]^d$ of a function $g$ on $\mathbb{R}^d$ with $\int e^{\gamma\|\lambda\|^r}|\hat g(\lambda)|^2d\lambda<\infty$ for some $\gamma>0$ and $r\ge2$ (and $n^{-1/2}(\log n)^{d+1+d/(2r)}$ if $0<r<2$).

The same rates hold for fixed-design regression with Gaussian errors in the empirical $L^2$ norm, with the prior $(W_{At})_{t\in[0,1]^d}$ for the regression function.

The rate in case 1 is the minimax rate up to a logarithmic factor for every $\alpha>0$, although the prior does not depend on $\alpha$; with $A$ fixed, the squared-exponential process gives only logarithmic rates for finitely smooth $w_0$.

## Expansion

Compute the RKHS of the rescaled process $t\mapsto W_{at}$ through its spectral measure $\mu_a$, and bound its small-ball exponent and the approximation of Hölder or Fourier-regular functions by RKHS elements of controlled norm as functions of $a$. Integrate these bounds against the law of $A$ to verify the prior-mass, sieve and entropy inequalities in the uniform norm with the displayed rates. Transfer to Hellinger contraction for the exponentiated prior, or to empirical $L^2$ contraction for regression, through the general contraction theorem.

## Depends on

- [Van der Vaart-van Zanten theorem: posterior rates for Gaussian process priors](gaussian-process-prior-contraction-rates.md)

## Proof depends on

- [Van der Vaart-van Zanten theorem: posterior rates for Gaussian process priors](gaussian-process-prior-contraction-rates.md)

## Sources

- A. W. van der Vaart and J. H. van Zanten, *Adaptive Bayesian estimation using a Gaussian random field with inverse Gamma bandwidth*, Annals of Statistics 37(5B) (2009), 2655–2675, Theorems 2.1 and 2.2, <https://doi.org/10.1214/08-AOS678>.
