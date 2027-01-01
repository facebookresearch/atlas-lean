# Adaptive posterior rates with a rescaled squared-exponential Gaussian process

A squared-exponential Gaussian process whose length scale raised to the power $d$ has an inverse-Gamma distribution yields posteriors that contract at rates adapting to the Holder smoothness of the truth. In density estimation these are the minimax rates over fixed Holder balls, up to logarithms, simultaneously for all smoothness levels.

**Theorem (van der Vaart–van Zanten).** Let $W=(W_t)_{t\in\mathbb{R}^d}$ be the centered stationary Gaussian process on $\mathbb{R}^d$ with covariance $E[W_sW_t]=\exp(-\|s-t\|^2)$, let $A$ be independent of $W$ with $A^d$ Gamma-distributed, and let $X_1,\dots,X_n$ be i.i.d. from a continuous positive density $f_0$ on $[0,1]^d$. Use as prior the law of

$$
t\mapsto\frac{e^{W_{At}}}{\int_{[0,1]^d}e^{W_{As}}ds},\qquad t\in[0,1]^d,
$$

and let $w_0=\log f_0$ and $h$ be the Hellinger distance. Then $\Pi\bigl(f:h(f,f_0)\ge M\varepsilon_n\mid X_1,\dots,X_n\bigr)\to0$ in probability for every large $M$, with:

1. $\varepsilon_n=n^{-\alpha/(2\alpha+d)}(\log n)^{(4\alpha+d)/(4\alpha+2d)}$ if $w_0\in C^\alpha([0,1]^d)$ for some $\alpha>0$;
2. $\varepsilon_n=n^{-1/2}(\log n)^{d+1}$ if $w_0$ is the restriction to $[0,1]^d$ of a function $g$ on $\mathbb{R}^d$ with $\int e^{\gamma\|\lambda\|^r}|\hat g(\lambda)|^2d\lambda<\infty$ for some $\gamma>0$ and $r\ge2$ (and $n^{-1/2}(\log n)^{d+1+d/(2r)}$ if $0<r<2$).

The same rates hold in the empirical $L^2$ norm for fixed-design regression with independent $N(0,\sigma_0^2)$ errors, $\sigma_0>0$ known, with the prior $(W_{At})_{t\in[0,1]^d}$ for the regression function, when the true regression function satisfies the corresponding regularity condition.

In density estimation the rate in case 1 is, for every $\alpha>0$, the minimax rate over a fixed Hölder ball of smoothness $\alpha$ up to a logarithmic factor, although the prior does not depend on $\alpha$. For fixed-design regression only the upper bound is claimed: if all design points coincide, the sample mean has the faster rate $n^{-1/2}$. If $A$ is replaced by a constant $a>0$, the [general theorem](gaussian-process-prior-contraction-rates.md) gives for $w_0\in C^\alpha([0,1]^d)$ only the logarithmic rate $K(\log n)^{-\alpha/2}$ with some constant $K$, in density estimation and in this regression setting. That is an upper bound for this prior, not a lower bound for every $w_0$ or every design. For some truths the rate is logarithmic indeed: in regression with independent design points whose density on $[0,1]^d$ is bounded away from zero and infinity, and with $a=1$, let the true function be supported in $(0,1)^d$, lie in the Sobolev space $H^\beta([0,1]^d)$ for some $\beta>d/2$, and have a Fourier transform of absolute value at least a positive multiple of $\|\lambda\|^{-k}$ for all $\|\lambda\|\ge1$ and some $k>0$; then there is $l>0$ such that the posterior probability of the $L^2$ ball of radius $(\log n)^{-l}$ around it tends to zero in mean (van der Vaart and van Zanten 2011, Theorem 8).

## Expansion

Compute the RKHS of the rescaled process $t\mapsto W_{at}$ through its spectral measure $\mu_a$, and bound its small-ball exponent and the approximation of Hölder or Fourier-regular functions by RKHS elements of controlled norm as functions of $a$. Integrate these bounds against the law of $A$ to verify the prior-mass, sieve and entropy inequalities in the uniform norm with the displayed rates. Transfer to Hellinger contraction for the exponentiated prior, or to empirical $L^2$ contraction for regression, through the general contraction theorem. For a constant scale $a$, extend $w_0$ to a compactly supported function in $C^\alpha(\mathbb{R}^d)$ and multiply its Fourier transform by a smooth cutoff that is $1$ for $\|\lambda\|\le R/2$ and $0$ for $\|\lambda\|\ge R$, with $R=c\sqrt{\log n}$ and $0<c<2a$. The uniform error is $O(R^{-\alpha})$; the squared RKHS norm of the resulting function is $O(e^{R^2/(4a^2)})=O(n^{c^2/(4a^2)})$, because the spectral density of $W_{a\,\cdot}$ is a multiple of $e^{-\|\lambda\|^2/(4a^2)}$; and the small-ball exponent is $O((\log(1/\varepsilon))^{1+d})$. So the concentration inequality of the general theorem holds at $\varepsilon_n=K(\log n)^{-\alpha/2}$ for large $K$ and $n$.

## Depends on

- [Van der Vaart-van Zanten theorem: posterior rates for Gaussian process priors](gaussian-process-prior-contraction-rates.md)

## Proof depends on

- [Van der Vaart-van Zanten theorem: posterior rates for Gaussian process priors](gaussian-process-prior-contraction-rates.md)

## Sources

- A. W. van der Vaart and J. H. van Zanten, *Adaptive Bayesian estimation using a Gaussian random field with inverse Gamma bandwidth*, Annals of Statistics 37(5B) (2009), 2655–2675, Theorems 2.1 and 2.2, <https://doi.org/10.1214/08-AOS678>.
- A. W. van der Vaart and J. H. van Zanten, *Information rates of nonparametric Gaussian process methods*, Journal of Machine Learning Research 12 (2011), 2095–2119, Section 3.2, Lemmas 6 and 7 and Theorem 8 (constant scale, with Sobolev in place of Hölder classes), <https://jmlr.org/papers/v12/vandervaart11a.html>.
