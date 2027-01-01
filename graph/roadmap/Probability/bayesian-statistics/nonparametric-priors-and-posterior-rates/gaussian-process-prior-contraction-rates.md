# Van der Vaart-van Zanten theorem: posterior rates for Gaussian process priors

For a Gaussian process prior, posterior contraction rates in density estimation and fixed-design regression are governed by the concentration function, which combines RKHS approximation of the truth with small-ball probabilities.

**Theorem (van der Vaart–van Zanten).** Let $W$ be a Borel measurable, centered Gaussian random element of a separable Banach space $(\mathbb{B},\|\cdot\|)$ with reproducing kernel Hilbert space $(\mathbb{H},\|\cdot\|_{\mathbb{H}})$, let $w_0$ lie in the closure of $\mathbb{H}$ in $\mathbb{B}$, and let

$$
\varphi_{w_0}(\varepsilon)=\inf_{h\in\mathbb{H}:\ \|h-w_0\|<\varepsilon}\tfrac12\|h\|_{\mathbb{H}}^2-\log\Pr(\|W\|<\varepsilon).
$$

1. If $\varepsilon_n>0$ satisfies $\varphi_{w_0}(\varepsilon_n)\le n\varepsilon_n^2$, then for every $C>1$ with $e^{-Cn\varepsilon_n^2}<\tfrac12$ there are measurable $\mathbb{B}_n\subseteq\mathbb{B}$ with $\log N(3\varepsilon_n,\mathbb{B}_n,\|\cdot\|)\le6Cn\varepsilon_n^2$, $\Pr(W\notin\mathbb{B}_n)\le e^{-Cn\varepsilon_n^2}$ and $\Pr(\|W-w_0\|<2\varepsilon_n)\ge e^{-n\varepsilon_n^2}$.

In parts 2 and 3, $W$ is a tight Gaussian element of $\ell^\infty(\mathcal{X})$, $w_0$ lies in its support, $\varphi_{w_0}$ is computed in the uniform norm, and $\varepsilon_n\to0$ is any sequence with $n\varepsilon_n^2\to\infty$ and $\varphi_{w_0}(\varepsilon_n)\le n\varepsilon_n^2$.

2. (Density estimation) If $X_1,\dots,X_n$ are i.i.d. with density $p_0$ relative to a finite measure $\nu$ on $\mathcal{X}$, $w_0=\log p_0$, $W$ has $\nu$-measurable sample paths, and the prior is the law of $p_W=e^{W}/\int e^{W}d\nu$, then $E_0\Pi_n\bigl(h(p_w,p_0)>M\varepsilon_n\mid X_1,\dots,X_n\bigr)\to0$ for all large $M$, where $h$ is the Hellinger distance.
3. (Fixed-design regression) Let $Y_i=w_0(x_i)+e_i$ with fixed $x_1,\dots,x_n\in\mathcal{X}$ and $e_i$ i.i.d. $N(0,\sigma_0^2)$. Let the prior make $W$ and $\sigma$ independent, with $\sigma$ having a Lebesgue density supported in an interval $[a,b]\subset(0,\infty)$ that contains $\sigma_0$ and bounded away from zero on $[a,b]$. If $W=0$ almost surely and $\sigma$ is unknown, assume also that this density is bounded on a neighbourhood of $\sigma_0$ in $[a,b]$. The model is $Y_i=w(x_i)+\sigma\epsilon_i$ with $\epsilon_i$ i.i.d. $N(0,1)$. Then $E_0\Pi_n\bigl(\|w-w_0\|_n+|\sigma-\sigma_0|>M\varepsilon_n\mid Y_1,\dots,Y_n\bigr)\to0$ for all large $M$, where $\|w\|_n^2=n^{-1}\sum_iw(x_i)^2$. The known-variance case $\sigma=\sigma_0$ is included and gives the same rate for $\|w-w_0\|_n$.

In the regression setting the loss is the empirical $L^2$ norm at the design points; nothing is claimed about the function away from the design.

## Expansion

Introduce Gaussian random elements in Banach spaces, their RKHS, and Borell's isoperimetric inequality and the Cameron–Martin shift inequality. Prove part 1: the prior-mass bound from the Cameron–Martin shift and Anderson's lemma, and the sieve $\mathbb{B}_n=\varepsilon_n\mathbb{B}_1+M_n\mathbb{H}_1$ with entropy controlled by the small-ball exponent. For parts 2 and 3, bound Hellinger distance, Kullback–Leibler divergence and its second moment between $p_w$ and $p_{w_0}$ by multiples of $\|w-w_0\|_\infty$ (with the factor $e^{\|w-w_0\|_\infty}$), respectively relate $\|\cdot\|_n$ to the uniform norm, and apply the general contraction theorem. If $\sigma$ is unknown, the prior mass near the truth has a further factor $\Pr(|\sigma-\sigma_0|<\varepsilon_n)\ge c\varepsilon_n$ for some $c>0$ and all large $n$. When $W$ is not almost surely zero, some $W(x)$ has positive variance, so $\varphi_{w_0}(\varepsilon)\ge\log(1/\varepsilon)-O(1)$ and this factor is at least $e^{-Cn\varepsilon_n^2}$ for a constant $C$. When $W=0$ almost surely, $\varphi_{w_0}=0$ and part 3 is the parametric rate for the scale: use quadratic bounds for the log likelihood and the two-sided bound for the density near $\sigma_0$. A lower bound for the density alone isn't enough in this case, because narrow high peaks close to $\sigma_0$ can attract the posterior.

## Depends on

- [Karhunen–Loève expansion of a Gaussian random series](../karhunen-loeve-expansion-of-a-gaussian-random-series.md)
- [Ghosal-Ghosh-van der Vaart posterior contraction theorem](../foundations-and-posterior-asymptotics/ghosal-ghosh-van-der-vaart-contraction-theorem.md)

## Proof depends on

- [Karhunen–Loève expansion of a Gaussian random series](../karhunen-loeve-expansion-of-a-gaussian-random-series.md)
- [Ghosal-Ghosh-van der Vaart posterior contraction theorem](../foundations-and-posterior-asymptotics/ghosal-ghosh-van-der-vaart-contraction-theorem.md)
- [Log marginal likelihood of Gaussian-process regression](../../../ComputerScience/machine-learning/supervised-learning/gaussian-process-regression/log-marginal-likelihood.md)

## Sources

- A. W. van der Vaart and J. H. van Zanten, *Rates of contraction of posterior distributions based on Gaussian process priors*, Annals of Statistics 36(3) (2008), 1435–1463, Theorems 2.1, 3.1 and 3.3, <https://doi.org/10.1214/009053607000000613>.
