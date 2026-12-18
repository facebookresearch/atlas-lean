# Wasserstein contraction for reflection-coupled Langevin Euler steps

Let $d\ge 1$, let $U\in C^2(\mathbb R^d,\mathbb R)$ have $L$-Lipschitz gradient ($L>0$), and suppose there are $R_0\ge 0$ and $m>0$ such that $\langle \nabla U(x)-\nabla U(y),x-y\rangle\ge m\|x-y\|_2^2$ whenever $\|x-y\|_2>R_0$. For step size $h>0$, let $P_h$ be the transition of the unadjusted Langevin chain

$$
X_{n+1}=X_n-h\nabla U(X_n)+\sqrt{2h}\,\xi_{n+1},
$$

with independent standard $d$-dimensional Gaussian vectors $\xi_{n+1}$. Couple two transitions by reflecting the Gaussian proposals with maximal coalescence, using the post-drift means $x-h\nabla U(x)$ and $y-h\nabla U(y)$ and covariance $2hI_d$.

In Eberle–Majka's normalization, put $s=2h$, $\ell=L/2$, $K=m/2$, and choose $R>R_0$ with $R>0$. The drift is then $b=-\nabla U/2$, with Lipschitz and one-sided Lipschitz constants both taken as $\ell$; thus $\Lambda=\min(\ell,\ell+\ell^2s/2)=\ell$. Let $\varphi_{0,1}$ be the standard normal density and put

$$
c_0=4\min\!\left(\int_0^{1/2}u^2\bigl(1-e^{u-1/2}\bigr)\varphi_{0,1}(u)\,du,\ (1-e^{-1})\int_0^{1/2}u^3\varphi_{0,1}(u)\,du\right),
$$

so that $c_0\ge0.007$ is the constant of the source's Lemma 2.7, from its proof in §6. Set

$$
q=7c_0^{-1}\Lambda R,\qquad r_1=(1+s\ell)R,
\qquad f_h(r)=\int_0^r\exp(-q(u\wedge r_1))\,du,
$$

$$
a=\min\!\left(\frac{K}{2},\frac{245\Lambda^2R^2}{24c_0}\right)
   \exp\!\left(-\frac{49\Lambda R^2}{6c_0}\right),
\qquad h_0=\frac{1}{2\ell}\min\!\left(\frac16,\frac K\ell,
              \frac{\ell R^2}{3},\frac{c_0^2}{970\ell R^2}\right).
$$

For $0<h\le h_0$, the coupled next states $X',Y'$ satisfy

$$
\mathbb E_{x,y}[f_h(\|X'-Y'\|_2)]\le (1-c_h) f_h(\|x-y\|_2),\qquad c_h=2ha\in(0,1).
$$

The function $f_h$ is increasing and concave with $e^{-qr_1}r\le f_h(r)\le r$. Writing $W_{f_h}$ for the $L^1$-Wasserstein distance for $d_{f_h}(x,y)=f_h(\|x-y\|_2)$, the resulting iterated kernel bound is

$$
W_{f_h}(\mu P_h^n,\nu P_h^n)\le (1-c_h)^n W_{f_h}(\mu,\nu)
\quad (n\ge 0)
$$

for all Borel probability measures $\mu,\nu$ with finite first moments. No Metropolis correction is applied.

For a related convergence bound rather than a pairwise contraction statement, see [Wasserstein convergence of Langevin Monte Carlo (Dalalyan)](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/langevin-monte-carlo/wasserstein-lmc-le.md).

## Depends on

- [Wasserstein contraction of Markov kernels](wasserstein-contraction-of-markov-kernels.md)
- [Reflection coupling of isotropic Gaussian proposals](reflection-coupling-for-gaussian-proposals.md)

## Proof depends on


- [Exact coalescence probability of reflection-coupled Gaussians](reflection-coupling-maximal-gaussian-coalescence.md)
- [Distance after one reflection-maximal Gaussian step](reflection-maximal-gaussian-step-distance-bounds.md), for $\hat\beta=0$ and the lower bound on $\hat\alpha$ (Lemma 2.7 (i) and (ii)).
- [Wasserstein contraction of Markov kernels](wasserstein-contraction-of-markov-kernels.md)
- [Global mean distance drift of reflection-coupled Euler steps](euler-global-mean-distance-drift.md)
- [Mean distance drift at large separation for reflection-coupled Euler steps](euler-large-separation-distance-drift.md)

## Sources

- A. Eberle and M. B. Majka, *Quantitative contraction rates for Markov chains on general state spaces*, Electronic Journal of Probability 24 (2019), paper no. 26, 1–36, §2.4, (2.36)–(2.41), Lemma 2.7, Theorem 2.12, and Remark 2.13; §6 for the Euler contraction proof, [DOI:10.1214/19-EJP287](https://doi.org/10.1214/19-EJP287), with the locators checked against [arXiv:1808.07033v1](https://arxiv.org/abs/1808.07033v1). The source writes its step size as $h$, with noise covariance $hI_d$; here that quantity is $s=2h$, so that $h$ stays the step of the Langevin chain.
