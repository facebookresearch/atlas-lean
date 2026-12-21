# Distance after one reflection-maximal Gaussian step

Let $d\ge 1$, $\sigma>0$ and $\mu_1,\mu_2\in\mathbb R^d$, and put $r=\|\mu_1-\mu_2\|_2$. Let $(X,Y)$ be the [reflection-maximal coupling](reflection-coupling-for-gaussian-proposals.md) of $\mathcal N(\mu_1,\sigma^2I_d)$ and $\mathcal N(\mu_2,\sigma^2I_d)$, and let $R'=\|X-Y\|_2$, which is $0$ when the two coalesce. Put $u(r)=\sigma\mathbf 1_{\{r<\sigma\}}$ and $l(r)=\sigma\mathbf 1_{\{r\ge\sigma\}}$, and

$$
\hat\beta=\mathbb E[R'-r],
\qquad
\hat\alpha=\mathbb E\Bigl[\bigl|\bigl((R'-r)\wedge u(r)\bigr)\vee\bigl(-l(r)\bigr)\bigr|^2\Bigr].
$$

Let $\varphi_{0,1}$ be the standard normal density and put

$$
c_0=4\min\!\left(\int_0^{1/2}u^2\bigl(1-e^{u-1/2}\bigr)\varphi_{0,1}(u)\,du,\ (1-e^{-1})\int_0^{1/2}u^3\varphi_{0,1}(u)\,du\right),
$$

so that $c_0\ge0.007$. Then:

1. $\hat\beta=0$, that is, $\mathbb E[R']=r$;
2. $\hat\alpha\ge c_0\,\min(r,\sigma)\,\sigma$.

In the source the Gaussian step has covariance $hI_d$ and the two means are $\hat x$ and $\hat y$; here $\sigma^2=h$, $\mu_1=\hat x$ and $\mu_2=\hat y$.

## Depends on

- [Reflection coupling of isotropic Gaussian proposals](reflection-coupling-for-gaussian-proposals.md)

## Proof depends on

- [Exact coalescence probability of reflection-coupled Gaussians](reflection-coupling-maximal-gaussian-coalescence.md), for the collinear separation of the non-coalesced pair.

## Sources

- A. Eberle and M. B. Majka, *Quantitative contraction rates for Markov chains on general state spaces*, Electronic Journal of Probability 24 (2019), paper no. 26, 1–36, Lemma 2.7 (i) and (ii), the definitions (2.39)–(2.41) of the coupling and (2.43)–(2.47) of $u$, $l$, $\hat\beta$ and $\hat\alpha$, and §6, the proof of Lemma 2.7 (i), (ii) and (iii), [DOI:10.1214/19-EJP287](https://doi.org/10.1214/19-EJP287). The locators and the formula for $c_0$ were checked against [arXiv:1808.07033v1](https://arxiv.org/abs/1808.07033v1).
