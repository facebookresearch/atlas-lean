# Uniqueness for the complex Burgers equation among Cauchy transforms

Let $T<\infty$ and let $(\mu_t)_{t\in[0,T]}$ and $(\tilde\mu_t)_{t\in[0,T]}$ be weakly continuous families of probability measures on $\mathbb R$ with $\mu_0=\tilde\mu_0$. Suppose their Cauchy transforms $G_t(z)=\int(z-x)^{-1}d\mu_t(x)$ and $\tilde G_t$ both satisfy

$$
G_t(z)=G_0(z)-\int_0^tG_s(z)\,\partial_zG_s(z)\,ds,\qquad z\in\mathbb C\setminus\mathbb R,\ t\in[0,T].
$$

Then $\mu_t=\tilde\mu_t$ for every $t\in[0,T]$.

## Depends on

- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md), for the Cauchy transform, which is minus the Stieltjes transform

## Proof depends on

- [Stieltjes inversion formula](stieltjes-perron-inversion-and-weak-convergence.md), for the measure determined by its transform

## Expansion

A good expansion first compares the statement with the uniqueness step in the book cited below. It then states on separate pages: that $(t,z)\mapsto G_t(z)$ is continuously differentiable on $[0,T]\times\mathbb C_+$ with $\partial_tG_t=-G_t\,\partial_zG_t$; the identity $G_t(z_0+tG_0(z_0))=G_0(z_0)$ for $(\operatorname{Im}z_0)^2\ge2T$; and the conclusion that $G_0$ determines $G_t$, hence $\mu_t$.

## Sources

- The main result is derived here.
- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 4, Section 4.3, Lemma 4.3.15 (not read; unverified), for the corresponding step in the proof of Proposition 4.3.10.
