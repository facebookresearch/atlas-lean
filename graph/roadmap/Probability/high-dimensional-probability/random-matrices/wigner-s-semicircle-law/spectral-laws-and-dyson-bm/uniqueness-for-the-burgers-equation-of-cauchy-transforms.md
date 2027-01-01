# Uniqueness for the complex Burgers equation among Cauchy transforms

Let $T<\infty$ and let $(\mu_t)_{t\in[0,T]}$ and $(\tilde\mu_t)_{t\in[0,T]}$ be weakly continuous families of probability measures on $\mathbb R$ with $\mu_0=\tilde\mu_0$. Suppose their Cauchy transforms $G_t(z)=\int(z-x)^{-1}d\mu_t(x)$ and $\tilde G_t$ both satisfy

$$
G_t(z)=G_0(z)-\int_0^tG_s(z)\,\partial_zG_s(z)\,ds,\qquad z\in\mathbb C\setminus\mathbb R,\ t\in[0,T].
$$

Then $\mu_t=\tilde\mu_t$ for every $t\in[0,T]$.

## Depends on

- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md), for the Cauchy transform, which is minus the Stieltjes transform

## Proof depends on

- [Lipschitz Picard–Lindelöf flow confined to a ball](../../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/local-existence-and-uniqueness-for-the-chordal-l/picard-exists-ball-family-lipschitz.md), for the characteristics
- [Stieltjes inversion formula](stieltjes-perron-inversion-and-weak-convergence.md), for the measure determined by its transform

## Proof sketch

Fix $t$ and a point $z$ with $y=\operatorname{Im}z>0$. The field $G_s(w)$ is continuous in time and locally Lipschitz in $w$; for $\operatorname{Im}w\ge y$ its modulus is at most $1/y$ and its derivative at most $1/y^2$. Its imaginary part is negative in the upper half-plane. So the characteristic $w'(s)=G_s(w(s))$ with $w(t)=z$, run backward in time, stays at height at least $y$ and exists down to time zero. The integral equation gives $\partial_sG_s=-G_s\,\partial_wG_s$, so $G_s(w(s))$ is constant along the characteristic. Hence $w(0)=z-tG_t(z)$ and

$$
G_t(z)=G_0\bigl(z-tG_t(z)\bigr).
$$

The same holds for $\tilde G_t$. The two arguments of $G_0$ lie at height at least $y$, so by the bound on the derivative $|G_t(z)-\tilde G_t(z)|\le\frac{t}{y^2}|G_t(z)-\tilde G_t(z)|$, and the two values agree when $y^2>t$. By the identity theorem $G_t=\tilde G_t$ on the upper half-plane, and the inversion formula gives $\mu_t=\tilde\mu_t$. No density of the measures is needed.

## Expansion

A good expansion states on separate pages: that $(t,z)\mapsto G_t(z)$ is continuously differentiable on $[0,T]\times\mathbb C_+$ with $\partial_tG_t=-G_t\,\partial_zG_t$; the functional equation $G_t(z)=G_0(z-tG_t(z))$ of the sketch, or the forward identity $G_t(z_0+tG_0(z_0))=G_0(z_0)$ for $(\operatorname{Im}z_0)^2\ge2T$; and the conclusion that $G_0$ determines $G_t$, hence $\mu_t$.

## Sources

- The main result is derived here.
- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 4, Section 4.3, Lemma 4.3.15, for the corresponding step in the proof of Proposition 4.3.10, by characteristics run forward in time; read in the [authors' draft](http://cims.nyu.edu/~zeitouni/cupbook.pdf).
- S. Andraus and M. Katori, [*Characterizations of the hydrodynamic limit of the Dyson model*](https://arxiv.org/abs/1602.00449v1), RIMS Kôkyûroku Bessatsu B59 (2016), 157–173, Theorem I.2(ii), (1.10), for the functional equation when $\mu_t$ has a density.
