# Moreau summary assumptions for regularized M-estimation

Let $m,n$ be positive integers with $m/n\to\delta\in(0,\infty)$ as $n\to\infty$. Consider $y=Ax_0+z$, where $A\in\mathbb R^{m\times n}$ has i.i.d. $\mathcal N(0,1/n)$ entries, $x_0\in\mathbb R^n$, and $z\in\mathbb R^m$. Let $\mathcal L:\mathbb R^m\to\mathbb R$ and $f:\mathbb R^n\to\mathbb R$ be proper closed convex functions, and let $\lambda>0$.

For a function $\omega:\mathbb R^d\to\mathbb R$, a vector $v\in\mathbb R^d$, and $\tau>0$, the source writes its vector Moreau envelope as

$$
e_\omega(v;\tau):=\min_{b\in\mathbb R^d}\left\{\frac{\|v-b\|_2^2}{2\tau}+\omega(b)\right\}.
$$

Here $d$ is the dimension of $v$. In Section 3, Assumption 1(a), the summary functionals are continuous functions $L,F:\mathbb R\times\mathbb R_{>0}\to\mathbb R$ satisfying, for every $c\in\mathbb R$ and $\tau>0$,

$$
\frac{e_{\mathcal L}(cg+z;\tau)-\mathcal L(z)}{m}\xrightarrow{\mathbb P}L(c,\tau),\qquad
\frac{e_f(ch+x_0;\tau)-f(x_0)}{n}\xrightarrow{\mathbb P}F(c,\tau),
$$

where $g\sim\mathcal N(0,I_m)$ and $h\sim\mathcal N(0,I_n)$, with $I_m,I_n$ the identity matrices. The convergence is in probability over $z\sim p_z$, $x_0\sim p_{x_0}$, $g$, and $h$, where $p_z,p_{x_0}$ are the noise and signal laws.

Assumption 1(b) requires at least one of the following: there is a constant $C>0$ for which $\|z\|_2/\sqrt m\le C$ with probability approaching one, or

$$
\sup_{b\in\mathbb R^m}\sup_{s\in\partial\mathcal L(b)}\|s\|_2<\infty\qquad\text{for every }m\in\mathbb N.
$$

The source uses $\partial\mathcal L$ in this condition.

Assumption 2 consists of the following conditions on the summary functionals:

(a) $\lim_{\tau\to0^+}F(\tau,\tau)=0$, and for every $\tau>0$,

$$
\lim_{c\to+\infty}\left\{\frac{c^2}{2\tau}-F(c,\tau)\right\}=+\infty.
$$

(b) The source's conditions, with error-radius parameter $\alpha$, are

$$
\lim_{\tau\to0^+}L(\alpha,\tau)<+\infty,\qquad
\lim_{\tau\to0^+}L(0,\tau)=0,\qquad
-\infty<L_{2,+}(0,0):=\lim_{\tau\to0^+}L_{2,-}(0,\tau)\le0.
$$

(c) For a constant $L_0\in[0,+\infty]$,

$$
\frac{\mathcal L(z)}{m}\xrightarrow{\mathbb P}L_0,
$$

and, for every $c\in\mathbb R$ and $\tau'>0$,

$$
L_0=-\lim_{\tau\to+\infty}L(c,\tau)\ge-L(c,\tau').
$$

(d) If $L_0=+\infty$, then $\lim_{\tau\to+\infty}L(c,\tau)/\tau=0$ for every $c\in\mathbb R$.

## Depends on

- [Primary and auxiliary Gaussian bilinear min-max problems](gaussian-bilinear-primary-and-auxiliary-optimization.md): Gaussian comparison setting.

## Proof depends on

None; this page records defining conditions.

## Expansion

Retain the source's definitions of the subdifferential notation $\partial\mathcal L$ and the one-sided derivative notation $L_{2,+},L_{2,-}$, including the range of $\alpha$ in Assumption 2(b). Those definitions are required to complete these conditions. The Moreau-envelope minimum is the defining expression; no existence or uniqueness result is asserted here.

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Section 3, Master Theorem and Assumptions 1 and 2; Appendix A, Scalarization, vector Moreau-envelope definition. Numbering follows the arXiv copy 1601.06233, v1.
