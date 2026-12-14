# Moreau summary assumptions for regularized M-estimation

Let $m,n$ be positive integers with $m/n\to\delta\in(0,\infty)$ as $n\to\infty$. Consider $y=Ax_0+z$, where $A\in\mathbb R^{m\times n}$ has i.i.d. $\mathcal N(0,1/n)$ entries, $x_0\in\mathbb R^n$, and $z\in\mathbb R^m$. Let $\mathcal L:\mathbb R^m\to\mathbb R$ and $f:\mathbb R^n\to\mathbb R$ be proper closed convex functions, and let $\lambda>0$.

For a function $\omega:\mathbb R^d\to\mathbb R$, a vector $v\in\mathbb R^d$, and $\tau>0$, define its vector Moreau envelope by

$$
e_\omega(v;\tau):=\min_{b\in\mathbb R^d}\left\{\frac{\|v-b\|_2^2}{2\tau}+\omega(b)\right\}.
$$

Here $d$ is the dimension of $v$. The summary-functional convergence condition requires continuous summary functionals $L,F:\mathbb R\times\mathbb R_{>0}\to\mathbb R$ satisfying, for every $c\in\mathbb R$ and $\tau>0$,

$$
\frac{e_{\mathcal L}(cg+z;\tau)-\mathcal L(z)}{m}\xrightarrow{\mathbb P}L(c,\tau),\qquad
\frac{e_f(ch+x_0;\tau)-f(x_0)}{n}\xrightarrow{\mathbb P}F(c,\tau),
$$

where $g\sim\mathcal N(0,I_m)$ and $h\sim\mathcal N(0,I_n)$, with $I_m,I_n$ the identity matrices. The convergence is in probability over $z\sim p_z$, $x_0\sim p_{x_0}$, $g$, and $h$, where $p_z,p_{x_0}$ are the noise and signal laws.

For $b\in\mathbb R^m$, define the [subdifferential of the convex function](../../../Analysis/convex-analysis-and-variations/subdifferential-calculus/convex-subdifferential.md) $\mathcal L$ at $b$ by

$$
\partial\mathcal L(b)
:=\{s\in\mathbb R^m:
\mathcal L(a)\ge\mathcal L(b)+s^T(a-b)
\text{ for every }a\in\mathbb R^m\}.
$$

The bounded-noise-or-bounded-subgradient condition requires at least one of the following: there is a constant $C>0$ for which $\|z\|_2/\sqrt m\le C$ with probability approaching one, or

$$
\sup_{b\in\mathbb R^m}\sup_{s\in\partial\mathcal L(b)}\|s\|_2<\infty\qquad\text{for every }m\in\mathbb N.
$$

The summary-functional regularity conditions are the following conditions on the summary functionals:

(a) $\lim_{\tau\to0^+}F(\tau,\tau)=0$, and for every $\tau>0$,

$$
\lim_{c\to+\infty}\left\{\frac{c^2}{2\tau}-F(c,\tau)\right\}=+\infty.
$$

(b) For $c\in\mathbb R$ and $\tau>0$, define the left and right partial derivatives of $L$ in its second argument by

$$
L_{2,-}(c,\tau)
:=\lim_{t\downarrow0}\frac{L(c,\tau)-L(c,\tau-t)}{t},
\qquad
L_{2,+}(c,\tau)
:=\lim_{t\downarrow0}\frac{L(c,\tau+t)-L(c,\tau)}{t}.
$$

With error-radius parameter $\alpha$, the conditions are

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

For a sequence of random variables $\{\mathcal X^{(n)}\}_{n\in\mathbb N}$, define $\mathcal X^{(n)}\xrightarrow{\mathbb P}+\infty$ to mean that $\lim_{n\to\infty}\mathbb P(\mathcal X^{(n)}>M)=1$ for every $M>0$.

## Depends on

- [Primary and auxiliary Gaussian bilinear min-max problems](gaussian-bilinear-primary-and-auxiliary-optimization.md): Gaussian comparison setting.
- [Subdifferential of a convex function](../../../Analysis/convex-analysis-and-variations/subdifferential-calculus/convex-subdifferential.md): $\partial\mathcal L$.

## Proof depends on

None; this page records defining conditions.

## Expansion

Supply the range of $\alpha$ in Assumption 2(b).

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Section 2.1, Notation; Section 3, Master Theorem and Assumptions 1 and 2; Appendix A, Scalarization, vector Moreau-envelope definition. Numbering follows the arXiv copy 1601.06233, v1.
