# Convergence of Hairer’s renormalized KPZ tree fields

Use [Hairer’s periodic Fourier cutoff](periodic-kpz-fourier-cutoff.md). Let $\mathcal T_2$ be the rooted ordered binary trees built from the trivial tree $b$ by joining two trees $\sigma,\rho$ under a new root, written $[\sigma,\rho]$. Write $V=[b,b]$, $U=[b,V]$, $P=[V,V]$, and $Q=[b,U]$. Let $X_\varepsilon^b$ be the stationary mean-zero additive heat solution driven by $\Pi_0^\perp\xi_\varepsilon$. For $\tau=[\sigma,\rho]$ let $X_\varepsilon^\tau$ be the stationary mean-zero solution of

$$
(\partial_t-\partial_x^2)X_\varepsilon^\tau
=\Pi_0^\perp\bigl(\partial_x X_\varepsilon^\sigma\,\partial_x X_\varepsilon^\rho\bigr).
$$

Set $Y_\varepsilon^b=X_\varepsilon^b+\sqrt2 B$, with $B(0)=0$ the standard two-sided Brownian motion from the zero Fourier mode of the same noise. Set $Y_\varepsilon^\tau(0)=X_\varepsilon^\tau(0)$ and

$$
(\partial_t-\partial_x^2)Y_\varepsilon^\tau
=\partial_xY_\varepsilon^\sigma\,\partial_xY_\varepsilon^\rho-C_\varepsilon^\tau
\quad(\tau=[\sigma,\rho]).
$$

The constants are zero except at $V$, $P$ and the four ordered representatives of $Q$ obtained by interchanging the children of its nonsymmetric vertices. They are the following in (18):

$$
\begin{aligned}
C_\varepsilon^V&=\varepsilon^{-1}\int_{\mathbb R}\varphi(x)^2\,dx,\\
C_\varepsilon^P&=\frac{4\pi}{\sqrt3}|\log\varepsilon|
-8\int_{y>0}\int_{x\in\mathbb R}
\frac{x\varphi'(y)\varphi(y)\varphi(y-x)^2\log y}{x^2-xy+y^2}\,dx\,dy,\\
C_\varepsilon^Q&=-\tfrac14 C_\varepsilon^P.
\end{aligned}
$$

Define $\alpha_b=1/2$, $\alpha_V=1$, and $\alpha_{[\sigma,\rho]}=1+\min(\alpha_\sigma,\alpha_\rho)$ for the other trees. The Hölder spaces below are the closures of smooth functions in the indicated Hölder norms. For $\tau\ne b$, let $\mathcal X_\tau$ be the closure of smooth paths for the seminorms

$$
\sup_{s,t\in[-T,T],\ s\ne t}\left(\|u(t)\|_{C^{\alpha_\tau-\delta}}+
\frac{\|u(t)-u(s)\|_\infty}{|t-s|^{1/2-\delta}}\right),
\qquad T\ge1,\quad 0<\delta<1/4.
$$

For $b$, use the closure for the seminorms

$$
\sup_{0<|t-s|\le1}\left(\frac{\|u(t)-u(s)\|_\infty}{|t-s|^{1/4-\delta}(1+|t|)}+
\frac{\|u(t)\|_{C^{1/2-\delta}}}{1+|t|}\right),\qquad 0<\delta<1/4.
$$

For every $\tau$ there exists $Y^\tau$ such that $Y_\varepsilon^\tau\to Y^\tau$ in probability in $\mathcal X_\tau$; the limit is independent of the choice of cutoff $\varphi$. Writing $|\tau|$ for the number of inner vertices, the constants also satisfy $\sum_\tau\lambda^{|\tau|}C_\varepsilon^\tau=\lambda C_\varepsilon^V$ (19).

## Depends on

- [Hairer’s periodic KPZ normalization and Fourier cutoff](periodic-kpz-fourier-cutoff.md)

## Proof depends on

- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](../../singular-spdes/mild-and-variational-spdes/wiener-chaos-and-wick-powers-of-gaussian-fields.md)
- [Convergence of the KPZ spatial rough components](kpz-spatial-rough-components.md) (the cross-area and controlled-remainder convergence for the exceptional low-order fields, not the all-tree convergence)

## Expansion

Separate the nonzero Fourier mode estimates in §5 from the constant-mode expectation and fluctuation estimates in §6, including Proposition 6.1 and the specific finite corrections in Lemmas 6.3–6.5. For the induction in §7, record both the ordinary Hölder product regime and the controlled integration regime when a root child is trivial, including Propositions A.8–A.9 (Appendix A.3, p. 659) and Proposition 4.1.

## Sources

- M. Hairer, *Solving the KPZ equation*, Ann. of Math. (2) 178 (2013), 559–664, [journal version](https://doi.org/10.4007/annals.2013.178.2.4), §2.1, (15)–(20) and Theorem 2.1, pp. 571–573; §§5–6 for the two sets of Fourier modes, and proof of Theorem 2.1, pp. 652–653.
