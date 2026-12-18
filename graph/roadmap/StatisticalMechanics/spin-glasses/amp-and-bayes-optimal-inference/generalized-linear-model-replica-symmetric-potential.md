# Replica-symmetric potential and state-evolution fixed points of a generalized linear model

Let $n\to\infty$ and let $m_n/n\to\alpha>0$. Let $P_0$ be a probability measure on $\mathbb R$ with finite second moment, let $X^*=(X_i^*)_{i=1}^n$ have i.i.d. law $P_0$, and write $\rho:=\mathbb E[(X_1^*)^2]<\infty$. Let $\Phi\in\mathbb R^{m_n\times n}$ be independent of $X^*$.

Fix a measure $\nu$ on the output space and a transition density $P_{\mathrm{out}}(y\mid z)$ with respect to $\nu$. Conditionally on $(X^*,\Phi)$, let the outputs be independent with

$$
Y_\mu\sim P_{\mathrm{out}}\!\left(\,\cdot\,\middle|\frac{1}{\sqrt n}[\Phi X^*]_\mu\right),\qquad 1\le\mu\le m_n.
$$

The posterior of $x\in\mathbb R^n$ and its partition function are

$$
dP(x\mid Y,\Phi)=\frac{1}{Z(Y,\Phi)}\,dP_0^{\otimes n}(x)
\prod_{\mu=1}^{m_n}P_{\mathrm{out}}\!\left(Y_\mu\middle|\frac{1}{\sqrt n}[\Phi x]_\mu\right),
\qquad
f_n:=\frac1n\,\mathbb E\log Z(Y,\Phi).
$$

For $r\ge0$, let $X_0\sim P_0$ and $Z_0\sim\mathcal N(0,1)$ be independent and define

$$
\psi_{P_0}(r):=\mathbb E\log\int
\exp\!\left(r xX_0+\sqrt r\,xZ_0-\frac r2x^2\right)dP_0(x).
$$

For $q\in[0,\rho]$, let $V,W^*\sim\mathcal N(0,1)$ be independent and let $\widetilde Y_0\sim P_{\mathrm{out}}(\,\cdot\mid\sqrt q\,V+\sqrt{\rho-q}\,W^*)$. With $Dw=(2\pi)^{-1/2}e^{-w^2/2}\,dw$, define

$$
\Psi_{P_{\mathrm{out}}}(q;\rho):=
\mathbb E\log\int P_{\mathrm{out}}\!\left(\widetilde Y_0\middle|\sqrt q\,V+\sqrt{\rho-q}\,w\right)Dw.
$$

Assume these scalar free entropies are finite and convex, right-differentiable at $0$, and differentiable on $(0,\infty)$ for $\psi_{P_0}$ and on $(0,\rho)$ for $\Psi_{P_{\mathrm{out}}}(\,\cdot\,;\rho)$, with the one-sided endpoint limits below. Define

$$
f_{\mathrm{RS}}(q,r;\rho):=\psi_{P_0}(r)+\alpha\Psi_{P_{\mathrm{out}}}(q;\rho)-\frac{rq}{2},
\qquad
f_{\mathrm{RS}}(\rho,+\infty;\rho):=\lim_{r\to\infty}f_{\mathrm{RS}}(\rho,r;\rho).
$$

With $\psi_{P_0}'(+\infty):=\lim_{r\to\infty}\psi_{P_0}'(r)$ and $\partial_q\Psi_{P_{\mathrm{out}}}(\rho;\rho):=\lim_{q\uparrow\rho}\partial_q\Psi_{P_{\mathrm{out}}}(q;\rho)$, the state-evolution fixed-point set is

$$
\Gamma:=\left\{(q,r)\in[0,\rho]\times(\mathbb R_{\ge0}\cup\{+\infty\}):
q=2\psi_{P_0}'(r),\quad r=2\alpha\,\partial_q\Psi_{P_{\mathrm{out}}}(q;\rho)\right\}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, equations (1) and (4)–(6) and Methods and Proofs, “Main Theorems”; SI Appendix §1.3, equations (19) and (21), and §2.1, equations (22)–(23), [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
