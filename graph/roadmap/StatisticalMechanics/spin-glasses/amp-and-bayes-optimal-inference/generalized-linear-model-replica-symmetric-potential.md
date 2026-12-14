# Replica-symmetric potential of a high-dimensional generalized linear model

Let $n,m\ge 1$ with $m/n\to\alpha>0$. Let $P_0$ be a probability measure on $\mathbb R$ with finite second moment, let $X^*=(X_i^*)_{i=1}^n$ have i.i.d. law $P_0$, and write $\rho:=\mathbb E[(X_1^*)^2]<\infty$. Given a random design $\Phi\in\mathbb R^{m\times n}$ independent of $X^*$, observe conditionally independent outputs

$$
Y_\mu\sim P_{\mathrm{out}}\!\left(\,\cdot\,\middle|\frac{1}{\sqrt n}[\Phi X^*]_\mu\right),\qquad 1\le\mu\le m.
$$

The posterior of $x\in\mathbb R^n$ and its partition function are

$$
dP(x\mid Y,\Phi)=\frac{1}{Z(Y,\Phi)}\,dP_0^{\otimes n}(x)\prod_{\mu=1}^m P_{\mathrm{out}}\!\left(Y_\mu\middle|\frac{1}{\sqrt n}[\Phi x]_\mu\right),
\qquad
f_n:=\frac1n\,\mathbb E\log Z(Y,\Phi).
$$

For $r\ge0$, let $X_0\sim P_0$ and $Z_0\sim\mathcal N(0,1)$ be independent and define the scalar Gaussian-channel free entropy

$$
\psi_{P_0}(r):=\mathbb E\log\int
\exp\!\left(r xX_0+\sqrt r\,xZ_0-\frac r2x^2\right)dP_0(x).
$$

For $q\in[0,\rho]$, let $V,W^*\sim\mathcal N(0,1)$ be independent and let $\widetilde Y_0\sim P_{\mathrm{out}}(\,\cdot\mid\sqrt q\,V+\sqrt{\rho-q}\,W^*)$. With $Dw=(2\pi)^{-1/2}e^{-w^2/2}\,dw$, define

$$
\Psi_{P_{\mathrm{out}}}(q;\rho):=
\mathbb E\log\int P_{\mathrm{out}}\!\left(\widetilde Y_0\middle|\sqrt q\,V+\sqrt{\rho-q}\,w\right)Dw.
$$

The generalized-linear-model replica-symmetric potential is

$$
f_{\mathrm{RS}}(q,r;\rho):=\psi_{P_0}(r)+\alpha\Psi_{P_{\mathrm{out}}}(q;\rho)-\frac{rq}{2}.
$$

Its state-evolution fixed-point set is

$$
\Gamma:=\left\{(q,r)\in[0,\rho]\times(\mathbb R_{\ge0}\cup\{+\infty\}):
q=2\psi_{P_0}'(r),\quad r=2\alpha\,\partial_q\Psi_{P_{\mathrm{out}}}(q;\rho)\right\},
$$

with the endpoint derivatives interpreted by limits.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, equations (1) and (4)–(6) and Methods §4.1, [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
