# Regular coupled adaptive interpolation for generalized linear models

Assume that $P_0$ is supported on $[-S,S]$, that the design entries are i.i.d. $\mathcal N(0,1)$, and—after rescaling a positive Gaussian-noise variance to $1$—that

$$
Y_\mu=\varphi\!\left(\frac1{\sqrt n}[\Phi X^*]_\mu,A_\mu\right)+Z_\mu,
$$

where $(A_\mu)$ and $(Z_\mu)$ are i.i.d. and independent of $(X^*,\Phi)$, $Z_\mu\sim\mathcal N(0,1)$, and $\varphi$ is bounded and twice continuously differentiable in its first argument with bounded first two derivatives. Let $P_{\mathrm{out}}(y\mid z)$ be the resulting density with respect to Lebesgue measure.

Let $s_n\in(0,1/2]$, $B_n=[s_n,2s_n]^2$, and $r_{\max}:=2\alpha\,\partial_q\Psi_{P_{\mathrm{out}}}(\rho;\rho)$, with the endpoint derivative interpreted by its limit. For $\varepsilon=(\varepsilon_1,\varepsilon_2)\in B_n$, choose continuous paths

$$
q_\varepsilon:[0,1]\to[0,\rho],\qquad
r_\varepsilon:[0,1]\to[0,r_{\max}],
$$

and set

$$
R_1(t,\varepsilon):=\varepsilon_1+\int_0^t r_\varepsilon(v)\,dv,
\qquad
R_2(t,\varepsilon):=\varepsilon_2+\int_0^t q_\varepsilon(v)\,dv.
$$

The families $(q_\varepsilon)$ and $(r_\varepsilon)$ are *regular* when, for every $t\in[0,1]$, the map

$$
R^t:(s_n,2s_n)^2\longrightarrow R^t((s_n,2s_n)^2),
\qquad
\varepsilon\longmapsto(R_1(t,\varepsilon),R_2(t,\varepsilon)),
$$

is a $C^1$ diffeomorphism whose Jacobian determinant is at least $1$.

For independent standard Gaussians $V_\mu,W_\mu^*,Z_i'$, define

$$
S_{t,\mu}:=\sqrt{\frac{1-t}{n}}[\Phi X^*]_\mu
+\sqrt{R_2(t,\varepsilon)}\,V_\mu
+\sqrt{\rho t-R_2(t,\varepsilon)+2s_n}\,W_\mu^*,
$$

$$
Y_{t,\mu}\sim P_{\mathrm{out}}(\,\cdot\mid S_{t,\mu}),
\qquad
Y'_{t,i}:=\sqrt{R_1(t,\varepsilon)}\,X_i^*+Z_i'.
$$

Let $\langle\cdot\rangle_{n,t,\varepsilon}$ be expectation under the posterior of $(x,w)$ given these two channels and $(\Phi,V)$, let $Z_{t,\varepsilon}$ be its partition function, and set

$$
f_{n,\varepsilon}(t):=\frac1n\mathbb E\log Z_{t,\varepsilon},
\qquad
Q_n:=\frac1n\sum_{i=1}^nX_i^*x_i.
$$

## Depends on

- [Replica-symmetric potential and state-evolution fixed points of a generalized linear model](generalized-linear-model-replica-symmetric-potential.md)
- [Barbier–Macris adaptive interpolation scheme](barbier-macris-adaptive-interpolation-scheme.md)

## Proof depends on

None.

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, SI Appendix §4.1, Definition 1 and equations (88)–(98), [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
