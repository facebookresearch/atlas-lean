# Coupled adaptive-interpolation endpoints for generalized linear models

Assume that the prior $P_0$ is supported on $[-S,S]$, the output function $\varphi$ is bounded and twice continuously differentiable in its first argument with bounded first two derivatives, and the design entries are i.i.d. $\mathcal N(0,1)$. Let $s_n\downarrow0$, $B_n=[s_n,2s_n]^2$, and for $\varepsilon=(\varepsilon_1,\varepsilon_2)\in B_n$ choose continuous paths

$$
q_\varepsilon:[0,1]\to[0,\rho],\qquad
r_\varepsilon:[0,1]\to[0,r_{\max}].
$$

Set

$$
r_{\max}:=2\alpha\,\partial_q\Psi_{P_{\mathrm{out}}}(\rho;\rho),
$$

where the endpoint derivative is interpreted by its limit, and set

$$
R_1(t,\varepsilon):=\varepsilon_1+\int_0^t r_\varepsilon(v)\,dv,
\qquad
R_2(t,\varepsilon):=\varepsilon_2+\int_0^t q_\varepsilon(v)\,dv.
$$

The paths are *regular* when, for every $t$, the map $\varepsilon\mapsto(R_1(t,\varepsilon),R_2(t,\varepsilon))$ is a $C^1$ diffeomorphism whose Jacobian determinant is at least $1$.

For independent standard Gaussians $V_\mu,W_\mu^*,Z_i'$, define the interpolating channels by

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

Let $f_{n,\varepsilon}(t)$ be the normalized expected log-partition function of the posterior for $(X^*,W^*)$ given these two channels and $(\Phi,V)$. Then, uniformly over $\varepsilon\in B_n$ and over the interpolation paths,

$$
f_{n,\varepsilon}(0)=f_n-\frac12+O(s_n),
$$

and

$$
f_{n,\varepsilon}(1)=
\psi_{P_0}\!\left(\int_0^1r_\varepsilon(t)\,dt\right)
-\frac12\left(1+\rho\int_0^1r_\varepsilon(t)\,dt\right)
+\frac mn\Psi_{P_{\mathrm{out}}}\!\left(\int_0^1q_\varepsilon(t)\,dt;\rho\right)
+O(s_n).
$$

Thus the interpolation joins the original generalized linear model to the two scalar channels in the replica-symmetric potential.

## Depends on

- [Replica-symmetric potential of a high-dimensional generalized linear model](generalized-linear-model-replica-symmetric-potential.md)
- [Barbier–Macris adaptive interpolation scheme](barbier-macris-adaptive-interpolation-scheme.md)

## Proof depends on

- [Replica-symmetric potential of a high-dimensional generalized linear model](generalized-linear-model-replica-symmetric-potential.md): factorization of the endpoint partition functions into the two scalar channels

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, SI Appendix §4.1, Definition 1, Lemma 1 and equation (102), [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
