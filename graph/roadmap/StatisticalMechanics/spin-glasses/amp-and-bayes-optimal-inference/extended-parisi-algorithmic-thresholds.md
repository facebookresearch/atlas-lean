# Extended Parisi algorithmic thresholds for mixed even p-spin models

For a mixed even model with mixture $\xi$ and external field $h\ge0$, let $\mathcal U$ be the nonnegative, right-continuous, nondecreasing functions $\zeta:[0,1)\to\mathbb R$ with $\int_0^1\zeta(t)\,dt<\infty$. Let $\Phi_\zeta$ solve

$$
\partial_t\Phi_\zeta
+\frac12\xi''(t)\left(
\partial_{xx}\Phi_\zeta+\zeta(t)(\partial_x\Phi_\zeta)^2
\right)=0,
\qquad
\Phi_\zeta(1,x)=|x|,
$$

and set

$$
\mathcal P^{\mathrm{Is}}(\zeta)
=\Phi_\zeta(0,h)-\frac12\int_0^1t\xi''(t)\zeta(t)\,dt.
$$

Let $\mathcal L\supseteq\mathcal U$ consist of the nonnegative right-continuous $\zeta$ such that $\xi''\zeta$ has finite total variation on every $[0,t]$ with $t<1$ and $\int_0^1\xi''(t)\zeta(t)\,dt<\infty$. For $\zeta\in\mathcal L$, $\Phi_\zeta$ is the limit of step-function solutions given by El Alaoui–Montanari–Sellke, as recalled in Huang–Sellke, Propositions 6.2–6.4, and $\mathcal P^{\mathrm{Is}}$ denotes the corresponding extension. Define the Ising variational values by

$$
\operatorname{OPT}^{\mathrm{Is}}
=\inf_{\zeta\in\mathcal U}\mathcal P^{\mathrm{Is}}(\zeta),
\qquad
\operatorname{ALG}^{\mathrm{Is}}
=\inf_{\zeta\in\mathcal L}\mathcal P^{\mathrm{Is}}(\zeta).
$$

For the spherical model, define

$$
B_\zeta(t)=B-
\int_t^1\xi''(q)\zeta(q)\,dq
$$

and

$$
\mathcal P^{\mathrm{Sp}}(B,\zeta)
=\frac12\left[
\frac{h^2}{B_\zeta(0)}
+\int_0^1\left(
\frac{\xi''(t)}{B_\zeta(t)}+B_\zeta(t)
\right)dt
\right].
$$

Let $\mathcal V(\xi)$ consist of $(B,\zeta)\in\mathbb R_+\times\mathcal U$ with $B>\int_0^1\xi''(t)\zeta(t)\,dt$, and let $\mathcal K(\xi)$ use $\mathcal L$ in place of $\mathcal U$. Define

$$
\operatorname{OPT}^{\mathrm{Sp}}
=\inf_{(B,\zeta)\in\mathcal V(\xi)}\mathcal P^{\mathrm{Sp}}(B,\zeta),
\qquad
\operatorname{ALG}^{\mathrm{Sp}}
=\inf_{(B,\zeta)\in\mathcal K(\xi)}\mathcal P^{\mathrm{Sp}}(B,\zeta).
$$

## Depends on

- [Mixed even p-spin Hamiltonians and correlated copies](mixed-even-p-spin-hamiltonians-and-correlated-copies.md): the mixture $\xi$ and external field $h$

## Proof depends on

None.

## Sources

- B. Huang and M. Sellke, "Tight Lipschitz hardness for optimizing mean field spin glasses", arXiv:2110.07847v2, Eqs. (1.3)–(1.9), (2.2)–(2.5), and §6.1, pp. 3–4, 11–12, and 43–46, [arXiv:2110.07847](https://arxiv.org/abs/2110.07847); published in *Communications on Pure and Applied Mathematics* 78 (2025), 60–119, [doi:10.1002/cpa.22222](https://doi.org/10.1002/cpa.22222).
- A. El Alaoui, A. Montanari, and M. Sellke, "Optimization of mean-field spin glasses", arXiv:2001.00904v1, Proposition 6.1(b),(c) and Lemma 6.4, [arXiv:2001.00904](https://arxiv.org/abs/2001.00904); published in *The Annals of Probability* 49 (2021), 2922–2960, [doi:10.1214/21-AOP1519](https://doi.org/10.1214/21-AOP1519).
