# Single-letter mutual-information formula for high-dimensional generalized linear models

Under the hypotheses of the replica-symmetric free-entropy theorem, define

$$
i_{\mathrm{RS}}(q,r;\rho):=
\alpha\Psi_{P_{\mathrm{out}}}(\rho;\rho)-f_{\mathrm{RS}}(q,r;\rho).
$$

**Theorem (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, Corollary 1).** The mutual information between the planted signal and the observations, conditional on the design, satisfies

$$
\lim_{n\to\infty}\frac1n I(X^*;Y\mid\Phi)
=\inf_{q\in[0,\rho]}\sup_{r\ge0}i_{\mathrm{RS}}(q,r;\rho)
=\inf_{(q,r)\in\Gamma}i_{\mathrm{RS}}(q,r;\rho).
$$

Equivalently,

$$
\lim_{n\to\infty}\frac1n I(X^*;Y\mid\Phi)
=\alpha\Psi_{P_{\mathrm{out}}}(\rho;\rho)
-\sup_{q\in[0,\rho]}\inf_{r\ge0}f_{\mathrm{RS}}(q,r;\rho).
$$

## Depends on

- [Replica-symmetric potential of a high-dimensional generalized linear model](generalized-linear-model-replica-symmetric-potential.md)
- [Replica-symmetric free-entropy formula for high-dimensional generalized linear models](generalized-linear-model-replica-symmetric-free-entropy.md)

## Proof depends on

- [Replica-symmetric free-entropy formula for high-dimensional generalized linear models](generalized-linear-model-replica-symmetric-free-entropy.md): the identity $n^{-1}I(X^*;Y\mid\Phi)=-f_n+\alpha\Psi_{P_{\mathrm{out}}}(\rho;\rho)+o_n(1)$

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, Corollary 1, [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
