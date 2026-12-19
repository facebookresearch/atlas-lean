# Coupled adaptive-interpolation endpoints for generalized linear models

Use the regular coupled generalized-linear-model interpolation. Its normalized expected log-partition function joins the original high-dimensional model to the two scalar channels in the replica-symmetric potential.

**Lemma (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, SI Lemma 1 and equation (83)).** Uniformly over $\varepsilon\in B_n$ and the regular interpolation paths,

$$
f_{n,\varepsilon}(0)=f_n-\frac12+O(s_n),
$$

and

$$
f_{n,\varepsilon}(1)=
\psi_{P_0}\!\left(\int_0^1r_\varepsilon(t)\,dt\right)
-\frac12\left(1+\rho\int_0^1r_\varepsilon(t)\,dt\right)
+\frac {m_n}n\Psi_{P_{\mathrm{out}}}\!\left(\int_0^1q_\varepsilon(t)\,dt;\rho\right)
+O(s_n),
$$

where both error terms are bounded in absolute value by a constant depending only on $S$, $\varphi$ and $\alpha$, times $s_n$.

## Depends on

- [Regular coupled adaptive interpolation for generalized linear models](generalized-linear-model-regular-adaptive-interpolation.md)
- [Replica-symmetric potential and state-evolution fixed points of a generalized linear model](generalized-linear-model-replica-symmetric-potential.md)

## Proof depends on

- [Guo–Shamai–Verdú I-MMSE identity for Gaussian channels](i-mmse-relation-for-gaussian-channels.md): bounds the $\varepsilon_1$ derivative at the original endpoint

## Expansion

- Prove that $\psi_{P_0}$ is convex, nondecreasing and $\frac12\mathbb E[X_0^2]$-Lipschitz on $\mathbb R_+$ (used without proof in Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Appendix B.1, Proposition 17, citing Guo, Shamai and Verdú, 2005, *Mutual information and minimum mean-square error in Gaussian channels*, and Miolane, 2018, *Phase transitions in spiked matrix estimation: information-theoretic analysis*).
- Prove that $(q_1,q_2)\mapsto\Psi_{P_{\mathrm{out}}}(q_1;q_2)$ is $C^1$ on $\{0\le q_1\le q_2\le\rho+1\}$ when $\varphi$ is bounded and $C^2$ in its first argument with bounded first and second derivatives (stated without proof in Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI §4.1, after Lemma 1).

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, SI Appendix §4.1, Lemma 1 and equations (80)–(83), [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
