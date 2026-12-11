# Nonlinear Lyapunov stability of major- and minor-axis torque-free rotations

For a torque-free asymmetric rigid body with distinct principal moments $0 < I_1 < I_2 < I_3$, steady spin about either the minor axis ($I_1$) or the major axis ($I_3$) is nonlinearly Lyapunov stable in angular velocity space.

Let $I = \operatorname{diag}(I_1, I_2, I_3)$ with strictly ordered principal moments $0 < I_1 < I_2 < I_3$, and fix any nonzero spin rate $\Omega_0 \in \mathbb{R} \setminus \{0\}$. Consider the torque-free Euler equations $I\dot\omega + \omega \times (I\omega) = 0$ on $\mathbb{R}^3$.

**Theorem.** Both steady-spin equilibria $\omega_{\min}^\star = (\Omega_0, 0, 0)^\top$ (minor-axis spin) and $\omega_{\max}^\star = (0, 0, \Omega_0)^\top$ (major-axis spin) are Lyapunov stable in $\mathbb{R}^3$: for every $\varepsilon > 0$ there exists $\delta > 0$ such that $\|\omega(0) - \omega^\star\| < \delta$ implies $\|\omega(t) - \omega^\star\| < \varepsilon$ for all $t \in \mathbb{R}$.

**Proof.** By conservation of $2T(\omega) = I_1\omega_1^2 + I_2\omega_2^2 + I_3\omega_3^2$ and $L^2(\omega) = I_1^2\omega_1^2 + I_2^2\omega_2^2 + I_3^2\omega_3^2$, the energy–Casimir functional around the major-axis equilibrium $\omega_{\max}^\star = (0, 0, \Omega_0)^\top$ defined by

$$
V_{\max}(\omega) = \bigl(2 I_3 T(\omega) - L^2(\omega)\bigr) + \bigl(L^2(\omega) - I_3^2 \Omega_0^2\bigr)^2
$$

is invariant along every torque-free solution ($\dot V_{\max} \equiv 0$). Expanding the first term gives

$$
2 I_3 T(\omega) - L^2(\omega) = I_1(I_3 - I_1)\omega_1^2 + I_2(I_3 - I_2)\omega_2^2 \ge 0,
$$

which is strictly positive whenever $(\omega_1, \omega_2) \neq (0, 0)$ because $I_3 > I_2 > I_1 > 0$. On the open half-space $\{\omega \in \mathbb{R}^3 : \operatorname{sgn}(\Omega_0)\omega_3 > 0\}$, $V_{\max}(\omega) = 0$ if and only if $\omega_1 = \omega_2 = 0$ and $I_3^2\omega_3^2 = I_3^2\Omega_0^2$, i.e., $\omega = \omega_{\max}^\star$. Hence $V_{\max}$ is a smooth, locally positive-definite invariant Lyapunov function around $\omega_{\max}^\star$, establishing Lyapunov stability for all $t \in \mathbb{R}$.

For the minor-axis equilibrium $\omega_{\min}^\star = (\Omega_0, 0, 0)^\top$, the dual invariant functional

$$
V_{\min}(\omega) = \bigl(L^2(\omega) - 2 I_1 T(\omega)\bigr) + \bigl(L^2(\omega) - I_1^2 \Omega_0^2\bigr)^2
$$

has $L^2(\omega) - 2 I_1 T(\omega) = I_2(I_2 - I_1)\omega_2^2 + I_3(I_3 - I_1)\omega_3^2 \ge 0$, which is strictly positive whenever $(\omega_2, \omega_3) \neq (0, 0)$, and vanishes on $\{\omega : \operatorname{sgn}(\Omega_0)\omega_1 > 0\}$ solely at $\omega_{\min}^\star$, establishing Lyapunov stability of minor-axis spin.

## Depends on

- [The angular momentum balance law is equivalent to Euler's equations](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)
- [Torque-free motion conserves rotational energy and ‖L‖²](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/torque-free-conserved.md)
- [Poinsot polhode and energy–momentum ellipsoids of a torque-free rigid body](poinsot-polhode-and-energy-momentum-ellipsoids.md)

## Proof depends on

- [Torque-free motion conserves rotational energy and ‖L‖²](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/torque-free-conserved.md)
- [Poinsot polhode and energy–momentum ellipsoids of a torque-free rigid body](poinsot-polhode-and-energy-momentum-ellipsoids.md)

## Sources

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer, 1989, [doi:10.1007/978-1-4757-2063-1](https://doi.org/10.1007/978-1-4757-2063-1), Chapter 6, Section 29, Corollary (stability of stationary rotations about longest and shortest axes).
- D. D. Holm, J. E. Marsden, T. Ratiu, and A. Weinstein, *Nonlinear stability of fluid and plasma equilibria*, Physics Reports 123(1–2) (1985), 1–116, [doi:10.1016/0370-1573(85)90028-6](https://doi.org/10.1016/0370-1573(85)90028-6), Section 2 (Energy–Casimir stability of the free rigid body).
- H. Schaub and J. L. Junkins, *Analytical Mechanics of Space Systems*, 4th edition, AIAA, 2018, [doi:10.2514/4.105210](https://doi.org/10.2514/4.105210), Section 4.2.3 (Stability of torque-free principal-axis rotations).
