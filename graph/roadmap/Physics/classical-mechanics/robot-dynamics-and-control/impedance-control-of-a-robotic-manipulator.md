# Impedance control of a robotic manipulator

Away from kinematic singularities, operational-space impedance control transforms a torque-controlled manipulator interacting with an environment force $F_{\mathrm{ext}}$ into a prescribed linear mass–spring–damper target impedance $M_d \ddot e_x + B_d \dot e_x + K_d e_x = F_{\mathrm{ext}}$ that is passive at its interaction port.

Consider a non-singular $n$-DOF manipulator ($M(q) \succ 0$, full-row-rank task Jacobian $J(q) \in \mathbb{R}^{m \times n}$) interacting with an environment that applies an external task-space force $F_{\mathrm{ext}} \in \mathbb{R}^m$ to the end-effector, so $M(q)\ddot q + h(q, \dot q) = \tau + J(q)^\top F_{\mathrm{ext}}$. Given a $C^2$ desired virtual trajectory $x_d(t) \in \mathbb{R}^m$, error $e_x = x - x_d$, and symmetric positive-definite desired inertia, damping, and stiffness matrices $M_d, B_d, K_d \in \mathbb{R}^{m \times m}$, apply the **impedance control law**

$$
\tau = J(q)^\top \Big(\Lambda(q)\big(\ddot x_d - M_d^{-1}(B_d \dot e_x + K_d e_x)\big) + \bar J(q)^\top h(q, \dot q) - \Lambda(q)\dot J(q)\dot q + \big(\Lambda(q) M_d^{-1} - I_m\big) F_{\mathrm{ext}}\Big) + N(q)^\top \tau_0.
$$

Then:

1. **Exact target impedance.** Every closed-loop trajectory away from singularities obeys the linear second-order impedance law

    $$
    M_d \ddot e_x + B_d \dot e_x + K_d e_x = F_{\mathrm{ext}}.
    $$

    In particular, if the desired inertia is chosen equal to the natural operational-space inertia $\Lambda(q)$ (when $\Lambda$ is constant, or replacing $M_d$ by $\Lambda(q)$ in the control law), the force-feedback coefficient $\Lambda(q) M_d^{-1} - I_m$ vanishes identically, so no external force sensor is required to realize desired stiffness and damping.

2. **Interaction-port passivity.** With quadratic storage energy

    $$
    H_d(e_x, \dot e_x) = \frac{1}{2}\dot e_x^\top M_d \dot e_x + \frac{1}{2} e_x^\top K_d e_x \ge 0,
    $$

    every closed-loop trajectory satisfies

    $$
    \frac{d}{dt} H_d(e_x, \dot e_x) = -\dot e_x^\top B_d \dot e_x + \dot e_x^\top F_{\mathrm{ext}} \le \dot e_x^\top F_{\mathrm{ext}},
    $$

    so the manipulator presents an output-strictly passive mechanical impedance at the interaction port $(F_{\mathrm{ext}}, \dot e_x)$.

**Proof.** Writing $\tau = J(q)^\top F_{\mathrm{cmd}} + N(q)^\top \tau_0$, the total task-space force applied to the operational-space dynamics is $F_{\mathrm{tot}} = F_{\mathrm{cmd}} + F_{\mathrm{ext}}$, where the $-F_{\mathrm{ext}}$ inside $(\Lambda M_d^{-1} - I_m) F_{\mathrm{ext}}$ cancels $+F_{\mathrm{ext}}$, leaving

$$
\Lambda \ddot x = \Lambda\big(\ddot x_d - M_d^{-1}(B_d \dot e_x + K_d e_x - F_{\mathrm{ext}})\big).
$$

Left-multiplying by $M_d \Lambda^{-1}$ (valid since $\Lambda \succ 0$) gives $M_d \ddot e_x + B_d \dot e_x + K_d e_x = F_{\mathrm{ext}}$, proving part 1. Differentiating $H_d$ yields

$$
\dot H_d = \dot e_x^\top (M_d \ddot e_x + K_d e_x) = -\dot e_x^\top B_d \dot e_x + \dot e_x^\top F_{\mathrm{ext}} \le \dot e_x^\top F_{\mathrm{ext}}
$$

because $B_d \succ 0$, proving part 2.

## Depends on

- [Operational-space dynamics and dynamically consistent null-space projection](operational-space-dynamics-and-dynamically-consistent-null-space.md)

## Proof depends on

- [Operational-space dynamics and dynamically consistent null-space projection](operational-space-dynamics-and-dynamically-consistent-null-space.md)

## Sources

- N. Hogan, *Impedance Control: An Approach to Manipulation: Part I — Theory*, Journal of Dynamic Systems, Measurement, and Control 107(1) (1985), 1–7, [doi:10.1115/1.3140702](https://doi.org/10.1115/1.3140702), impedance control theory and interaction passivity.
- B. Siciliano, L. Sciavicco, L. Villani, and G. Oriolo, *Robotics: Modelling, Planning and Control*, Springer, 2009, [doi:10.1007/978-1-84628-642-1](https://doi.org/10.1007/978-1-84628-642-1), Chapter 9 (Interaction Control), Impedance control.
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 11.7 (impedance control).
