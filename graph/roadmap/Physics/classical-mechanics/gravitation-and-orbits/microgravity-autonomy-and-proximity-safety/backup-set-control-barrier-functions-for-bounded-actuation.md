# Implicit backup-set control barrier functions for bounded-actuation safety

Given a bounded backup policy $u_b : \mathbb{R}^n \to \mathcal{U}$ rendering a small backup set $\mathcal{C}_b \subseteq \mathcal{S}$ forward invariant, the implicit safe set $\mathcal{C}_I$ of states whose backup flow stays in $\mathcal{S}$ over $[0, T]$ and reaches $\mathcal{C}_b$ at $T$ is controlled forward invariant under $u \in \mathcal{U}$.

Consider a $C^1$ control-affine system $\dot x = f(x) + g(x) u$ with compact convex input constraint set $\mathcal{U} \subset \mathbb{R}^m$ and closed safe constraint set $\mathcal{S} = \{x \in \mathbb{R}^n : h_s(x) \ge 0\}$ ($h_s \in C^1$). Suppose a known $C^1$ **backup control law** $u_b : \mathbb{R}^n \to \mathcal{U}$ generates a unique forward-complete closed-loop flow $\phi_b(\tau; x)$ ($\tau \ge 0$) under $\dot\xi = f_{\mathrm{cl}}(\xi) = f(\xi) + g(\xi) u_b(\xi)$, and suppose $\mathcal{C}_b = \{x \in \mathbb{R}^n : h_b(x) \ge 0\} \subseteq \mathcal{S}$ ($h_b \in C^1$) is a **backup invariant set** under $u_b$: $\phi_b(\tau; x) \in \mathcal{C}_b$ for all $x \in \mathcal{C}_b$ and all $\tau \ge 0$.

Fix a backup horizon $T > 0$ and define the **implicit safe set**

$$
\mathcal{C}_I = \bigl\{x \in \mathbb{R}^n : h_s(\phi_b(\tau; x)) \ge 0\ \forall \tau \in [0, T] \text{ and } h_b(\phi_b(T; x)) \ge 0\bigr\}.
$$

Let $\Phi_b(\tau; x) = \frac{\partial \phi_b(\tau; x)}{\partial x} \in \mathbb{R}^{n \times n}$ denote the **sensitivity matrix** solving the variational ODE $\frac{d}{d\tau}\Phi_b(\tau; x) = D f_{\mathrm{cl}}(\phi_b(\tau; x))\,\Phi_b(\tau; x)$ with $\Phi_b(0; x) = I_n$.

**Theorem (Gurriet–Singletary–Ames implicit backup-set CBF, Theorem 1).**

1. **Controlled forward invariance of $\mathcal{C}_I$.** The implicit set $\mathcal{C}_I$ satisfies $\mathcal{C}_b \subseteq \mathcal{C}_I \subseteq \mathcal{S}$ and is forward invariant under the backup law $u = u_b(x) \in \mathcal{U}$ (hence controlled forward invariant under $\mathcal{U}$).
2. **Sensitivity-based barrier constraints.** For a locally Lipschitz extended class-$\mathcal{K}_\infty$ function $\alpha$, consider at each $x \in \mathcal{C}_I$ the linear-in-$u$ constraints

    $$
    \nabla h_s\bigl(\phi_b(\tau; x)\bigr)^\top \Phi_b(\tau; x)\bigl(f(x) + g(x) u\bigr) \ge -\alpha\bigl(h_s(\phi_b(\tau; x))\bigr) \quad (\tau \in [0, T]),
    $$

    $$
    \nabla h_b\bigl(\phi_b(T; x)\bigr)^\top \Phi_b(T; x)\bigl(f(x) + g(x) u\bigr) \ge -\alpha\bigl(h_b(\phi_b(T; x))\bigr).
    $$

    If $\alpha$ satisfies both $\nabla h_s(\phi_b(\tau; x))^\top f_{\mathrm{cl}}(\phi_b(\tau; x)) \ge -\alpha\bigl(h_s(\phi_b(\tau; x))\bigr)$ for all $x \in \mathcal{C}_I$, $\tau \in [0, T]$ and $\nabla h_b(\phi_b(T; x))^\top f_{\mathrm{cl}}(\phi_b(T; x)) \ge -\alpha\bigl(h_b(\phi_b(T; x))\bigr)$ for all $x \in \mathcal{C}_I$, then $u = u_b(x) \in \mathcal{U}$ is feasible for the entire family on $\mathcal{C}_I$, and any forward-complete locally Lipschitz feedback $u(x) \in \mathcal{U}$ satisfying these constraints on a neighborhood of $\mathcal{C}_I$ renders $\mathcal{C}_I \subseteq \mathcal{S}$ forward invariant.

## Depends on

- [Control barrier functions keep the safe set forward invariant](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)
- [Passive safety and abort-invariant relative orbit sets for microgravity proximity operations](passive-safety-and-abort-invariant-relative-orbit-sets.md)
- [Control barrier functions under input saturation](control-barrier-functions-under-input-saturation.md)

## Proof depends on

- [Control barrier functions keep the safe set forward invariant](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)
- [Control barrier functions under input saturation](control-barrier-functions-under-input-saturation.md)

## Background

- [The safe backward image of a backup-invariant set is invariant under the backup law](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/runtime-assurance/the-safe-backward-image-of-a-backup-invariant-set-is-invariant-under-the-backup-law.md): discrete-time counterpart for backup-set invariance

## Sources

- T. Gurriet, M. Mote, A. Singletary, P. Nilsson, E. Feron, and A. D. Ames, *A scalable safety critical control framework for nonlinear systems*, IEEE Access 8 (2020), 187249–187275, [doi:10.1109/ACCESS.2020.3025248](https://doi.org/10.1109/ACCESS.2020.3025248), Section III, Theorem 1 (Implicit backup-set CBF).
- Y. Chen, A. Singletary, and A. D. Ames, *Guaranteed obstacle avoidance for multi-robot operations with limited actuation: a control barrier function approach*, IEEE Control Systems Letters 5(1) (2021), 127–132, [doi:10.1109/LCSYS.2020.3000748](https://doi.org/10.1109/LCSYS.2020.3000748), Section II.
- J. Breeden and D. Panagou, *Robust control barrier functions under high relative degree and input constraints for satellite trajectories*, Automatica 155 (2023), 111109, [doi:10.1016/j.automatica.2023.111109](https://doi.org/10.1016/j.automatica.2023.111109), Section 3.3 (Trajectory-forecast robust CBF construction under input constraints).
