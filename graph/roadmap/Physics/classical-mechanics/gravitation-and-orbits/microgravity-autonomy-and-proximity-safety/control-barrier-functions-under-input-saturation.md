# Control barrier functions under input saturation

For a control-affine system $\dot x = f(x) + g(x) u$ on an open domain $D$ with compact convex actuator-saturation set $\mathcal{U} \subset \mathbb{R}^m$, a control barrier function $h$ for the safe set $\mathcal{C} = \{x \in D : h(x) \ge 0\}$ is defined by the support-function inequality $L_f h(x) + \sigma_{\mathcal{U}}(L_g h(x)^\top) \ge -\alpha(h(x))$ at every $x \in D$, not only on $\mathcal{C}$.

Consider a control-affine dynamical system on an open domain $D \subseteq \mathbb{R}^n$,

$$
\dot x = f(x) + g(x) u, \qquad u \in \mathcal{U} \subset \mathbb{R}^m,
$$

where $f : D \to \mathbb{R}^n$ and $g : D \to \mathbb{R}^{n \times m}$ are locally Lipschitz and the **actuator saturation set** $\mathcal{U} \subset \mathbb{R}^m$ is nonempty, compact, and convex. Let $h : D \to \mathbb{R}$ be continuously differentiable with closed safe superlevel set $\mathcal{C} = \{x \in D : h(x) \ge 0\} \subset D$ and regular boundary ($\nabla h(x) \neq 0$ for all $x \in \partial\mathcal{C}$), and denote the **support function** of $\mathcal{U}$ by $\sigma_{\mathcal{U}}(v) = \max_{u \in \mathcal{U}} v^\top u$ ($v \in \mathbb{R}^m$).

The function $h$ is a **control barrier function for $(\mathcal{C}, \mathcal{U})$** on $D$ if there exists an extended class-$\mathcal{K}$ function $\alpha : \mathbb{R} \to \mathbb{R}$ ($\alpha(0) = 0$, strictly increasing; Ames et al. 2019, Definition 2; Choi et al. 2021, Definition 1 restricts the inequality to $\mathcal{C}$) such that for all $x \in D$:

$$
\sup_{u \in \mathcal{U}} \bigl[L_f h(x) + L_g h(x)\,u\bigr] = L_f h(x) + \sigma_{\mathcal{U}}\bigl(L_g h(x)^\top\bigr) \ge -\alpha\bigl(h(x)\bigr),
$$

where $L_f h(x) = \nabla h(x)^\top f(x)$ and $L_g h(x) = \nabla h(x)^\top g(x) \in \mathbb{R}^{1 \times m}$.

## Depends on

- [Control barrier functions keep the safe set forward invariant](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)
- [Zeroing CBF robustness and input-to-state safety](../../robot-dynamics-and-control/zeroing-cbf-robustness-and-input-to-state-safety.md)

## Proof depends on

- [Control barrier functions keep the safe set forward invariant](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Sources

- A. D. Ames, S. Coogan, M. Egerstedt, G. Notomista, K. Sreenath, and P. Tabuada, *Control barrier functions: theory and applications*, Proceedings of the 18th European Control Conference (ECC), 2019, 3420–3431, [doi:10.23919/ECC.2019.8796030](https://doi.org/10.23919/ECC.2019.8796030), Section II (Control barrier functions with input bounds).
- J. J. Choi, D. Lee, K. Sreenath, C. J. Tomlin, and S. L. Herbert, *Robust control barrier–value functions for safety-critical control*, Proceedings of the 60th IEEE Conference on Decision and Control (CDC), 2021, 6814–6821, [doi:10.1109/CDC45484.2021.9683085](https://doi.org/10.1109/CDC45484.2021.9683085), Section II, Definition 1 (Control barrier function with compact input set).
- D. R. Agrawal and D. Panagou, *Safe control synthesis via input constrained control barrier functions*, Proceedings of the 60th IEEE Conference on Decision and Control (CDC), 2021, 6113–6118, [doi:10.1109/CDC45484.2021.9682940](https://doi.org/10.1109/CDC45484.2021.9682940), Section III-B (a related iterated construction).
