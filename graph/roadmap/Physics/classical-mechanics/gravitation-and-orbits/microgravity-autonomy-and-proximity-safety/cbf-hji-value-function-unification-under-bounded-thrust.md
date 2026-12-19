# Control barrier–value function unification of CBFs and HJI reachability under bounded thrust

The viscosity solution $B_\gamma(x, t)$ of the exponentially discounted Hamilton–Jacobi–Isaacs variational inequality with decay rate $\gamma \ge 0$ has, for every $\gamma \ge 0$, zero-superlevel set equal to the robust viability kernel.

Consider a bounded uniformly Lipschitz control- and disturbance-affine proximity-operations system $\dot x = f(x) + g(x) u + p(x) d$ with compact convex thruster set $\mathcal{U} \subset \mathbb{R}^m$, compact convex disturbance set $\mathcal{D} \subset \mathbb{R}^q$, and safe set $\mathcal{S} = \{x \in \mathbb{R}^n : h_s(x) \ge 0\}$ ($h_s$ bounded and Lipschitz). Fix a CBF decay rate $\gamma \ge 0$.

Define the **Control Barrier–Value Function (CBVF)** on $\mathbb{R}^n \times [-T, 0]$ ($T > 0$) by

$$
B_\gamma(x, t) = \inf_{\beta \in \mathcal{B}(t)} \sup_{u \in \mathfrak{U}(t)} \min_{s \in [t, 0]} e^{\gamma(s - t)}\,h_s\bigl(\xi_{x,t}^{u, \beta[u]}(s)\bigr).
$$

**Theorem (Choi–Lee–Sreenath–Tomlin–Herbert CBVF unification).**

1. **Discounted HJI variational inequality (Choi et al. 2021, Theorem 3).** $B_\gamma(x, t)$ is Lipschitz continuous and is the unique viscosity solution of the terminal-value discounted HJI-VI

    $$
    \min\!\Bigl\{h_s(x) - B_\gamma(x, t),\;\frac{\partial B_\gamma}{\partial t}(x, t) + \max_{u \in \mathcal{U}} \min_{d \in \mathcal{D}} \nabla_x B_\gamma(x, t)^\top \bigl(f(x) + g(x)u + p(x)d\bigr) + \gamma B_\gamma(x, t)\Bigr\} = 0,
    $$

    with terminal condition $B_\gamma(x, 0) = h_s(x)$.
2. **Viability kernel (Choi et al. 2021, Proposition 2).** For $\gamma = 0$, $B_0(x, t)$ reduces identically to the standard HJI reachability value function $V(x, t)$ with $\ell = h_s$. For every $\gamma \ge 0$ and $t \in [-T, 0]$, $\{x : B_\gamma(x, t) \ge 0\}$ equals the finite-horizon robust viability kernel of $\mathcal{S}$ over $[t, 0]$ (under non-anticipative disturbance strategies).

## Expansion

Breaking this unification theorem into ready pages requires:

1. **Discounted dynamic programming principle.** Prove the time-discounted DPP $B_\gamma(x, t) = \inf_\beta \sup_u \min\{\min_{s \in [t, t+\tau]} e^{\gamma(s-t)} h_s(\xi(s)),\; e^{\gamma\tau} B_\gamma(\xi(t+\tau), t+\tau)\}$ and verify that $B_\gamma$ is Lipschitz continuous and is the unique viscosity solution of the discounted HJI-VI with $B_\gamma(x, 0) = h_s(x)$ (Choi et al. 2021, Theorem 3).
2. **Sign invariance of exponential discounting.** Prove that because $e^{\gamma(s - t)} > 0$ for all $\gamma \ge 0$ and $s \in [t, 0]$, the nonnegativity condition $\min_{s \in [t, 0]} e^{\gamma(s - t)} h_s(\xi(s)) \ge 0$ coincides with $\min_{s \in [t, 0]} h_s(\xi(s)) \ge 0$, establishing $\{B_\gamma(\cdot, t) \ge 0\} = \mathcal{V}_{|t|}$ (Choi et al. 2021, Proposition 2).
3. **Control-barrier inequality at differentiable points.** Show that at differentiable points of $B_\gamma$, the discounted HJI-VI reduces to the robust control-barrier inequality $\partial_t B_\gamma + \max_{u \in \mathcal{U}} \min_{d \in \mathcal{D}} \nabla_x B_\gamma^\top (f + gu + pd) + \gamma B_\gamma \ge 0$.

## Depends on

- [Hamilton–Jacobi–Isaacs reachability value function and least-restrictive safety filter](../../../../ComputerScience/machine-learning/neural-network-control-systems/safe-models-and-runtime-assurance/hamilton-jacobi-reachability-safety-value-function.md)
- [Backward reachable tube and Hamilton–Jacobi–Isaacs variational inequality](backward-reachable-tube-and-hji-variational-inequality.md)
- [Control barrier functions under input saturation](control-barrier-functions-under-input-saturation.md)

## Proof depends on

- [Hamilton–Jacobi–Isaacs reachability value function and least-restrictive safety filter](../../../../ComputerScience/machine-learning/neural-network-control-systems/safe-models-and-runtime-assurance/hamilton-jacobi-reachability-safety-value-function.md)
- [Control barrier functions under input saturation](control-barrier-functions-under-input-saturation.md)

## Sources

- J. J. Choi, D. Lee, K. Sreenath, C. J. Tomlin, and S. L. Herbert, *Robust control barrier–value functions for safety-critical control*, Proceedings of the 60th IEEE Conference on Decision and Control (CDC), 2021, 6814–6821, [doi:10.1109/CDC45484.2021.9683085](https://doi.org/10.1109/CDC45484.2021.9683085), Section III, Theorem 3 and Proposition 2.
- S. Tonkens and S. Herbert, *Refining control barrier functions through Hamilton–Jacobi reachability*, Proceedings of the 2022 IEEE/RSJ International Conference on Intelligent Robots and Systems (IROS), 13355–13362, [doi:10.1109/IROS47612.2022.9981140](https://doi.org/10.1109/IROS47612.2022.9981140), Section III.
