# Newton–Raphson iterative inverse kinematics on SE(3)

Given an open-chain forward kinematics map $T : \mathbb{R}^n \to \mathrm{SE}(3)$ and a target pose $T_d \in \mathrm{SE}(3)$, the body-frame Newton–Raphson inverse kinematics iteration updates joint angles along the Moore–Penrose pseudoinverse of the body Jacobian applied to the Lie-algebra pose error $\log(T(\theta)^{-1} T_d)^\vee$.

Let $T(\theta) \in \mathrm{SE}(3)$ be the forward kinematics of an $n$-joint open chain with body Jacobian $J_b(\theta) \in \mathbb{R}^{6 \times n}$, and fix a target pose $T_d \in \mathrm{SE}(3)$ and tolerances $\varepsilon_\omega > 0$, $\varepsilon_v > 0$. Starting from an initial guess $\theta^{(0)} \in \mathbb{R}^n$, at each step $k \ge 0$:

1. **Body-frame pose error twist.** Compute the relative pose $E_k = T(\theta^{(k)})^{-1} T_d \in \mathrm{SE}(3)$ and a matrix logarithm $[\mathcal{V}_b^{(k)}] = \log(E_k) \in \mathfrak{se}(3)$ with rotation angle $\theta_E \in [0, \pi]$, extracting $\mathcal{V}_b^{(k)} = (\omega_b^{(k)}, v_b^{(k)}) \in \mathbb{R}^6$ (unique whenever $\operatorname{tr} R_{E_k} \ne -1$ and $\theta_E \in (0, \pi)$).
2. **Stopping criterion.** Terminate if $\|\omega_b^{(k)}\|_2 \le \varepsilon_\omega$ and $\|v_b^{(k)}\|_2 \le \varepsilon_v$.
3. **Pseudoinverse update.** Otherwise update

    $$
    \theta^{(k+1)} = \theta^{(k)} + J_b(\theta^{(k)})^\dagger \mathcal{V}_b^{(k)},
    $$

    where $J_b(\theta^{(k)})^\dagger$ denotes the Moore–Penrose pseudoinverse of $J_b(\theta^{(k)})$. Equivalently, in space coordinates with $\mathcal{V}_s^{(k)} = \mathrm{Ad}_{T_k} \mathcal{V}_b^{(k)}$ (where $T_k = T(\theta^{(k)})$), when $J_b(\theta^{(k)})$ is square ($n = 6$) and invertible the step coincides with

    $$
    \theta^{(k+1)} = \theta^{(k)} + J_s(\theta^{(k)})^{-1} \mathcal{V}_s^{(k)}.
    $$

Near a regular root $\theta^\star$ where $\mathcal{V}_b = 0$, the first-order relation $\mathcal{V}_b(\theta) \approx J_b(\theta)(\theta^\star - \theta)$ matches the Jacobian of $\theta \mapsto \log(T(\theta)^{-1}T_d)^\vee$ at $\theta^\star$ (away from $\mathcal{V}_b = 0$ the exact differential of $\log$ introduces a correction factor from the differential of $\log$ on $\mathrm{SE}(3)$, so the step is a Newton-like Lie-group update).

## Depends on

- [Matrix logarithm on the special Euclidean group SE(3)](matrix-logarithm-on-se3.md)
- [Adjoint representation of SE(3) and wrench transformation](adjoint-representation-and-wrench-transformation.md)
- [The space Jacobian of the product-of-exponentials formula](the-space-jacobian-of-the-product-of-exponentials-formula.md)
- [Body Jacobian and the space-body Jacobian relation](body-jacobian-and-space-body-relation.md)
- [Pseudoinverse of a linear map](../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/pseudoinverse/moore-penrose-pseudoinverse.md)

## Proof depends on

- [Matrix logarithm on the special Euclidean group SE(3)](matrix-logarithm-on-se3.md)
- [Adjoint representation of SE(3) and wrench transformation](adjoint-representation-and-wrench-transformation.md)
- [Body Jacobian and the space-body Jacobian relation](body-jacobian-and-space-body-relation.md)
- [Pseudoinverse of a linear map](../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/pseudoinverse/moore-penrose-pseudoinverse.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Sections 6.2.1–6.2.2, Numerical inverse kinematics algorithm in body and space frames, pp. 226–231.
