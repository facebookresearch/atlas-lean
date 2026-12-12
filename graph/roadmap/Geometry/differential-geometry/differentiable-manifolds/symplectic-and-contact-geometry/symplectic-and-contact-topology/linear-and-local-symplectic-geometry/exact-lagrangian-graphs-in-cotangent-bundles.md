# Lagrangian and exact Lagrangian graphs of one-forms

The tautological one-form on a cotangent bundle pulls back along any smooth one-form section to that one-form itself, so its graph is Lagrangian precisely when the one-form is closed.

Let $Q$ be a smooth manifold of dimension $n \ge 1$, let $(T^*Q, \omega_{\mathrm{can}} = -d\lambda_{\mathrm{can}})$ be its canonical cotangent bundle, and let $\alpha : Q \to T^*Q$ be a smooth $1$-form viewed as a section of $\pi : T^*Q \to Q$.

1. **Tautological pullback identity:** $\alpha^* \lambda_{\mathrm{can}} = \alpha$ as $1$-forms on $Q$.

2. **Closedness criterion:** $\alpha^* \omega_{\mathrm{can}} = -d\alpha$, so the embedded $n$-dimensional submanifold $\operatorname{graph}(\alpha) = \alpha(Q) \subset T^*Q$ is Lagrangian if and only if $d\alpha = 0$.

3. **Exactness criterion:** $\operatorname{graph}(\alpha)$ is an **exact Lagrangian** (meaning $\lambda_{\mathrm{can}}|_{\operatorname{graph}(\alpha)}$ is exact) if and only if $\alpha = df$ for some smooth function $f : Q \to \mathbb R$. In particular, the zero section $0_Q = \operatorname{graph}(0)$ is an exact Lagrangian submanifold.

## Depends on

- [Lagrangian submanifolds and graphs of symplectomorphisms](lagrangian-submanifold.md)
- [Canonical symplectic structure on a cotangent bundle](canonical-symplectic-structure-on-cotangent-bundle.md)

## Proof depends on

- [Lagrangian submanifolds and graphs of symplectomorphisms](lagrangian-submanifold.md)
- [Canonical symplectic structure on a cotangent bundle](canonical-symplectic-structure-on-cotangent-bundle.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.2 (Sections of $T^*Q$ and exact Lagrangians).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), §3.3 (Conormal bundles and closed $1$-forms).
