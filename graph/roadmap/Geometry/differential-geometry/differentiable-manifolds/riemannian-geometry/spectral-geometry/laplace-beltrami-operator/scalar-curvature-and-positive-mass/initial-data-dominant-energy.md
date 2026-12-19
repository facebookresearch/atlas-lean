# Initial data and the dominant energy condition

Let $M$ be a boundaryless manifold of dimension $n\ge 3$. An initial data set
$(M,g,k)$ consists of a complete $C^2$ Riemannian metric $g$ and a $C^1$
symmetric covariant two-tensor $k$. Write $\nabla$ for the Levi-Civita
connection, $R_g$ for scalar curvature and $\operatorname{tr}_g$ for metric
trace. Define the momentum tensor $\pi$, mass density $\mu$ and current
one-form $J$ by

$$
\begin{aligned}
\pi &= k-(\operatorname{tr}_g k)g,\\
2\mu &= R_g+(\operatorname{tr}_g k)^2-|k|_g^2,\\
J_j &= \nabla^i\pi_{ij}.
\end{aligned}
$$

Indices are raised with $g$ and repeated indices are summed. The **dominant
energy condition** is $\mu\ge |J|_g$ at every point; the **strict** condition
uses $>$ everywhere. The norm of $J$ is that of its metric dual vector.

## Depends on

- [Scalar curvature](../../../curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Levi-Civita connection](../../../levi-civita-connection/levi-civita-exists-unique.md)

## Proof depends on

None.

## Sources

- M. Eichmair, [*The Jang equation reduction of the spacetime positive energy theorem in dimensions less than eight*](https://arxiv.org/abs/1206.2553v3), Comm. Math. Phys. 319 (2013), arXiv:1206.2553v3, Definition 1, p. 1.
- M. Eichmair, L.-H. Huang, D. A. Lee and R. Schoen, [*The spacetime positive mass theorem in dimensions less than eight*](https://arxiv.org/abs/1110.2087v2), J. Eur. Math. Soc. 18 (2016), arXiv:1110.2087v2, Definition 3, pp. 5–6, and the strict inequality in §3, p. 10.
