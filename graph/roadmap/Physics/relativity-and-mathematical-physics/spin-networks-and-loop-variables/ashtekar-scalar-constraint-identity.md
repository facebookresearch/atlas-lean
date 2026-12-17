# Scalar constraint identity for Ashtekar variables

Let $(\Sigma,q)$ be an oriented smooth Riemannian three-manifold. Choose a smooth positively oriented orthonormal coframe on an open set with oriented local coordinates $(x^1,x^2,x^3)$, and write $\partial_a=\partial/\partial x^a$. All spatial and internal indices range from $1$ to $3$, and repeated indices are summed. Write $\tilde E^a_i$ for the densitized triad and $\Gamma^i=\Gamma_a{}^i\,dx^a$ for the compatible spin connection. Let $K_{ab}$ be the coordinate components of any smooth symmetric covariant two-tensor, with no field equation assumed, and set $K_a{}^i=K_{ab}\delta^{ij}e^b{}_j$, where $e^b{}_j$ are the components of the dual frame. For $\beta\in(0,\infty)\cup\{\mathrm i\}$, with $\mathrm i^2=-1$, put $A_a{}^i=\Gamma_a{}^i+\beta K_a{}^i$ and define its curvature by $F_{ab}{}^i=\partial_a A_b{}^i-\partial_b A_a{}^i+\epsilon^i{}_{jk}A_a{}^j A_b{}^k$. Write $q^{ab}$ for the inverse metric, $K^{ab}=q^{ac}q^{bd}K_{cd}$, and $R(q)$ for the scalar curvature with the sign convention that the unit round three-sphere has scalar curvature $6$. Then

$$
\det(q_{cd})\bigl(K_{ab}K^{ab}-(q^{ab}K_{ab})^2-R(q)\bigr)
=\epsilon^{ijk}\tilde E^a_i\tilde E^b_j F_{ab}{}^k
-2(1+\beta^2)\tilde E^{[a}_i\tilde E^{b]}_jK_a{}^iK_b{}^j.
$$

The antisymmetrization is $\tilde E^{[a}_i\tilde E^{b]}_j=(\tilde E^a_i\tilde E^b_j-\tilde E^b_i\tilde E^a_j)/2$. Since $\det(q_{cd})>0$, the equation $K_{ab}K^{ab}-(q^{ab}K_{ab})^2-R(q)=0$ is equivalent to the vanishing of the right-hand side. At $\beta=\mathrm i$ only the curvature polynomial remains, whereas for $\beta>0$ the quadratic correction has nonzero coefficient.

## Depends on

- [Densitized triad of an orthonormal coframe](densitized-triad.md)
- [Spin connection compatible with a spatial coframe](triad-spin-connection.md)

## Proof depends on

None.

## Sources

- J. F. Barbero G., "Real Ashtekar variables for Lorentzian signature space-times", Physical Review D 51 (1995), 5507–5510, arXiv:gr-qc/9410014v1, doi:10.1103/PhysRevD.51.5507, Eqs. (1), (4), (8), and (17), and the discussion following Eq. (8).
- G. Immirzi, "Real and complex connections for canonical gravity", Classical and Quantum Gravity 14 (1997), L177–L181, arXiv:gr-qc/9612030v1, doi:10.1088/0264-9381/14/10/002, §II, Eqs. (5), (7), and (10), using the metric expression in Eq. (5) and the connection expression in Eq. (10) on the Gauss constraint surface.
