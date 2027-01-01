# Lagrange's theorem on persistence of irrotationality

Consider a classical inviscid flow in three dimensions with $C^1$ velocity $u$, pressure $p$, positive density $\rho$ and single-valued force potential $\Phi$, all continuously differentiable in space and time. With $D_t=\partial_t+u\cdot\nabla$ acting componentwise, suppose

$$
D_t u=-\nabla\Phi-\rho^{-1}\nabla p,\qquad
D_t\rho=-\rho\,\nabla\cdot u .
$$

Assume $\rho=R(p)$ for a continuous function $R$, possibly constant. Let $z:I\to\mathbb R^3$ be a particle path, $\dot z(t)=u(z(t),t)$, in the fluid interior over an open interval $I$. Fix $t_0\in I$. Near this path assume a $C^2$ particle map $X(a,t)$ in initial positions $a$ and time, with $X(a,t_0)=a$, $X(z(t_0),t)=z(t)$, $\partial_t X(a,t)=u(X(a,t),t)$ and invertible $D_aX$. It suffices to have such a map around $a=z(t_0)$ over each compact time segment in $I$ containing $t_0$.

Write $\omega=\nabla\times u$ for vorticity. If $\omega(z(t_0),t_0)=0$, then

$$
\omega(z(t),t)=0\qquad(t\in I).
$$

The conclusion follows the same particles, not a fixed region of space.

## Depends on

- [Spatial gradient](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/space-grad.md)
- [Euclidean curl](euclidean-curl.md)
- [Vorticity](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/vorticity.md)
- [Material derivative of a scalar](../../thermodynamics-and-heat-transfer/linear-irreversible-transport-and-onsager/entropy-material-deriv.md)
- [Spatial divergence](../../thermodynamics-and-heat-transfer/linear-irreversible-transport-and-onsager/entropy-divergence.md)

## Proof depends on

- [Constancy from a zero derivative on a closed interval](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)
- [Weber's transformation of the Lagrangian equations](weber-transformation.md)
- [Jacobi's formula for a matrix with derivative given by left multiplication](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/det-of-mul.md)
- [Symmetry of mixed partial derivatives](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Remarks

The source's claims beyond the statement above. Lamb also treats a finite material portion on which $u=-\nabla\phi$ for a single-valued scalar $\phi$ at one time. Under the same regularity, with the particle map a diffeomorphism on that portion onto its image at each time, a velocity potential of this kind exists on that portion both earlier and later (Art. 17 (1) and following proof, pp. 17–18). For the deformation formula used in the particle argument (Art. 146 (3), p. 205), compare [Cauchy's formula under the pressure law $p=P(\rho)$](helmholtz-material-vorticity-conservation.md).

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 4 and footnote, p. 3; Arts. 5 (1), 6 (2), 7 (3), pp. 3–5; Art. 14 (1), p. 14; Art. 17 (1), pp. 17–18; Art. 33 (1)–(3) and conclusion, pp. 35–37; Art. 145 (1), p. 202; Art. 146, hypotheses p. 203, (2)–(3) and paragraph after (3), pp. 204–205.
