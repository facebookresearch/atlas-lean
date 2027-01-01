# Clebsch's scalar equation for inviscid flow

On a connected open region of $\mathbb R^3$ over an open time interval, consider inviscid flow with $C^1$ velocity $u$, positive $C^1$ density $\rho$ and pressure $p=P(\rho)$. Let $J_\rho\subset(0,\infty)$ be an open interval containing every attained density and assume $P\in C^1(J_\rho)$. Let $\Phi$ be a continuous potential, differentiable in space, for the body force per unit mass. Assume the momentum equation

$$
D_t u=-\nabla\Phi-\rho^{-1}\nabla p,
\qquad D_t=\partial_t+u\cdot\nabla .
$$

Choose $h$ with $h'(r)=P'(r)/r$ for $r\in J_\rho$, so $dh=dp/\rho$. Suppose $u$ has a Clebsch representation by twice continuously differentiable scalar fields $\phi,\lambda,\mu$ with two material labels:

$$
u=-\nabla\phi+\lambda\nabla\mu,\qquad D_t\lambda=D_t\mu=0 .
$$

Then there exists a real $C^1$ function $g$ on the time interval such that $\widehat\phi(x,t)=\phi(x,t)+g(t)$ satisfies, with time derivatives taken at fixed position,

$$
\partial_t\widehat\phi-\lambda\,\partial_t\mu=h(\rho)+\tfrac12|u|^2+\Phi .
$$

## Depends on

- [Spatial gradient](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/space-grad.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)
- [Material derivative of a scalar](../../thermodynamics-and-heat-transfer/linear-irreversible-transport-and-onsager/entropy-material-deriv.md)

## Proof depends on

- [Constancy from a zero derivative on a closed interval](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)
- [Symmetry of mixed partial derivatives](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Remarks

The source's claims beyond the statement above. For a construction at fixed time see the [local Clebsch representation](local-clebsch-representation.md) (Art. 167 (1)–(7), p. 248). Without requiring the two labels to be material, Lamb sets $H=h(\rho)+|u|^2/2+\Phi-\partial_t\phi+\lambda\,\partial_t\mu$. Where the spatial gradients of $\lambda,\mu$ are independent, he writes $H$ locally as a function of $\lambda,\mu,t$ and obtains $D_t\lambda=-\partial_\mu H$ and $D_t\mu=\partial_\lambda H$ (Art. 167 (13)–(16), p. 249).

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Arts. 5 (1) and 6 (2), pp. 3–4; Art. 146 (5)–(6), p. 205; Art. 167 (1)–(7), p. 248, and (12)–(16), p. 249.
