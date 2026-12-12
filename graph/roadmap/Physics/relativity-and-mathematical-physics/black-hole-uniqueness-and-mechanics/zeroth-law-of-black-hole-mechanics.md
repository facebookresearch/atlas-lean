# Bardeen–Carter–Hawking zeroth law of black hole mechanics

The surface gravity of a stationary black hole is constant over its event horizon whenever the matter obeys the dominant energy condition, the analogue of uniform temperature in thermal equilibrium.

Setting: signature $(-,+,+,+)$, units $G=c=1$. Let $(M,g)$ satisfy Einstein's equations $G_{\mu\nu}=8\pi T_{\mu\nu}$, where $T$ obeys the dominant energy condition: $-T^\mu{}_\nu Y^\nu$ is future causal for every future causal $Y$. A Killing horizon of a Killing field $K$ is a null hypersurface $\mathcal{H}$ to which $K$ is normal. The surface gravity $\kappa$ is the function on $\mathcal{H}$ defined by

$$
K^\nu\nabla_\nu K^\mu=\kappa K^\mu\quad\text{on }\mathcal{H},\qquad\text{equivalently}\qquad \nabla_\mu(K^\nu K_\nu)=-2\kappa K_\mu\quad\text{on }\mathcal{H}.
$$

**Theorem (Bardeen–Carter–Hawking 1973).** If $\mathcal{H}$ is a connected Killing horizon of a Killing field $K$ in such a spacetime, then $\kappa$ is constant on $\mathcal{H}$. In particular, the surface gravity of the event horizon of a stationary black hole satisfying the dominant energy condition is constant whenever that horizon is a Killing horizon, as the rigidity theorem guarantees for analytic vacuum black holes.

## Depends on

- [Hawking's black hole rigidity theorem](hawking-black-hole-rigidity-theorem.md)
- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)

## Proof depends on

- [Focusing of null geodesic congruences](../black-holes-and-singularities/null-congruence-focusing.md)
- [Contracted Bianchi identity and conservation](../../physical-cosmology/general-relativity-foundations/contracted-bianchi-conservation.md)

## Expansion

(1) Define Killing horizons and the surface gravity, and show that $\kappa$ is constant along each null generator, $K(\kappa)=0$; (2) derive the identity $K_{[\rho}\nabla_{\sigma]}\kappa=-K_{[\rho}R_{\sigma]\nu}K^\nu$ on $\mathcal{H}$ from the Killing equation and $\nabla_\mu\nabla_\nu K_\rho=R_{\rho\nu\mu}{}^{\sigma}K_\sigma$; (3) apply the Raychaudhuri equation to the generators, which have vanishing expansion and shear, to get $R_{\mu\nu}K^\mu K^\nu=0$, hence $T_{\mu\nu}K^\mu K^\nu=0$ on $\mathcal{H}$; (4) use the dominant energy condition: $-T^\mu{}_\nu K^\nu$ is causal and orthogonal to the null vector $K$, hence proportional to $K$, so $R_{\mu\nu}K^\nu$ is proportional to $K_\mu$ on $\mathcal{H}$; (5) conclude that the derivatives of $\kappa$ tangent to $\mathcal{H}$ vanish, so $\kappa$ is locally constant, hence constant on connected $\mathcal{H}$.

## Sources

- J. M. Bardeen, B. Carter and S. W. Hawking, The four laws of black hole mechanics, Communications in Mathematical Physics 31 (1973), 161–170, doi:10.1007/BF01645742.
- R. M. Wald, General Relativity, University of Chicago Press, 1984, Chapter 12, ISBN 978-0-226-87033-5.
