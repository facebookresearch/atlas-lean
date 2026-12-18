# Helmholtz's minimum-dissipation theorem for Stokes flow

Among all incompressible velocity fields in a bounded region with the same boundary velocity, the solution of the Stokes equations dissipates the least energy, and it is the only field that does so.

Let $V \subset \mathbb R^3$ be a bounded connected open set with smooth boundary, so that $\overline V$ is a compact smooth manifold with boundary, and let $\mu > 0$. For a velocity field $w$ write $E(w)_{ij} = \tfrac12(\partial_iw_j + \partial_jw_i)$ for its rate-of-strain tensor and

$$\mathcal D(w) = 2\mu\int_V E(w)_{ij}\,E(w)_{ij}\,dV$$

for its viscous dissipation, summing over repeated indices. Let $u \in C^2(\overline V;\mathbb R^3)$ and $p \in C^1(\overline V)$ solve the Stokes equations

$$\mu\Delta u = \nabla p, \qquad \nabla\cdot u = 0 \qquad \text{in } V,$$

and let $\tilde u \in C^2(\overline V;\mathbb R^3)$ satisfy $\nabla\cdot\tilde u = 0$ in $V$ and $\tilde u = u$ on $\partial V$. Then

$$\mathcal D(\tilde u) \ge \mathcal D(u),$$

with equality if and only if $\tilde u = u$ on $\overline V$. Here $C^k(\overline V)$ means restrictions to $\overline V$ of $C^k$ functions on a neighbourhood of $\overline V$.

## Depends on

None.

## Proof depends on

- [Stokes' theorem for a smooth manifold with boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Expansion

Expanding $\tilde E = E + (\tilde E - E)$ gives

$$\mathcal D(\tilde u) = \mathcal D(u) + \mathcal D(\tilde u - u) + 4\mu\int_V E_{ij}(\tilde E_{ij} - E_{ij})\,dV .$$

The stress $\sigma_{ij} = -p\delta_{ij} + 2\mu E_{ij}$ of the Stokes flow is symmetric and divergence free, and $\tilde E_{ii} = E_{ii} = 0$, so the cross term equals $2\int_V\partial_i\big(\sigma_{ij}(\tilde u_j - u_j)\big)\,dV$, which the divergence theorem turns into a boundary integral that vanishes because $\tilde u = u$ on $\partial V$. Hence $\mathcal D(\tilde u) - \mathcal D(u) = \mathcal D(\tilde u - u) \ge 0$. Equality forces $E(\tilde u - u) = 0$, so $\tilde u - u$ is an infinitesimal rigid motion $a + b\times x$ on the connected set $V$; it vanishes on $\partial V$, which is not contained in a line, so $a = b = 0$. Applied to two Stokes flows with the same boundary velocity, the theorem gives uniqueness of the Stokes flow. The exterior-sphere problem additionally needs a condition at infinity.

## Sources

- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Section 3.4.2, "Uniqueness and the Minimum Dissipation Theorem", with the dissipation formula (3.9) and the divergence-free Stokes stress (3.28), pp. 83–85; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf). Published as D. Tong, *Fluid Mechanics*, Lectures on Theoretical Physics, Volume 4, Cambridge University Press.
