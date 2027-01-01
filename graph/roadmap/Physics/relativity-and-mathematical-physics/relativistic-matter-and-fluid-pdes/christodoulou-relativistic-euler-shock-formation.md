# Christodoulou's shock formation theorem for 3D relativistic Euler fluids

Small, smooth, irrotational perturbations of a constant state of a relativistic perfect fluid in three space dimensions can develop shocks: the maximal classical development terminates at a singular boundary where acoustic wave fronts collapse, the fluid variables stay bounded and their first derivatives blow up.

Setting: signature $(-,+,+,+)$, Minkowski space $(\mathbb{R}^{3+1},\eta)$, units $c=1$. A perfect fluid with energy density $\rho$, pressure $p$, particle density $n$ and four-velocity $u$, $\eta(u,u)=-1$, obeys

$$
T^{\mu\nu}=(\rho+p)u^\mu u^\nu+p\,\eta^{\mu\nu},\qquad \partial_\mu T^{\mu\nu}=0,\qquad \partial_\mu(nu^\mu)=0,
$$

with an equation of state for which the sound speed $c_s$ satisfies $0< c_s<1$. For isentropic irrotational flow there is, locally or on a simply connected domain, a potential $\phi$ with $hu_\mu=-\partial_\mu\phi$, where $h$ is the enthalpy per particle, and the equations reduce to the quasilinear wave equation $\partial_\mu\left(\frac{n}{h}\,\partial^\mu\phi\right)=0$, whose characteristic hypersurfaces are null for the acoustical metric $\eta+(1-c_s^2)\,u\otimes u$, with $u$ viewed as a one-form. Initial data on $\{t=0\}$ are smooth, isentropic and irrotational and coincide with a constant state (fluid at rest with constant density) outside the unit ball; $\varepsilon$ denotes the size of their departure from the constant state in a suitable Sobolev norm.

**Theorem (Christodoulou 2007).** Assume that the genuine nonlinearity coefficient of the acoustical wave equation is nonzero at the constant background state. Then for $\varepsilon$ sufficiently small the maximal classical development of the data is described completely. Smallness alone does not produce a shock: the zero perturbation stays constant. If the data satisfy Christodoulou's explicit non-degeneracy condition on the initial perturbation, the boundary of the maximal classical development has a non-empty singular part on which the inverse density $\mu$ of the outgoing acoustical null hypersurfaces vanishes; up to this singular part the fluid variables remain bounded and continuous, while their first derivatives in rectangular coordinates blow up, signalling shock formation. The theorem also gives a detailed description of the geometry of the singular boundary and of the behaviour of the solution there.

## Depends on

- [Lorentzian metric](../lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Contracted Bianchi identity and conservation](../../physical-cosmology/general-relativity-foundations/local-conservation-of-stress-energy.md)

## Proof depends on

- [Christodoulou–Klainerman stability of Minkowski space](../positive-mass-and-black-hole-stability/christodoulou-klainerman-minkowski-stability.md)

## Expansion

(1) Derive the relativistic Euler equations, the irrotational isentropic reduction to the potential $\phi$, and the acoustical metric; (2) construct an acoustical eikonal function $u$ whose level sets are outgoing characteristic hypersurfaces, and define the inverse density $\mu$ of these wave fronts; (3) derive the transport equation for $\mu$ and identify the genuine nonlinearity coefficient whose sign drives $\mu\to 0$; (4) build commutation vector fields adapted to the acoustical geometry and prove energy estimates for the variations of $\phi$ with weights in $\mu$ that degenerate toward the singular boundary; (5) control the top-order acoustical geometry by the elliptic-hyperbolic structure of the eikonal equation, compensating the loss of derivatives; (6) close the bootstrap uniformly as $\mu\to 0$ and show that $\mu$ vanishes in finite time under the non-degeneracy condition; (7) describe the singular boundary and the blow-up of first derivatives of the fluid variables.

## Sources

- D. Christodoulou, The Formation of Shocks in 3-Dimensional Fluids, EMS Monographs in Mathematics, European Mathematical Society, Zürich, 2007, ISBN 978-3-03719-031-9.
