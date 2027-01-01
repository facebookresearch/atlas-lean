# Carter–Robinson–Mazur Kerr–Newman uniqueness theorem

A stationary, axisymmetric, asymptotically flat electrovacuum black hole with connected non-degenerate horizon is determined by its mass, angular momentum and charge: its domain of outer communications is isometric to that of a Kerr–Newman solution (the no-hair theorem).

Setting: signature $(-,+,+,+)$, units $G=c=1$, Gaussian electromagnetic units. Let $(M,g,F)$ be a smooth solution of the Einstein–Maxwell equations

$$
R_{\mu\nu}-\tfrac12 R\,g_{\mu\nu}=2\left(F_{\mu\alpha}F_\nu{}^{\alpha}-\tfrac14 g_{\mu\nu}F_{\alpha\beta}F^{\alpha\beta}\right),\qquad dF=0,\qquad d{\star}F=0 .
$$

Assume: (i) there are two commuting Killing fields $\xi$ and $\eta$ preserving $F$, where $\xi$ is timelike near infinity and $\eta$ generates an isometric $U(1)$ action with $2\pi$-periodic orbits and non-empty axis; (ii) $\xi$ has complete orbits, the domain of outer communications $\mathcal{D}$ is globally hyperbolic and asymptotically flat with one end, and $\mathcal{D}$ contains a spacelike hypersurface whose closure is a smooth manifold with compact boundary on the horizon, complete for its induced metric; (iii) the future event horizon $\mathcal{H}^+=\partial\mathcal{D}\cap I^+(\mathcal{D})$ is connected, has compact cross-sections and is a smooth non-degenerate Killing horizon. The Kerr–Newman metric with parameters $(M,a,Q)$ in Boyer–Lindquist coordinates is

$$
g=-\frac{\Delta-a^2\sin^2\theta}{\Sigma}\,dt^2-\frac{2a\sin^2\theta\,(r^2+a^2-\Delta)}{\Sigma}\,dt\,d\phi+\frac{(r^2+a^2)^2-\Delta a^2\sin^2\theta}{\Sigma}\,\sin^2\theta\,d\phi^2+\frac{\Sigma}{\Delta}\,dr^2+\Sigma\,d\theta^2,
$$

with $\Sigma=r^2+a^2\cos^2\theta$, $\Delta=r^2-2Mr+a^2+Q^2$ and electromagnetic potential $A=-\frac{Qr}{\Sigma}\left(dt-a\sin^2\theta\,d\phi\right)$.

**Theorem (Carter 1971; Robinson 1975; Mazur 1982).** Under hypotheses (i)–(iii) there are constants $M>0$, $a$ and $Q$ with $a^2+Q^2< M^2$ such that $(\mathcal{D},g)$ is isometric to the region $\{r>r_+\}$, $r_+=M+\sqrt{M^2-a^2-Q^2}$, of the Kerr–Newman metric, the isometry carrying $F$ to $dA$ up to a constant duality rotation. Here $M$ is the ADM mass, $J=aM$ the angular momentum and $|Q|$ the duality-invariant total charge, $Q^2$ being the sum of the squares of the electric and magnetic charges. The vacuum case $Q=0$ (Kerr) is due to Carter and Robinson; the electrovacuum case is due to Mazur.

## Depends on

- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Kerr horizons and extremality](../../physical-cosmology/rotating-black-holes/kerr-horizons-and-extremality.md)
- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [Asymptotically flat initial data and ADM mass](../positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)

## Proof depends on

- [Hawking's black hole rigidity theorem](hawking-black-hole-rigidity-theorem.md)
- [Hawking's black hole topology theorem](hawking-black-hole-topology-theorem.md)
- [Friedman–Schleich–Witt topological censorship theorem](topological-censorship-theorem.md)
- [Israel–Bunting–Masood-ul-Alam static black hole uniqueness theorem](israel-static-black-hole-uniqueness.md)

## Expansion

(1) Define Killing horizons, surface gravity and the domain of outer communications, and use topological censorship for simple connectivity of $\mathcal{D}$; (2) prove orthogonal transitivity (circularity) of the $\mathbb{R}\times U(1)$ action from the field equations, and construct Weyl–Papapetrou coordinates $(\rho,z)$ on the orbit space, a half-plane, with $\rho^2=-\det\left(g(K_i,K_j)\right)$; (3) introduce the Ernst potentials and reduce the field equations to a harmonic map from $\mathbb{R}^3$ minus the axis into the symmetric space $SU(2,1)/S(U(2)\times U(1))$; (4) derive the boundary conditions on the axis rods and on the horizon rod, and the asymptotics fixed by $(M,J,Q)$; (5) prove Mazur's divergence identity for the difference of two such harmonic maps (Robinson's identity in vacuum) and deduce uniqueness for given boundary data; (6) identify the Kerr–Newman solution as the solution with these data, the static vacuum case reducing to the Israel theorem; for nonzero charge the static case needs the uniqueness theorem for static electrovacuum black holes instead.

## Sources

- B. Carter, Axisymmetric black hole has only two degrees of freedom, Physical Review Letters 26 (1971), 331–333, doi:10.1103/PhysRevLett.26.331.
- D. C. Robinson, Uniqueness of the Kerr black hole, Physical Review Letters 34 (1975), 905–906, doi:10.1103/PhysRevLett.34.905.
- P. O. Mazur, Proof of uniqueness of the Kerr–Newman black hole solution, Journal of Physics A: Mathematical and General 15 (1982), 3173, doi:10.1088/0305-4470/15/10/021.
- P. T. Chruściel, J. Lopes Costa and M. Heusler, Stationary black holes: uniqueness and beyond, Living Reviews in Relativity 15 (2012), 7, doi:10.12942/lrr-2012-7.
