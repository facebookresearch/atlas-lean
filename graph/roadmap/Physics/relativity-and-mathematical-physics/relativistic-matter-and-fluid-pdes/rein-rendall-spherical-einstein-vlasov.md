# Rein–Rendall global existence for spherically symmetric Einstein–Vlasov

The spherically symmetric Einstein–Vlasov system describing a self-gravitating collisionless gas is locally well posed with a continuation criterion in terms of particle momenta, and small initial data lead to global solutions whose spacetime is future geodesically complete, with the matter dispersing.

Setting: signature $(-,+,+,+)$, units $G=c=1$, particles of rest mass $1$. In Schwarzschild coordinates the metric is $g=-e^{2\mu(t,r)}dt^2+e^{2\lambda(t,r)}dr^2+r^2\left(d\theta^2+\sin^2\theta\,d\phi^2\right)$, with regular centre $\lambda(t,0)=0$ and asymptotic flatness $\lambda(t,r),\mu(t,r)\to 0$ as $r\to\infty$. The matter is a spherically symmetric distribution function $f(t,x,v)\ge 0$, $x,v\in\mathbb{R}^3$, $r=|x|$, with $v$ the momentum in an orthonormal frame, satisfying

$$
\partial_t f+e^{\mu-\lambda}\frac{v}{\sqrt{1+|v|^2}}\cdot\partial_x f-\left(\dot\lambda\,\frac{x\cdot v}{r}+e^{\mu-\lambda}\mu'\sqrt{1+|v|^2}\right)\frac{x}{r}\cdot\partial_v f=0,
$$

coupled to the field equations

$$
e^{-2\lambda}(2r\lambda'-1)+1=8\pi r^2\rho,\qquad e^{-2\lambda}(2r\mu'+1)-1=8\pi r^2 p,
$$

where $\rho=\int\sqrt{1+|v|^2}\,f\,dv$ and $p=\int\left(\frac{x\cdot v}{r}\right)^2 f\,\frac{dv}{\sqrt{1+|v|^2}}$, and primes and dots denote $\partial_r$ and $\partial_t$. These formulas are used for $r>0$, where $x/r$ is defined, and are extended to the centre by regularity.

**Theorem (Rein–Rendall 1992).** (a) For every spherically symmetric $0\le f^\circ\in C^1_c(\mathbb{R}^6)$ such that $2m^\circ(r)< r$ for all $r>0$, where $m^\circ(r)=\int_{|y|< r}\rho^\circ(y)\,dy$, there is a unique local $C^1$ solution with $f(0)=f^\circ$, and it extends in Schwarzschild time as long as the momentum support $\sup\{|v|:f(s,x,v)\neq 0,\ s\le t\}$ remains bounded. (b) If in addition $f^\circ$ is sufficiently small (for fixed bounds on its support), the solution exists for all $t\ge 0$, the matter disperses, and the resulting spacetime is future geodesically complete. The local existence argument was completed in the erratum of 1996.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)

## Proof depends on

- [Global classical solutions of relativistic Vlasov–Maxwell](../../../Analysis/partial-differential-equations/viscous-dispersive-and-kinetic-evolution/global-classical-relativistic-vlasov-maxwell.md)
- [Contracted Bianchi identity and conservation](../../physical-cosmology/general-relativity-foundations/local-conservation-of-stress-energy.md)
- [Geodesic motion and proper time](../../physical-cosmology/general-relativity-foundations/geodesic-motion-proper-time.md)

## Expansion

(1) Define the Einstein–Vlasov system: the mass shell, the geodesic spray, the Vlasov equation and the energy-momentum tensor $T^{\mu\nu}=\int p^\mu p^\nu f\,\frac{dp}{|p_0|}$ (in a frame normalization), and verify $\nabla_\mu T^{\mu\nu}=0$; (2) reduce to spherical symmetry in Schwarzschild coordinates and derive the field equations above and the auxiliary equation for $\dot\lambda$; (3) solve the characteristic system of the Vlasov equation and set up an iteration for $(f,\lambda,\mu)$; (4) prove convergence of the iteration and the continuation criterion via bounds on the momentum support, as corrected in the erratum; (5) for small data, prove a dispersion estimate showing that $\rho$ and $p$ decay like $t^{-3}$ and that $\mu'$ and $\dot\lambda$ are integrable in time, so the momentum support stays bounded; (6) conclude global existence and future geodesic completeness.

## Sources

- G. Rein and A. D. Rendall, Global existence of solutions of the spherically symmetric Vlasov–Einstein system with small initial data, Communications in Mathematical Physics 150 (1992), no. 3, 561–583, doi:10.1007/BF02096962.
- G. Rein and A. D. Rendall, Erratum: Global existence of solutions of the spherically symmetric Vlasov–Einstein system with small initial data, Communications in Mathematical Physics 176 (1996), 475–478.
