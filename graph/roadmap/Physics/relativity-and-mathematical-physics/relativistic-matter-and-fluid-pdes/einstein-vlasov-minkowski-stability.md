# Global nonlinear stability of Minkowski spacetime for the Einstein–Vlasov system

Minkowski space is nonlinearly stable as a solution of the Einstein equations coupled to collisionless matter: small asymptotically flat perturbations, including a small compactly supported Vlasov gas of massless or massive particles, evolve to future causally geodesically complete spacetimes that converge to Minkowski space.

Setting: signature $(-,+,+,+)$, units $G=c=1$. The Einstein–Vlasov system for particles of rest mass $m\ge 0$ is

$$
R_{\mu\nu}-\tfrac12 R\,g_{\mu\nu}=8\pi T_{\mu\nu},\qquad T_{\mu\nu}(x)=\int_{P_x}f\,p_\mu p_\nu\,d\mu_{P_x},\qquad X_g f=0,
$$

where $P_x=\{p\in T_xM:\ g(p,p)=-m^2,\ p\text{ future directed}\}$ is the mass shell, $d\mu_{P_x}$ the invariant measure on it, $d^3p/p^0$ in a local orthonormal frame (for $m=0$ the zero momentum is excluded and the induced metric is degenerate, so it gives no volume form), $f\ge 0$ is a function on the mass shell bundle and $X_g$ is the geodesic spray. Initial data $(\Sigma\cong\mathbb{R}^3,\bar g,k,f_0)$ consist of a Riemannian metric, a symmetric $2$-tensor and an initial distribution function satisfying the constraint equations.

**Theorem (Taylor 2017; Lindblad–Taylor 2020; Fajman–Joudioux–Smulevici 2021).** Let $(\bar g,k,f_0)$ be asymptotically flat initial data sufficiently close to the Minkowski data $(\delta,0,0)$ in the weighted Sobolev norms of the respective work, with these support hypotheses: in the theorems of Taylor and of Lindblad–Taylor, $f_0$ is compactly supported in space and momentum; in the theorem of Fajman–Joudioux–Smulevici, the data coincide outside a ball with Schwarzschild data of small mass $M\ge 0$, a parameter of the metric and not the rest mass $m$, and $f_0$ is only required to have small velocity-weighted Sobolev norms, so its momentum support need not be compact. In each of the cases (i) massless particles, $m=0$ (Taylor), and (ii) massive particles, $m>0$ (Lindblad–Taylor in harmonic gauge; Fajman–Joudioux–Smulevici by a vector field method on hyperboloidal foliations), the maximal globally hyperbolic development is future causally geodesically complete, the metric converges to the Minkowski metric with decay rates as in the vacuum problem, and the matter disperses, with the energy-momentum tensor decaying as $t\to\infty$.

## Depends on

- [Christodoulou–Klainerman stability of Minkowski space](../positive-mass-and-black-hole-stability/christodoulou-klainerman-minkowski-stability.md)
- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [Einstein constraint equations](../causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)

## Proof depends on

- [Choquet-Bruhat local well-posedness of the Einstein equations](../causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-local-well-posedness.md)
- [Global classical solutions of relativistic Vlasov–Maxwell](../../../Analysis/partial-differential-equations/viscous-dispersive-and-kinetic-evolution/global-classical-relativistic-vlasov-maxwell.md)

## Expansion

(1) Define the mass shell bundle, the geodesic spray and the Vlasov energy-momentum tensor, and verify the divergence identity; (2) formulate the reduced Einstein equations in harmonic (wave) coordinates or in a double null gauge, with the weak null structure of the quasilinear terms; (3) develop vector field methods for the Vlasov equation: commutators built from the complete lifts of Minkowski Killing and conformal Killing fields, and Klainerman–Sobolev inequalities for velocity averages; (4) for massless particles, exploit the localization of the support of $f$ near the light cone and estimate along a double null foliation; (5) for massive particles, prove decay of velocity averages like $t^{-3}$ inside the light cone, using either harmonic coordinates and Lindblad–Rodnianski type estimates or hyperboloidal energies; (6) close a bootstrap for the coupled system and deduce geodesic completeness.

## Sources

- M. Taylor, The global nonlinear stability of Minkowski space for the massless Einstein–Vlasov system, Annals of PDE 3 (2017), no. 1, Art. 9, doi:10.1007/s40818-017-0026-8.
- H. Lindblad and M. Taylor, Global stability of Minkowski space for the Einstein–Vlasov system in the harmonic gauge, Archive for Rational Mechanics and Analysis 235 (2020), no. 1, 517–633, doi:10.1007/s00205-019-01425-1.
- D. Fajman, J. Joudioux and J. Smulevici, The stability of the Minkowski space for the Einstein–Vlasov system, Analysis & PDE 14 (2021), no. 2, 425–531, doi:10.2140/apde.2021.14.425.
