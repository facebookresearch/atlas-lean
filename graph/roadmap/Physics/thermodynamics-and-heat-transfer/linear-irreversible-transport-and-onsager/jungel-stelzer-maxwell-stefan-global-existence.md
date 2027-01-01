# Jüngel–Stelzer global existence and entropy dissipation for Maxwell–Stefan diffusion

The isobaric, isothermal Maxwell–Stefan equations of a mixture of at least three components, with no-flux boundary conditions, have global bounded weak solutions for arbitrary initial data, and without reactions these solutions converge exponentially to the homogeneous state with the same species amounts.

Let $N\ge2$ and consider $N+1$ components. Let $\Omega\subset\mathbb{R}^d$, $d\le3$, be a bounded domain with $\partial\Omega\in C^{1,1}$ and exterior unit normal $\nu$, and let $(D_{ij})$ be a symmetric $(N+1)\times(N+1)$ matrix with $D_{ij}>0$ for $i\ne j$ (the Maxwell–Stefan diffusivities). For molar concentrations $c=(c_1,\dots,c_{N+1})$ with total concentration normalized to $\sum_{i=1}^{N+1}c_i=1$ and molar fluxes $J_1,\dots,J_{N+1}$, the Maxwell–Stefan system without reactions is

$$\partial_tc_i+\operatorname{div}J_i=0,\qquad\nabla c_i=-\sum_{j\ne i}\frac{c_jJ_i-c_iJ_j}{D_{ij}}\qquad(i=1,\dots,N+1),\qquad \sum_{i=1}^{N+1}J_i=0\ \text{ in }\Omega,\ t>0,$$

with $\nabla c_i\cdot\nu=0$ on $\partial\Omega$ and $c_i(\cdot,0)=c_i^0$ in $\Omega$. The initial data $c_1^0,\dots,c_N^0$ are nonnegative measurable functions with $\sum_{i=1}^Nc_i^0\le1$, and $c_{N+1}^0=1-\sum_{i=1}^Nc_i^0$. The flux–gradient relations are not explicit: Bothe showed that they can be inverted on a subspace when all $c_i>0$, and after eliminating $c_{N+1}=1-\sum_{i\le N}c_i$ the system becomes a parabolic cross-diffusion system for $c'=(c_1,\dots,c_N)$. Let $V=\{u\in H^2(\Omega):\nabla u\cdot\nu=0\text{ on }\partial\Omega\}$ and let $V'$ be its dual.

*Theorem.* (1) (Jüngel–Stelzer, Theorem 1.) There is a weak solution with

$$c_i\in L^2_{\mathrm{loc}}(0,\infty;H^1(\Omega)),\qquad\partial_tc_i\in L^2_{\mathrm{loc}}(0,\infty;V'),\qquad0\le c_i\le1\ (i\le N),\qquad c_{N+1}=1-\sum_{i=1}^Nc_i\ge0 ;$$

it is a weak solution of the reduced system for $c'$, which is equivalent to the full system where all $c_i>0$. (2) (Jüngel–Stelzer, Theorem 2.) Suppose moreover that $\|c_i^0\|_{L^1(\Omega)}>0$ for every $i=1,\dots,N+1$, put $\bar c_i=|\Omega|^{-1}\int_\Omega c_i^0\,dx$, and let $H^*[c^0]=\sum_{i=1}^{N+1}\int_\Omega c_i^0\ln(c_i^0/\bar c_i)\,dx$ be the relative entropy. Then the weak solution of (1) satisfies

$$\|c_i(\cdot,t)-\bar c_i\|_{L^1(\Omega)}\le Ce^{-\lambda t}\sqrt{H^*[c^0]}\qquad\text{for all }t>0\text{ and }i=1,\dots,N+1,$$

with $C>0$ depending only on $\Omega$ and $\lambda>0$ depending only on $\Omega$ and $(D_{ij})$.

## Context

Graduate transport phenomena and nonlinear PDE. Maxwell–Stefan diffusion governs mixtures in which the flux of each species depends on all composition gradients; it describes uphill and osmotic diffusion, which Fick's law with a single diffusivity cannot. Bothe proved local-in-time existence of a unique solution for general initial data and characterized the spectrum of the Maxwell–Stefan matrix by Perron–Frobenius theory; Jüngel and Stelzer obtain global solutions from the entropy structure. Their existence theorem also allows reaction terms $r_i(c)$ with $\sum_ir_i=0$ and $\sum_ir_i(c)\ln c_i\le0$.

## Depends on

None.

## Proof depends on

- [Aubin–Lions–Simon compactness theorem](../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/aubin-lions-simon-compactness.md)

## Expansion

In entropy variables $w_i=\ln(c_i/c_{N+1})$, $i\le N$, the reduced system becomes $\partial_tc'(w)=\operatorname{div}(B(w)\nabla w)$ with $B(w)$ symmetric positive definite, and the inverse map $c_i=e^{w_i}/(1+e^{w_1}+\dots+e^{w_N})$ takes values in the open simplex, which gives the $L^\infty$ bounds without a maximum principle. Formally the entropy $H[c]=\int_\Omega\sum_{i=1}^{N+1}c_i(\ln c_i-1)\,dx$ satisfies $\frac{dH}{dt}+K\sum_{i=1}^{N+1}\int_\Omega|\nabla\sqrt{c_i}|^2\,dx\le0$ with $K>0$ depending only on $(D_{ij})$; the proof makes the discrete version rigorous for an implicit Euler scheme regularized by $\varepsilon(\Delta^2w+w)$, solved by the Leray–Schauder fixed-point theorem, and passes to the limit by a compactness result of Aubin–Lions type. The boundary regularity $\partial\Omega\in C^{1,1}$ is needed for the elliptic estimate $\|w\|_{H^2(\Omega)}\le C\|f\|_{L^2(\Omega)}$ for $-\Delta w+w=f$ with Neumann conditions. Exponential decay follows from the entropy-dissipation inequality, the logarithmic Sobolev inequality and the Csiszár–Kullback inequality. A good expansion adds planned pages for the invertibility of the Maxwell–Stefan matrix on its range, the boundedness-by-entropy transformation and the discrete entropy inequality, and states (1) and (2) separately.

## Sources

- A. Jüngel and I. V. Stelzer, *Existence analysis of Maxwell–Stefan systems for multicomponent mixtures*, SIAM Journal on Mathematical Analysis 45 (2013), no. 4, 2421–2440, doi:10.1137/120898164; arXiv:1211.2394, Theorems 1 and 2 and the assumptions stated before them.
- D. Bothe, *On the Maxwell–Stefan approach to multicomponent diffusion*, in *Parabolic Problems: The Herbert Amann Festschrift*, Progress in Nonlinear Differential Equations and Their Applications, vol. 80, Birkhäuser, Basel, 2011, pp. 81–93, doi:10.1007/978-3-0348-0075-4_5 (local well-posedness and invertibility of the flux–force relations).
