# Numerical fluxes and cell balances for gas flow and shallow water: core results

Schemes that balance fluxes through the faces of cells, for gas dynamics, shallow water and incompressible flow: numerical fluxes for systems, preservation of positivity and equilibria, and entropy stability.

Mathematics Subject Classification (MSC2020): 76M12.

## Depends on

- [Godunov's finite-volume method and numerical flux](../../../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/conservative-finite-volume-schemes/godunov-numerical-flux.md)
- [Harten's theorem for total-variation-diminishing incremental schemes](../../../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/conservative-finite-volume-schemes/harten-tvd-sufficient-condition.md)
- [Variational min-max formula and monotonicity of Godunov's numerical flux](../../../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/conservative-finite-volume-schemes/godunov-flux-variational-formula-and-monotonicity.md)
- [Rankine–Hugoniot jump condition for hyperbolic systems of conservation laws](../../../oblique-shock-waves/rankine-hugoniot-jump-condition-for-hyperbolic-systems.md)

## Proof depends on

None.

## Expansion

A good expansion replaces this node by pages that each state one result and cite the source they follow. It has at least these, in this order:

1. Harten–Lax–van Leer flux and its contact-restoring version
2. Preservation of positive density and pressure by the first-order Euler Godunov update under a noninteraction Courant bound for nonvacuum Riemann fans
3. Second-order piecewise linear reconstruction with a minmod limiter and a strong-stability-preserving Runge–Kutta update for scalar advection
4. Well-balancing of hydrostatic reconstruction for a lake at rest with dry cells, with nonnegative depths under a flux-dependent Courant bound
5. Compatibility condition and convergence of finite volumes for diffusion on admissible meshes
6. Rhie–Chow interpolation and the removal of pressure checkerboards

It also uses these results, which belong to other subjects (codes in brackets). Link a page of each where there is one; otherwise plan the result in its own subject:

- Roe linearisation for a hyperbolic system and for the Euler equations (65M08)
- Entropy-conservative fluxes and Tadmor's comparison criterion for entropy stability (65M08)

Search the graph for each of them first, and link a page that states it. Before you remove this node, compare the folder with a graduate textbook or a survey of the subject, and leave a node for each part of the subject that has no page.

## Related topics

- [Conservative finite-volume schemes](../../../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/conservative-finite-volume-schemes/README.md)
- [Finite difference and finite volume schemes](../../../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/README.md)
- [Nonlinear shallow-water equations](../../../../../EarthScience/geophysical-fluid-dynamics/nonlinear-shallow-water-equations/README.md)

## Sources

- Associate Editors of Mathematical Reviews and zbMATH, [*MSC2020-Mathematics Subject Classification System*](https://msc2020.org/MSC_2020.pdf), 2020, code 76M12, for the scope of the subject.
