# Maxwell stress–energy tensor and the dominant energy condition

**Theorem (Hawking and Ellis, Chapter 3 and §4.3; Wald, Chapters 4 and 9 (not read; unverified)).** On a four-dimensional Lorentzian manifold, $T^{\mu\nu} = F^{\mu\alpha}F^{\nu}{}_{\alpha} - \tfrac14 g^{\mu\nu}F_{\alpha\beta}F^{\alpha\beta}$ is symmetric, traceless, and obeys the dominant energy condition, with $\nabla_\mu T^{\mu\nu} = -F^{\nu\alpha}J_\alpha$ on solutions of Maxwell's equations.

Setting. $(M, g)$ is a smooth time-oriented Lorentzian manifold of dimension $4$ and signature $(-, +, +, +)$ with Levi-Civita connection $\nabla$ ([Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)); units are Heaviside–Lorentz with $c = \varepsilon_0 = \mu_0 = 1$. $F$ is a smooth real two-form on $M$, indices are moved with $g$, and

$$
T^{\mu\nu} = F^{\mu\alpha} F^{\nu}{}_{\alpha} - \frac14 g^{\mu\nu} F_{\alpha\beta} F^{\alpha\beta} .
$$

1. (Algebraic properties, pointwise, for every two-form $F$.) $T^{\mu\nu} = T^{\nu\mu}$ and $g_{\mu\nu} T^{\mu\nu} = 0$.
2. (Energy density.) For a future-directed unit timelike vector $u$ let $E^\mu = F^{\mu}{}_{\nu} u^\nu$ and $B^\mu = \tfrac12 \epsilon^{\mu\nu\alpha\beta} u_\nu F_{\alpha\beta}$ be the electric and magnetic fields measured by $u$, where $\epsilon$ is the volume form of a chosen orientation of $T_pM$ (the formula below does not depend on that choice). Then $T_{\mu\nu} u^\mu u^\nu = \tfrac12 (E_\mu E^\mu + B_\mu B^\mu) \ge 0$, with equality if and only if $F = 0$ at that point.
3. (Dominant energy condition.) $T_{\mu\nu} u^\mu v^\nu \ge 0$ for all future-directed causal vectors $u, v$ at the same point; equivalently, for every future-directed causal $u$ the vector $-T^{\mu}{}_{\nu} u^\nu$ is future-directed causal or zero.
4. (Conservation law.) If $F$ solves Maxwell's equations

    $$
    dF = 0, \qquad \nabla_\mu F^{\mu\nu} = -J^\nu
    $$

    for a smooth current vector field $J$, then

    $$
    \nabla_\mu T^{\mu\nu} = -F^{\nu\alpha} J_\alpha ,
    $$

    the negative of the Lorentz force density on the charges; in particular $\nabla_\mu T^{\mu\nu} = 0$ wherever $J = 0$.

In an inertial frame of Minkowski space with $F_{i0} = E_i$ and $F_{ij} = \epsilon_{ijk} B_k$ ($i, j, k \in \{1, 2, 3\}$, $\epsilon_{123} = 1$) the components are $T^{00} = \tfrac12(|\mathbf E|^2 + |\mathbf B|^2)$ and $T^{0i} = (\mathbf E \times \mathbf B)^i$, the energy density and the Poynting vector.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Is Future Causal](../lorentzian-geometry-and-causal-structure/is-future-causal.md)

## Proof depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Is Future Causal](../lorentzian-geometry-and-causal-structure/is-future-causal.md)

## Related topics

- [Electromagnetic stress–energy tensor and Lorentz force in spacetime algebra](../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/spacetime-and-conformal-geometric-algebra/sta-electromagnetic-stress-energy-and-lorentz-force.md) (flat-space case).

## Sources

- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press, 1973, Chapter 3 and §4.3 (not read; unverified).
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984, Chapters 4 and 9 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §19.5 and §19.8 (not read; unverified).
