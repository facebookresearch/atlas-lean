# Maxwell stress–energy tensor and the dominant energy condition

**Theorem.** On a four-dimensional Lorentzian manifold the Maxwell tensor $T^{\mu\nu} = F^{\mu\alpha}F^{\nu}{}_{\alpha} - \tfrac14 g^{\mu\nu}F_{\alpha\beta}F^{\alpha\beta}$ of any two-form $F$ is symmetric and traceless and obeys the dominant energy condition; on solutions of Maxwell's equations with current $J$, $\nabla_\mu T^{\mu\nu} = -F^{\nu\alpha}J_\alpha$.

Setting. $(M, g)$ is a smooth time-oriented Lorentzian manifold of dimension $4$ and signature $(-, +, +, +)$ with Levi-Civita connection $\nabla$ ([Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)); units are Heaviside–Lorentz with $c = \varepsilon_0 = \mu_0 = 1$. $F$ is a smooth real two-form on $M$, indices are moved with $g$, and

$$
T^{\mu\nu} = F^{\mu\alpha} F^{\nu}{}_{\alpha} - \frac14 g^{\mu\nu} F_{\alpha\beta} F^{\alpha\beta} .
$$

1. (Algebraic properties, pointwise, for every two-form $F$.) $T^{\mu\nu} = T^{\nu\mu}$ and $g_{\mu\nu} T^{\mu\nu} = 0$. In dimension $n$ the same formula has trace $(1 - n/4) F_{\alpha\beta}F^{\alpha\beta}$, so tracelessness is special to $n = 4$.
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

## Remarks

Part 4 uses $\nabla_\mu (F^{\mu\alpha}F^{\nu}{}_{\alpha}) = -J^\alpha F^{\nu}{}_{\alpha} + F^{\mu\alpha}\nabla_\mu F^{\nu}{}_{\alpha}$ and the identity $F^{\mu\alpha}\nabla_\mu F^{\nu}{}_{\alpha} = \tfrac14 \nabla^\nu (F_{\alpha\beta}F^{\alpha\beta})$, which follows from $dF = 0$. The same tensor in the language of spacetime algebra, on flat space, is [the electromagnetic stress–energy tensor in spacetime algebra](../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/spacetime-and-conformal-geometric-algebra/sta-electromagnetic-stress-energy-and-lorentz-force.md); its energy balance in three-vector form is [Poynting's theorem](../../fields-electromagnetism/electrodynamics/poynting-theorem.md). Penrose's §19.8 discusses gravitational field energy, for which there is no local tensor analogous to $T^{\mu\nu}$.

## Sources

- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press, 1973. https://doi.org/10.1017/CBO9780511524646, Chapter 3 (the electromagnetic field as a matter field and its energy–momentum tensor) and §4.3 (energy conditions, including the dominant energy condition).
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. https://doi.org/10.7208/chicago/9780226870373.001.0001, Chapter 4 (Maxwell's equations and the electromagnetic stress–energy tensor in curved spacetime) and Chapter 9 (energy conditions).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §19.5 (the energy–momentum tensor) and §19.8 (gravitational field energy).
