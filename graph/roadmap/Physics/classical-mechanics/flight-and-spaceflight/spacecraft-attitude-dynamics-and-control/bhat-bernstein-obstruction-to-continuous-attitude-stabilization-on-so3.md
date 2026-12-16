# Bhat–Bernstein obstruction to global continuous attitude stabilization on SO(3)

Because $\mathrm{SO}(3)$ is compact and non-contractible ($\pi_1(\mathrm{SO}(3)) \cong \mathbb{Z}/2\mathbb{Z}$), no continuous time-invariant state feedback $\tau(R, \omega)$ can globally asymptotically stabilize any desired spacecraft attitude $(R_d, 0)$ on $\mathrm{SO}(3) \times \mathbb{R}^3$.

Consider a rigid spacecraft with inertia tensor $I \succ 0$ whose kinematics and rotational dynamics evolve on the state space $T\mathrm{SO}(3) \cong \mathrm{SO}(3) \times \mathbb{R}^3$:

$$
\dot R = R[\omega]_\times, \qquad I\dot\omega + \omega \times (I\omega) = \tau(R, \omega).
$$

**Theorem (Bhat–Bernstein attitude stabilization obstruction).** Let $(R_d, 0) \in \mathrm{SO}(3) \times \mathbb{R}^3$ be any target attitude at rest.
1. **Kinematic and dynamic obstruction.** Neither a continuous angular-velocity feedback $\omega = k(R)$ on $\mathrm{SO}(3)$ nor a continuous torque feedback $\tau = u(R, \omega)$ on $\mathrm{SO}(3) \times \mathbb{R}^3$ (yielding unique forward-complete solutions) can render $(R_d, 0)$ globally asymptotically stable.
2. **Dense almost-global limit.** Any continuous attitude-stabilizing feedback on $\mathrm{SO}(3) \times \mathbb{R}^3$ must leave a nonempty invariant complement outside the domain of attraction of $(R_d, 0)$; at best, continuous feedback achieves **almost-global asymptotic stability**, where the complement of the basin of attraction has zero Lebesgue measure (typically the stable manifolds of additional undesired equilibria at $\pi$-radian rotations).

**Proof.** The rotation group $\mathrm{SO}(3)$ is a compact, connected, boundaryless 3-manifold diffeomorphic to real projective space $\mathbb{R}P^3$, with nontrivial fundamental group $\pi_1(\mathrm{SO}(3)) \cong \mathbb{Z}/2\mathbb{Z}$ arising from the two-to-one universal covering map $S^3 \to \mathrm{SO}(3)$ sending antipodal unit quaternions $\pm q$ to the same rotation matrix. Therefore $\mathrm{SO}(3)$ is not contractible. The tangent bundle $T\mathrm{SO}(3) \cong \mathrm{SO}(3) \times \mathbb{R}^3$ deformation retracts onto $\mathrm{SO}(3) \times \{0\} \cong \mathrm{SO}(3)$ via $(R, \omega, s) \mapsto (R, (1-s)\omega)$, so $\mathrm{SO}(3) \times \mathbb{R}^3$ is also non-contractible. Applying the Bhat–Bernstein topological obstruction theorem to both $\mathrm{SO}(3)$ and $\mathrm{SO}(3) \times \mathbb{R}^3$ proves that the domain of attraction of $(R_d, 0)$ cannot equal the whole state space. Moreover, any smooth Morse potential function on $\mathrm{SO}(3)$ (such as $\Psi(R) = \frac{1}{2}\operatorname{tr}(K(I_3 - R_d^\top R))$ with distinct positive eigenvalues of $K$) has at least four critical points by Lusternik–Schnirelmann / Morse theory on $\mathbb{R}P^3$, producing additional equilibria whose stable manifolds lie outside $\mathcal{A}(R_d, 0)$.

## Depends on

- [The angular momentum balance law is equivalent to Euler's equations](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)
- [Unit quaternions to SO(3)](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/unitary-hom-special-orthogonal-group.md)
- [Rot Matrix one eq rot Matrix neg one](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix-one-eq-rot-matrix-neg-one.md)
- [Topological obstruction to global continuous stabilization on non-contractible manifolds](topological-obstruction-to-global-continuous-stabilization-on-manifolds.md)

## Proof depends on

- [Unit quaternions to SO(3)](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/unitary-hom-special-orthogonal-group.md)
- [Rot Matrix one eq rot Matrix neg one](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix-one-eq-rot-matrix-neg-one.md)
- [Topological obstruction to global continuous stabilization on non-contractible manifolds](topological-obstruction-to-global-continuous-stabilization-on-manifolds.md)

## Background

- [Topological complexity of spheres, tori, and SO(3)](../../../../ComputerScience/heuristic-search-and-planning/robot-motion-planning/topological-complexity-and-cspace-topology/topological-complexity-of-spheres-tori-and-so3.md): topological complexity of SO(3) equals 4, reinforcing the impossibility of a single continuous global navigation rule

## Sources

- S. P. Bhat and D. S. Bernstein, *A topological obstruction to continuous global stabilization of rotational motion and the unwinding phenomenon*, Systems & Control Letters 39(1) (2000), 63–70, [doi:10.1016/S0167-6911(99)00090-0](https://doi.org/10.1016/S0167-6911(99)00090-0), Proposition 1 and Theorem 2.
- N. A. Chaturvedi, A. K. Sanyal, and N. H. McClamroch, *Rigid-body attitude control*, IEEE Control Systems Magazine 31(3) (2011), 30–51, [doi:10.1109/MCS.2011.940459](https://doi.org/10.1109/MCS.2011.940459), Section 'Topological Obstruction' (pp. 35–38).
