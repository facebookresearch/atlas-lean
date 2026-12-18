# Six commuting first integrals for a central two-body interaction

Consider two positive masses interacting in $\mathbb R^3$ through a smooth function $U$ of their positive separation. Write $P$ for the total momentum, $q=x_1-x_2\ne0$ for the relative displacement, $p=\mu\dot q$ for its conjugate momentum with reduced mass $\mu=m_1m_2/(m_1+m_2)$, and $\ell=q\times p$. Fix a third coordinate axis. A full set of six first integrals in involution is

$$P_1,\quad P_2,\quad P_3,\quad h=\frac{|p|^2}{2\mu}+U(|q|),\quad |\ell|^2,\quad \ell_3.$$

Each first integral is constant along solutions. All pairwise Poisson brackets vanish on the collision-free phase space, and the six differentials are independent on an open dense subset of it. This is complete integrability for the six degrees of freedom, not pointwise independence at every state: for example $d|\ell|^2=0$ when $\ell=0$.

## Depends on

- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/poisson-bracket.md)
- [Separation of the central two-body Hamiltonian](separation-of-the-two-body-hamiltonian.md)
- [Hamiltonian Vector Field](../hamiltonian-vector-field.md)
- [Liouville integrable system on a subset of $\mathbb{R}^{2n}$](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/is-liouville-integrable.md)
- [Cross](../../../../LinearAlgebra/multilinear-algebra/multilinear-and-alternating-maps/cross-products-and-scalar-triple-products/cross.md)

## Proof depends on

- [Separation of the central two-body Hamiltonian](separation-of-the-two-body-hamiltonian.md): the three components of $P$ are constant; $h$ is the energy of the autonomous relative motion.
- [Noether's theorem for point symmetries of a mechanical Lagrangian](../../particles-and-oscillations/noether-symmetries-and-conservation/noether-point-symmetry-charge.md): apply the rotation symmetry to the relative Lagrangian on $q\ne0$. Its charge for an infinitesimal rotation with axis $a$ is $p\cdot(a\times q)=a\cdot\ell$, so the components of $\ell$ are conserved.
- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/poisson-bracket.md): the $P_i$ have zero brackets with one another and with all relative observables. The brackets of angular-momentum components are alternating with cyclic components on the right up to the common bracket sign, so the product rule gives $\{|\ell|^2,\ell_3\}=0$. Rotation invariance gives zero brackets with $h$.
- [Inner cross cross](../../../../LinearAlgebra/multilinear-algebra/multilinear-and-alternating-maps/cross-products-and-scalar-triple-products/inner-cross-cross.md): Lagrange’s identity gives $|\ell|^2=|q|^2|p|^2-(q\cdot p)^2$, used when checking the rank of the three relative integrals; the independent center-momentum coordinates supply the remaining three differentials.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=258), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §8.5, Theorem 8.12, (8.88)–(8.90), p. 248, following the reduction (8.82)–(8.87), p. 247; the definition of complete integrability is in §8.4, p. 245. Pinned Physlib proves the relative-subsystem brackets of [squared angular momentum and its axial component](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/CentralForce/AngularMomentum.lean#L204 "ClassicalMechanics.CentralForce.poissonBracket_angularMomentumSq_angularMomentumZ"), [squared angular momentum and energy](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/CentralForce/AngularMomentum.lean#L260 "ClassicalMechanics.CentralForce.poissonBracket_angularMomentumSq_hamiltonian"), and [axial angular momentum and energy](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/CentralForce/AngularMomentum.lean#L268 "ClassicalMechanics.CentralForce.poissonBracket_angularMomentumZ_hamiltonian"). Physlib also proves [independence of the three relative integrals](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/CentralForce/LiouvilleIntegrable.lean#L167-L174) and [Liouville integrability of the relative subsystem on an open dense domain](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/CentralForce/LiouvilleIntegrable.lean#L182-L198). These results do not include the three free center-of-mass momenta.
