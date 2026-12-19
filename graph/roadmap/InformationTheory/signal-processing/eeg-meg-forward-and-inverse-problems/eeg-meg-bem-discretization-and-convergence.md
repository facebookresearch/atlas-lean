# Symmetric Galerkin boundary-element convergence for EEG/MEG

The symmetric Galerkin boundary-element formulation of the piecewise-homogeneous EEG forward problem on smooth nested head interfaces is well-posed after constant-potential deflation and achieves quasi-optimal energy-norm convergence in $H^{1/2} \times H^{-1/2}$.

**Theorem (Kybic et al. 2005; Steinbach 2008).** Let $\Omega = \bigcup_{l=1}^L \Omega_l \subset \mathbb{R}^3$ be a bounded piecewise-homogeneous conductor with smooth nested interfaces $\Gamma = \bigcup_{j=1}^L S_j$ separating constant conductivities $\sigma_l > 0$ ($\sigma_{L+1} = 0$ outside $\Omega$). In the symmetric single- and double-layer boundary integral formulation on the exact surface $\Gamma$, pose the coupled system for interface potentials and normal currents $(V, p) \in \dot{H}^{1/2}(\Gamma) \times H^{-1/2}(\Gamma)$ (deflating the one-dimensional constant-potential kernel of the double-layer operator). Let $X_h \times Y_h \subset \dot{H}^{1/2}(\Gamma) \times H^{-1/2}(\Gamma)$ be conforming boundary-element trial spaces (piecewise linear for $V$ and piecewise constant for $p$) with mesh diameter $h \downarrow 0$. Then the continuous symmetric BEM bilinear form is bounded and coercive (satisfies the inf–sup condition), each discrete Galerkin problem has a unique solution $(V_h, p_h) \in X_h \times Y_h$, and Céa's quasi-optimality bound holds:

$$
\|(V - V_h, p - p_h)\|_{H^{1/2}(\Gamma) \times H^{-1/2}(\Gamma)} \le C\,\inf_{(w_h, q_h) \in X_h \times Y_h} \|(V - w_h, p - q_h)\|_{H^{1/2}(\Gamma) \times H^{-1/2}(\Gamma)},
$$

with a mesh-independent constant $C > 0$, implying convergence of the interface potentials and exterior magnetic lead fields as $h \downarrow 0$.

## Depends on

- [Potential of a nested piecewise-homogeneous volume conductor](nested-piecewise-homogeneous-conductor-potential.md)
- [Geselowitz boundary integral equation for the EEG potential](geselowitz-electric-boundary-integral-equation.md)
- [Geselowitz formula for the magnetic field outside a piecewise-homogeneous conductor](geselowitz-magnetic-field-formula.md)
- [Discrete EEG/MEG lead-field gain matrix and linear observation model](discrete-lead-field-operator-and-gain-matrix.md)

## Proof depends on

- [Representation of a piecewise-harmonic function by its jumps across nested surfaces](piecewise-harmonic-representation-by-interface-jumps.md)
- [Potential of a nested piecewise-homogeneous volume conductor](nested-piecewise-homogeneous-conductor-potential.md)
- [Geselowitz formula for the magnetic field outside a piecewise-homogeneous conductor](geselowitz-magnetic-field-formula.md)
- [Discrete EEG/MEG lead-field gain matrix and linear observation model](discrete-lead-field-operator-and-gain-matrix.md)
- [Continuity of the single-layer potential and the jump of its normal derivative](single-layer-potential-continuity-and-normal-jump.md): the jump of the normal derivative of the single layer, used for the normal-current equations.
- The representation of the normal derivative of a piecewise-harmonic function by its jumps (Kybic et al. 2005, Section II, Theorem 1, and Appendix A, Theorem 3), which has no page of its own.

## Expansion

Decompose into four sub-results: (1) Fredholm compactness and spectral-radius bound for the multi-compartment double-layer operator showing its $1$-eigenspace is spanned by constant functions; (2) coercivity / inf–sup stability of the symmetric single-, double-, and hypersingular-layer BEM bilinear form on $\dot{H}^{1/2}(\Gamma) \times H^{-1/2}(\Gamma)$ (Steinbach 2008, Chapters 10–12; Kybic et al. 2005, Section III); (3) Céa's lemma quasi-optimality on exact interfaces, and separately a Strang-type variational crime estimate when smooth interfaces are approximated by flat triangles; (4) conditioning behavior under high brain-to-skull conductivity ratios and isolated-skull-approach (ISA) preconditioning (Hämäläinen–Sarvas 1989).

## Sources

- J. Kybic, M. Clerc, T. Abboud, O. Faugeras, R. Keriven and T. Papadopoulo, "A common formalism for the integral formulations of the forward EEG problem", *IEEE Transactions on Medical Imaging* 24(1) (2005), 12–28, Sections III–IV, [doi:10.1109/TMI.2004.837363](https://doi.org/10.1109/TMI.2004.837363).
- O. Steinbach, *Numerical Approximation Methods for Elliptic Boundary Value Problems: Finite and Boundary Elements*, Springer, 2008, Chapters 10–12 (symmetric Galerkin BEM coercivity and Céa quasi-optimality), [doi:10.1007/978-0-387-68805-3](https://doi.org/10.1007/978-0-387-68805-3).
- M. S. Hämäläinen and J. Sarvas, "Realistic conductivity geometry model of the human head for interpretation of neuromagnetic data", *IEEE Transactions on Biomedical Engineering* 36(2) (1989), 165–171 (isolated-skull preconditioning noted in Expansion), [doi:10.1109/10.16463](https://doi.org/10.1109/10.16463).
