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

- [Single and double layers of harmonic boundary data](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/single-and-double-layers-of-harmonic-data.md)
- [Inf-sup condition](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/banach-ne-as-babu-ka-theorem/is-inf-sup.md)
- [Solution of a coercive variational problem](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/variational-solution.md)
- [Galerkin solution](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/galerkin-solution.md)

## Proof depends on

- [Representation of a piecewise-harmonic function by its jumps across nested surfaces](piecewise-harmonic-representation-by-interface-jumps.md)
- [Potential of a nested piecewise-homogeneous volume conductor](nested-piecewise-homogeneous-conductor-potential.md)
- [Geselowitz formula for the magnetic field outside a piecewise-homogeneous conductor](geselowitz-magnetic-field-formula.md)
- [Discrete EEG/MEG lead-field gain matrix and linear observation model](discrete-lead-field-operator-and-gain-matrix.md)
- [Continuity of the single-layer potential and the jump of its normal derivative](single-layer-potential-continuity-and-normal-jump.md): the jump of the normal derivative of the single layer, used for the normal-current equations.
- The representation of the normal derivative of a piecewise-harmonic function by its jumps (Kybic et al. 2005, Section II, Theorem 1, and Appendix A, Theorem 3), which has no page of its own.

- [Existence and uniqueness of the quasistatic EEG potential up to reference](eeg-poisson-uniqueness-up-to-reference.md)
- [Sobolev trace theorem on bounded C¹ domains](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md)
- [Divergence theorem on a bounded domain in ℝ³ with C¹ boundary](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/divergence-theorem-on-a-bounded-domain-with-c1-boundary.md)
- [Variational solution satisfies the variational equation](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/variational-solution-spec.md)
- [Variational solution is the unique solution](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/variational-solution-eq-of-forall.md)
- [Stability bound for the variational solution](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/norm-variational-solution-le.md)
- [Finite-dimensional subspaces are complete](../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [Galerkin solution satisfies the Galerkin equations](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/galerkin-solution-spec.md)
- [Galerkin solution is the unique solution of the Galerkin equations](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/galerkin-solution-eq-of-forall.md)
- [Céa's lemma, infimum form](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/norm-sub-galerkin-solution-le-i-inf.md)

## Expansion

- The surface trace and dual spaces, the zero outer normal current condition and equivalence of the coupled boundary equations with the volume problem.
- The normalized multi-compartment double-layer operator: compactness for the [Fredholm alternative](../../../Analysis/operator-theory/compact-and-fredholm/riesz-schauder-theory/fredholm-alternative.md), a spectral-radius bound and identification of the $1$-eigenspace with the constants.
- Boundedness of the load and of the single-, double- and hypersingular-layer form, and coercivity after deflation (Steinbach 2008, Chapters 10–12; Kybic et al. 2005, Section III).
- Vanishing best-approximation error in both trace norms on the exact interfaces, including the mesh regularity requirements, and continuity of the exterior magnetic lead fields in the potential trace.

Separate extensions: a variational crime estimate for flat triangles, including a lift to the exact interfaces and the coercivity and consistency bounds for [Strang's first lemma](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/strang-s-lemma/strang-first-lemma-i-inf.md); conditioning at high brain-to-skull conductivity ratios with and without isolated-skull-approach (ISA) preconditioning (Hämäläinen–Sarvas 1989).

## Sources

- J. Kybic, M. Clerc, T. Abboud, O. Faugeras, R. Keriven and T. Papadopoulo, "A common formalism for the integral formulations of the forward EEG problem", *IEEE Transactions on Medical Imaging* 24(1) (2005), 12–28, Sections III–IV, [doi:10.1109/TMI.2004.837363](https://doi.org/10.1109/TMI.2004.837363).
- O. Steinbach, *Numerical Approximation Methods for Elliptic Boundary Value Problems: Finite and Boundary Elements*, Springer, 2008, Chapters 10–12 (symmetric Galerkin BEM coercivity and Céa quasi-optimality), [doi:10.1007/978-0-387-68805-3](https://doi.org/10.1007/978-0-387-68805-3).
- M. S. Hämäläinen and J. Sarvas, "Realistic conductivity geometry model of the human head for interpretation of neuromagnetic data", *IEEE Transactions on Biomedical Engineering* 36(2) (1989), 165–171 (isolated-skull preconditioning noted in Expansion), [doi:10.1109/10.16463](https://doi.org/10.1109/10.16463).
