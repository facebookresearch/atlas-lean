/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Order.LocalExtr
public import PhyslibExt.Chemistry.Symmetry.GroupRepresentations

/-! # Jahn–Teller symmetry-breaking theorem for nonlinear molecules -/

@[expose] public section

namespace WantedExt.Chemistry.PotentialEnergySurfaces

open Filter Topology Asymptotics Matrix Chemistry.Symmetry

/-- **Internal displacement.** A displacement $q\in(\mathbb R^3)^K$ of $K$ nuclei at the
configuration $R_0$, with masses $m$, is internal when it is orthogonal, for the Euclidean dot
product $\sum_i q_i\cdot w_i$ on $(\mathbb R^3)^K$, to every sum of a rigid translation and a
linearized rigid rotation about the centre of mass $\big(\sum_i m_i\big)^{-1}\sum_i m_iR_{0,i}$.

Source: derived here; the condition picks, in each class of displacements modulo rigid motions,
the representative orthogonal to the rigid motions. -/
def IsInternalDisplacement {K : ℕ} (m : Fin K → ℝ) (R₀ q : Fin K → Fin 3 → ℝ) : Prop :=
  ∀ w ∈ translationSubspace K ⊔ rotationSubspace m R₀, ∑ i, q i ⬝ᵥ w i = 0

/-- **Jahn–Teller setting.** The hypotheses of the Jahn–Teller theorem on the following data:
$K$ nuclei with species labels $Z_i\in\mathbb N$, masses $m_i$ and reference positions
$R_{0,i}\in\mathbb R^3$; a group $G$ with a homomorphism $R$ to the orthogonal group $O(3)$ and a
homomorphism $\pi$ to the permutations of the nuclei; a real Hilbert space $\mathcal H$ with a
homomorphism $U$ from $G$ to its linear isometric automorphisms; an electronic Hamiltonian
$H_e(R_c)$, a bounded operator on $\mathcal H$ for each configuration $R_c\in(\mathbb R^3)^K$; a
linear map $V$ from displacements to bounded operators; reals $E_0$ and $\varepsilon$; and a
subspace $W\subseteq\mathcal H$. The hypotheses are:

* nuclei: every $m_i>0$; identical species have equal masses; the positions $R_{0,i}$ are
  distinct and not all on one line;
* point group: $R$ is injective; $\pi$ preserves species; with $c$ the centre of mass of $R_0$,
  $R(g)(R_{0,i}-c)=R_{0,\pi(g)i}-c$ for all $g,i$; and every pair of an orthogonal matrix $Q$ and a
  species-preserving permutation $\sigma$ with $Q(R_{0,i}-c)=R_{0,\sigma(i)}-c$ for all $i$ is
  $(R(g),\pi(g))$ for some $g\in G$;
* electronic Hamiltonian: every $H_e(R_c)$ is self-adjoint, and
  $H_e(R_0+D_gu)\,U(g)=U(g)\,H_e(R_0+u)$ for all $g$ and displacements $u$, where
  $(D_gu)_i=R(g)\,u_{\pi(g)^{-1}i}$ is the Cartesian displacement representation; for every
  displacement $q$ the map $t\mapsto H_e(R_0+tq)$ is real-analytic at $t=0$ with derivative $V(q)$
  there;
* degenerate level: $\varepsilon>0$, the spectrum of $H_e(R_0)$ meets the closed window
  $[E_0-\varepsilon,E_0+\varepsilon]$ exactly in $\{E_0\}$, $W$ is the eigenspace of $H_e(R_0)$
  for $E_0$, of finite dimension at least $2$, and $W$ has no subspaces invariant under every
  $U(g)$ other than $\{0\}$ and $W$.

Source: H. A. Jahn and E. Teller, *Stability of polyatomic molecules in degenerate electronic
states - I—Orbital degeneracy*, Proceedings of the Royal Society of London. Series A 161 (1937)
(abstract, p. 220), which restricts to orbital degeneracy, not arising from the spin, and treats
each type of symmetry of the nuclear configuration in turn,
<https://doi.org/10.1098/rspa.1937.0142>. -/
structure IsJahnTellerSetting {K : ℕ} {G : Type*} [Group G] {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (R : G →* Matrix.orthogonalGroup (Fin 3) ℝ) (π : G →* Equiv.Perm (Fin K)) (Z : Fin K → ℕ)
    (m : Fin K → ℝ) (R₀ : Fin K → Fin 3 → ℝ) (U : G →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (He : (Fin K → Fin 3 → ℝ) → (ℋ →L[ℝ] ℋ)) (Vc : (Fin K → Fin 3 → ℝ) →ₗ[ℝ] (ℋ →L[ℝ] ℋ))
    (E₀ ε : ℝ) (W : Submodule ℝ ℋ) : Prop where
  mass_pos : ∀ i, 0 < m i
  mass_species : ∀ i j, Z i = Z j → m i = m j
  positions_injective : Function.Injective R₀
  not_collinear : ¬ Collinear ℝ (Set.range R₀)
  faithful : Function.Injective R
  perm_species : ∀ g i, Z (π g i) = Z i
  compat : ∀ g i, (R g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (R₀ i - centreOfMass m R₀) =
    R₀ (π g i) - centreOfMass m R₀
  full : ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (σ : Equiv.Perm (Fin K)),
    (∀ i, Z (σ i) = Z i) →
    (∀ i, (Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (R₀ i - centreOfMass m R₀) =
      R₀ (σ i) - centreOfMass m R₀) →
    ∃ g, R g = Q ∧ π g = σ
  selfAdjoint : ∀ Rc, IsSelfAdjoint (He Rc)
  equivariant : ∀ (g : G) (u : Fin K → Fin 3 → ℝ) (ψ : ℋ),
    He (R₀ + displacementRepresentation R π g u) (U g ψ) = U g (He (R₀ + u) ψ)
  analytic : ∀ q, AnalyticAt ℝ (fun t : ℝ => He (R₀ + t • q)) 0
  hasDerivAt : ∀ q, HasDerivAt (fun t : ℝ => He (R₀ + t • q)) (Vc q) 0
  ε_pos : 0 < ε
  isolated : spectrum ℝ (He R₀) ∩ Set.Icc (E₀ - ε) (E₀ + ε) = {E₀}
  W_eq : W = Module.End.eigenspace (He R₀ : ℋ →ₗ[ℝ] ℋ) E₀
  W_finiteDimensional : FiniteDimensional ℝ W
  two_le_finrank : 2 ≤ Module.finrank ℝ W
  irreducible : ∀ W' : Submodule ℝ ℋ, W' ≤ W → (∀ g, ∀ w ∈ W', U g w ∈ W') →
    W' = ⊥ ∨ W' = W

/-- **Jahn–Teller theorem, linear coupling.** As stated by Jahn and Teller (1937, body of the
article), the target statement to prove here: in a Jahn–Teller setting, let $\Gamma_{\mathrm{int}}$
be the representation of $G$ on the internal mode space $Q$, the displacements modulo rigid
translations and linearized rigid rotations, induced by the Cartesian displacement representation.
Then:

* the matrix elements $\langle V(q)w,w'\rangle$ with $w,w'\in W$ are invariant,
  $\langle V(D_gu)\,U(g)w,\,U(g)w'\rangle=\langle V(u)w,w'\rangle$ for all $g$ and all
  displacements $u$;
* every bounded operator $T$ on $\mathcal H$ that maps $W$ into $W$, is symmetric on $W$
  ($\langle Tw,w'\rangle=\langle w,Tw'\rangle$ for $w,w'\in W$) and commutes on $W$ with every
  $U(g)$ is a real multiple of the identity on $W$;
* for an internal displacement $q$ whose class in $Q$ is fixed by every $\Gamma_{\mathrm{int}}(g)$,
  there is $c\in\mathbb R$ with $\langle V(q)w,w'\rangle=c\,\langle w,w'\rangle$ for all
  $w,w'\in W$;
* for an internal displacement $q$ whose class $[q]$ satisfies
  $\sum_{g\in G}\Gamma_{\mathrm{int}}(g)[q]=0$, $\sum_i\langle V(q)b_i,b_i\rangle=0$ for every
  orthonormal basis $(b_i)$ of $W$.

Source: H. A. Jahn and E. Teller, *Stability of polyatomic molecules in degenerate electronic
states - I—Orbital degeneracy*, Proceedings of the Royal Society of London. Series A 161 (1937)
(abstract, p. 220), <https://doi.org/10.1098/rspa.1937.0142>; the invariance of the coupling,
Schur's lemma and the scalar and traceless conclusions are credited to the body of the same
article (not read; unverified). -/
public theorem_wanted jahnTeller_linear_coupling {K : ℕ} {G : Type*} [Group G] [Fintype G]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (R : G →* Matrix.orthogonalGroup (Fin 3) ℝ) (π : G →* Equiv.Perm (Fin K)) (Z : Fin K → ℕ)
    (m : Fin K → ℝ) (R₀ : Fin K → Fin 3 → ℝ) (U : G →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (He : (Fin K → Fin 3 → ℝ) → (ℋ →L[ℝ] ℋ)) (Vc : (Fin K → Fin 3 → ℝ) →ₗ[ℝ] (ℋ →L[ℝ] ℋ))
    (E₀ ε : ℝ) (W : Submodule ℝ ℋ) (hD : IsJahnTellerSetting R π Z m R₀ U He Vc E₀ ε W) :
    let ρ := internalModeRepresentation R π m R₀ hD.compat
    (∀ (g : G) (u : Fin K → Fin 3 → ℝ), ∀ w ∈ W, ∀ w' ∈ W,
      inner ℝ (Vc (displacementRepresentation R π g u) (U g w)) (U g w') =
        inner ℝ (Vc u w) w') ∧
    (∀ T : ℋ →L[ℝ] ℋ, (∀ w ∈ W, T w ∈ W) →
      (∀ w ∈ W, ∀ w' ∈ W, inner ℝ (T w) w' = inner ℝ w (T w')) →
      (∀ g : G, ∀ w ∈ W, T (U g w) = U g (T w)) →
      ∃ c : ℝ, ∀ w ∈ W, T w = c • w) ∧
    (∀ q : Fin K → Fin 3 → ℝ, IsInternalDisplacement m R₀ q →
      (∀ g : G, ρ g (Submodule.Quotient.mk q) = Submodule.Quotient.mk q) →
      ∃ c : ℝ, ∀ w ∈ W, ∀ w' ∈ W, inner ℝ (Vc q w) w' = c * inner ℝ w w') ∧
    ∀ q : Fin K → Fin 3 → ℝ, IsInternalDisplacement m R₀ q →
      ∑ g, ρ g (Submodule.Quotient.mk q) = 0 →
      ∀ b : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W,
        ∑ i, inner ℝ (Vc q (b i : ℋ)) (b i : ℋ) = 0

/-- **Jahn–Teller theorem, symmetry allows the coupling.** As stated by Jahn and Teller (1937, body
of the article), the target statement to prove here: in every Jahn–Teller setting, with
$\Gamma_{\mathrm{int}}$ the representation of $G$ on the internal mode space $Q$, there is a linear
map $\Phi$ from $Q$ to linear operators on $\mathcal H$ such that each $\Phi(x)$ maps $W$ into $W$,
is symmetric on $W$ and has trace $\sum_i\langle\Phi(x)b_i,b_i\rangle=0$ in every orthonormal basis
$(b_i)$ of $W$; $\Phi$ is equivariant on $W$,
$\Phi(\Gamma_{\mathrm{int}}(g)x)\,U(g)w=U(g)\,\Phi(x)w$ for $w\in W$; and $\Phi(x)w\ne0$ for some
$w\in W$ and some $x\in Q$ with $\sum_{g\in G}\Gamma_{\mathrm{int}}(g)x=0$.

Source: H. A. Jahn and E. Teller, *Stability of polyatomic molecules in degenerate electronic
states - I—Orbital degeneracy*, Proceedings of the Royal Society of London. Series A 161 (1937)
(abstract, p. 220), which announces the case-by-case treatment of the symmetry types,
<https://doi.org/10.1098/rspa.1937.0142>; the existence of the coupling for every point group and
degenerate representation is credited to the body of the same article (not read; unverified). -/
public theorem_wanted jahnTeller_symmetry_allows_coupling {K : ℕ} {G : Type*} [Group G]
    [Fintype G] {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (R : G →* Matrix.orthogonalGroup (Fin 3) ℝ) (π : G →* Equiv.Perm (Fin K)) (Z : Fin K → ℕ)
    (m : Fin K → ℝ) (R₀ : Fin K → Fin 3 → ℝ) (U : G →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (He : (Fin K → Fin 3 → ℝ) → (ℋ →L[ℝ] ℋ)) (Vc : (Fin K → Fin 3 → ℝ) →ₗ[ℝ] (ℋ →L[ℝ] ℋ))
    (E₀ ε : ℝ) (W : Submodule ℝ ℋ) (hD : IsJahnTellerSetting R π Z m R₀ U He Vc E₀ ε W) :
    let ρ := internalModeRepresentation R π m R₀ hD.compat
    ∃ Φ : InternalModeSpace m R₀ →ₗ[ℝ] (ℋ →ₗ[ℝ] ℋ),
      (∀ x, ∀ w ∈ W, Φ x w ∈ W) ∧
      (∀ x, ∀ w ∈ W, ∀ w' ∈ W, inner ℝ (Φ x w) w' = inner ℝ w (Φ x w')) ∧
      (∀ x, ∀ b : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W,
        ∑ i, inner ℝ (Φ x (b i : ℋ)) (b i : ℋ) = 0) ∧
      (∀ (g : G) x, ∀ w ∈ W, Φ (ρ g x) (U g w) = U g (Φ x w)) ∧
      ∃ x, ∑ g, ρ g x = 0 ∧ ∃ w ∈ W, Φ x w ≠ 0

/-- **Jahn–Teller theorem, instability.** As stated by Jahn and Teller (1937, abstract p. 220 and
body of the article), the target statement to prove here: in a Jahn–Teller setting, let $q$ be an
internal displacement whose class $[q]$ in the internal mode space satisfies
$\sum_{g\in G}\Gamma_{\mathrm{int}}(g)[q]=0$, and suppose $\langle V(q)w,w'\rangle\ne0$ for some
$w,w'\in W$. Let $E_-(R_c)$ be the infimum of the spectrum of $H_e(R_c)$ in the open window
$(E_0-\varepsilon,E_0+\varepsilon)$ (with the convention that the infimum of the empty set is $0$),
and let $\mu_{\min}(q)$ and $\mu_{\max}(q)$ be the infimum and the supremum of
$\langle V(q)w,w\rangle$ over unit vectors $w\in W$. Then $\mu_{\min}(q)<0<\mu_{\max}(q)$;
$E_-(R_0+tq)=E_0+t\,\mu_{\min}(q)+o(t)$ as $t\to0^+$ and $E_-(R_0+tq)=E_0+t\,\mu_{\max}(q)+o(t)$ as
$t\to0^-$; $E_-(R_0)=E_0$; $R_0$ is not a local minimum of $E_-$ on $(\mathbb R^3)^K$;
$t\mapsto E_-(R_0+tq)$ is not differentiable at $0$; and for some $\delta>0$, $E_-(R_0+tq)<E_0$ and
$E_-(R_0-tq)<E_0$ for $0<t<\delta$.

Source: H. A. Jahn and E. Teller, *Stability of polyatomic molecules in degenerate electronic
states - I—Orbital degeneracy*, Proceedings of the Royal Society of London. Series A 161 (1937)
(abstract, p. 220), which states that a nonlinear polyatomic molecule in an orbitally degenerate
electronic state has no stable equilibrium configuration,
<https://doi.org/10.1098/rspa.1937.0142>; the one-sided expansions of the lowest sheet are
credited to the body of the same article (not read; unverified). -/
public theorem_wanted jahnTeller_instability {K : ℕ} {G : Type*} [Group G] [Fintype G]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (R : G →* Matrix.orthogonalGroup (Fin 3) ℝ) (π : G →* Equiv.Perm (Fin K)) (Z : Fin K → ℕ)
    (m : Fin K → ℝ) (R₀ : Fin K → Fin 3 → ℝ) (U : G →* (ℋ ≃ₗᵢ[ℝ] ℋ))
    (He : (Fin K → Fin 3 → ℝ) → (ℋ →L[ℝ] ℋ)) (Vc : (Fin K → Fin 3 → ℝ) →ₗ[ℝ] (ℋ →L[ℝ] ℋ))
    (E₀ ε : ℝ) (W : Submodule ℝ ℋ) (hD : IsJahnTellerSetting R π Z m R₀ U He Vc E₀ ε W)
    (q : Fin K → Fin 3 → ℝ) (hq : IsInternalDisplacement m R₀ q) :
    let ρ := internalModeRepresentation R π m R₀ hD.compat
    let lowestSheet : (Fin K → Fin 3 → ℝ) → ℝ := fun Rc =>
      sInf (spectrum ℝ (He Rc) ∩ Set.Ioo (E₀ - ε) (E₀ + ε))
    let μmin : ℝ := sInf ((fun w => inner ℝ (Vc q w) w) '' {w | w ∈ W ∧ ‖w‖ = 1})
    let μmax : ℝ := sSup ((fun w => inner ℝ (Vc q w) w) '' {w | w ∈ W ∧ ‖w‖ = 1})
    ∑ g, ρ g (Submodule.Quotient.mk q) = 0 →
    (∃ w ∈ W, ∃ w' ∈ W, inner ℝ (Vc q w) w' ≠ 0) →
    μmin < 0 ∧ 0 < μmax ∧
    (fun t : ℝ => lowestSheet (R₀ + t • q) - (E₀ + t * μmin)) =o[𝓝[>] 0] (fun t : ℝ => t) ∧
    (fun t : ℝ => lowestSheet (R₀ + t • q) - (E₀ + t * μmax)) =o[𝓝[<] 0] (fun t : ℝ => t) ∧
    lowestSheet R₀ = E₀ ∧
    ¬ IsLocalMin lowestSheet R₀ ∧
    ¬ DifferentiableAt ℝ (fun t : ℝ => lowestSheet (R₀ + t • q)) 0 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      lowestSheet (R₀ + t • q) < E₀ ∧ lowestSheet (R₀ - t • q) < E₀

end WantedExt.Chemistry.PotentialEnergySurfaces
