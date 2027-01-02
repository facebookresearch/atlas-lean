/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.BidomainModel
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import MathlibExt.Analysis.PDE.DivergenceFormUniqueness

/-!
# Monodomain reduction under equal anisotropy ratio

When the extracellular conductivity of the bidomain model of cardiac tissue
(`Domains.Biology.Physiology.BidomainModel`) is a constant positive multiple `M_e = λ M_i` of the
intracellular one, the transmembrane potential `v = ui - ue` solves a single reaction–diffusion
equation, the monodomain equation, whose conductivity is the harmonic mean
`(M_i⁻¹ + M_e⁻¹)⁻¹ = λ / (1 + λ) M_i`. The theorem `monodomain_reduction` proves this under
homogeneous Neumann and under homogeneous Dirichlet conditions, pointwise for classical solutions,
and almost everywhere and in the weak sense for weak solutions.

## Main definitions

Write `Q_T = (0,T) × Ω`.

* `IsOuterUnitNormal`: `Ω` has a `C²` boundary and `η` is its outer unit normal.
* `effectiveConductivity`: the harmonic mean `(M_i⁻¹ + M_e⁻¹)⁻¹`.
* `IsClassicalBidomainSolution`, `IsClassicalMonodomainSolution`: the equations hold at every point
  of `Q_T`, where the derivatives they contain exist.
* `HasZeroNormalFlux`, `HasZeroBoundaryValues`: the homogeneous Neumann and Dirichlet conditions of
  classical solutions.
* `IsWeakBidomainSolution V U`, `IsWeakMonodomainSolution V U`: the weak formulation of
  `IsBidomainSolution`, without its pointwise boundary values, for slices in the space `V` and test
  functions supported in the set `U`. The Dirichlet condition is `V = H¹₀(Ω)`, `U = Ω`
  (`isBidomainSolution_iff`), and the Neumann condition is `V = H¹(Ω)`, `U = ℝ³`.

## References

* P. Colli Franzone, L. F. Pavarino and S. Scacchi, *Mathematical Cardiac Electrophysiology*,
  MS&A 13, Springer (2014), Chapter 2, https://doi.org/10.1007/978-3-319-04801-7
  (not read; unverified).
* J. Keener and J. Sneyd, *Mathematical Physiology II: Systems Physiology*, 2nd ed., Springer
  (2009), Chapter 12, https://doi.org/10.1007/978-0-387-79388-7 (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.Physiology.MonodomainReduction

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
open WantedExt.Biology.BidomainModelWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On MemH1On)
open MathlibExt.Analysis.PDE.DivergenceFormUniqueness

/-! ### Domains and conductivities -/

-- `Ω` has a `C²` boundary, near each of whose points it is `{ρ < 0}` for a local defining function
-- `ρ`, and `η = ∇ρ / |∇ρ|` is its outer unit normal.
def IsOuterUnitNormal (Ω : Set Space) (η : Space → Space) : Prop :=
  ∀ p ∈ frontier Ω, ∃ ρ : Space → ℝ,
    EuclideanGeometry.IsLocalDefiningFunction (frontier Ω) ρ p ∧
      (∀ᶠ x in 𝓝 p, x ∈ Ω ↔ ρ x < 0) ∧ η p = ‖gradient ρ p‖⁻¹ • gradient ρ p

-- The harmonic mean `(M₀⁻¹ + M₁⁻¹)⁻¹` of the two conductivities.
noncomputable def effectiveConductivity (M : Fin 2 → SpaceTime → Tensor) (z : SpaceTime) :
    Tensor :=
  ((M 0 z)⁻¹ + (M 1 z)⁻¹)⁻¹

/-! ### Classical solutions -/

-- `M ∇u` at time `t`, as a vector field on `ℝ³`.
noncomputable def flux (M : SpaceTime → Tensor) (u : Field) (t : ℝ) (x : Space) : Space :=
  tensorApply (M (t, x)) (gradient (fun y => u (t, y)) x)

-- `cm ∂_t v - σ div(M ∇u) + h(t,x,v) = Iapp` at every point of `Q_T`, where the derivatives of
-- `v(·,x)`, `u(t,·)` and `M ∇u(t,·)` exist.
def IsClassicalCurrentBalance (Ω : Set Space) (T cm σ : ℝ) (M : SpaceTime → Tensor)
    (h : SpaceTime → ℝ → ℝ) (Iapp u v : Field) : Prop :=
  ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s => v (s, x)) t ∧
    DifferentiableAt ℝ (fun y => u (t, y)) x ∧ DifferentiableAt ℝ (flux M u t) x ∧
    cm * deriv (fun s => v (s, x)) t -
      σ * ∑ l, fderiv ℝ (flux M u t) x (EuclideanSpace.single l 1) l + h (t, x) (v (t, x)) =
        Iapp (t, x)

-- The two bidomain equations at every point of `Q_T`, with `v = ui - ue` up to the boundary.
def IsClassicalBidomainSolution (Ω : Set Space) (T cm : ℝ) (M : Fin 2 → SpaceTime → Tensor)
    (h : SpaceTime → ℝ → ℝ) (Iapp ui ue v : Field) : Prop :=
  (∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω, v (t, x) = ui (t, x) - ue (t, x)) ∧
    IsClassicalCurrentBalance Ω T cm 1 (M 0) h Iapp ui v ∧
    IsClassicalCurrentBalance Ω T cm (-1) (M 1) h Iapp ue v

-- The monodomain equation `cm ∂_t v - div(M ∇v) + h(t,x,v) = Iapp` at every point of `Q_T`.
def IsClassicalMonodomainSolution (Ω : Set Space) (T cm : ℝ) (M : SpaceTime → Tensor)
    (h : SpaceTime → ℝ → ℝ) (Iapp v : Field) : Prop :=
  IsClassicalCurrentBalance Ω T cm 1 M h Iapp v v

-- `(M ∇u) · η = 0` on `(0,T) × ∂Ω`: at each time `u` is continuous on the closure of `Ω`, and
-- `M ∇u` extends continuously to the closure, with zero normal component on the boundary.
def HasZeroNormalFlux (Ω : Set Space) (T : ℝ) (η : Space → Space) (M : SpaceTime → Tensor)
    (u : Field) : Prop :=
  ∀ t ∈ Ioo 0 T, ContinuousOn (fun x => u (t, x)) (closure Ω) ∧
    ∃ J : Space → Space, ContinuousOn J (closure Ω) ∧ EqOn J (flux M u t) Ω ∧
      ∀ p ∈ frontier Ω, inner ℝ (J p) (η p) = 0

-- `u = 0` on `(0,T) × ∂Ω`, with `u` continuous on the closure of `Ω` at each time.
def HasZeroBoundaryValues (Ω : Set Space) (T : ℝ) (u : Field) : Prop :=
  ∀ t ∈ Ioo 0 T, ContinuousOn (fun x => u (t, x)) (closure Ω) ∧ ∀ p ∈ frontier Ω, u (t, p) = 0

/-! ### Weak solutions

Weak solutions depend on a space `V` of functions of `x`, which contains the slices of the
potentials, and on a set `U`, which contains the supports of the test functions `φ(x)`: `H¹₀(Ω)` and
`Ω` for Dirichlet conditions, `H¹(Ω)` and `ℝ³` for Neumann conditions. -/

-- `∂_t v = f₀ + div F` with `f₀, F ∈ L²(Q_T)`, tested against `ψ(t) φ(x)`.
def HasDualTimeDerivative (U Ω : Set Space) (T : ℝ) (v : Field) : Prop :=
  ∃ (f₀ : Field) (F : SpaceTime → Space), MemLp f₀ 2 (volume.restrict (cylinder Ω T)) ∧
    MemLp F 2 (volume.restrict (cylinder Ω T)) ∧ ∀ (ψ : ℝ → ℝ) (φ : Space → ℝ),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 T → IsTestFunctionOn U φ →
        -(∫ z in cylinder Ω T, v z * deriv ψ z.1 * φ z.2) =
          ∫ z in cylinder Ω T, ψ z.1 * (f₀ z * φ z.2 - inner ℝ (F z) (gradient φ z.2))

-- `cm ∂_t v - σ div(M g) + h(t,x,v) = Iapp` with `v(0) = v₀`, tested against `ψ(t) φ(x)`, where `g`
-- stands for a spatial gradient. Every term is integrable.
def IsWeakCurrentBalance (U Ω : Set Space) (T cm σ : ℝ) (M : SpaceTime → Tensor)
    (h : SpaceTime → ℝ → ℝ) (Iapp : Field) (v₀ : Space → ℝ) (v : Field) (g : SpaceTime → Space) :
    Prop :=
  ∀ (ψ : ℝ → ℝ) (φ : Space → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Iio T → IsTestFunctionOn U φ →
      IntegrableOn (fun z => v z * deriv ψ z.1 * φ z.2) (cylinder Ω T) ∧
      IntegrableOn (fun z => ψ z.1 * inner ℝ (tensorApply (M z) (g z)) (gradient φ z.2))
        (cylinder Ω T) ∧
      IntegrableOn (fun z => ψ z.1 * h z (v z) * φ z.2) (cylinder Ω T) ∧
      IntegrableOn (fun z => ψ z.1 * Iapp z * φ z.2) (cylinder Ω T) ∧
      IntegrableOn (fun x => v₀ x * φ x) Ω ∧
      ∫ z in cylinder Ω T, weakResidual cm σ M h Iapp v g ψ φ z =
        cm * ψ 0 * ∫ x in Ω, v₀ x * φ x

-- Weak solutions of the bidomain equations, in the sense of `IsBidomainSolution` but for the
-- pointwise boundary values (`isBidomainSolution_iff`).
def IsWeakBidomainSolution (V : (Space → ℝ) → Prop) (U Ω : Set Space) (T cm : ℝ)
    (M : Fin 2 → SpaceTime → Tensor) (h : SpaceTime → ℝ → ℝ) (Iapp : Field) (v₀ : Space → ℝ)
    (ui ue v : Field) : Prop :=
  (∀ z ∈ cylinder Ω T, v z = ui z - ue z) ∧ (∀ x ∈ Ω, v (0, x) = v₀ x) ∧
  MemLp ui 2 (volume.restrict (cylinder Ω T)) ∧ MemLp ue 2 (volume.restrict (cylinder Ω T)) ∧
  HasDualTimeDerivative U Ω T v ∧
  ∃ g : Fin 2 → SpaceTime → Space, (∀ j, MemLp (g j) 2 (volume.restrict (cylinder Ω T))) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), V (fun x => ui (t, x)) ∧ V (fun x => ue (t, x)) ∧
      ∀ l : Fin 3, IsWeakPartialDerivOn Ω l (fun x => ui (t, x)) (fun x => g 0 (t, x) l) ∧
        IsWeakPartialDerivOn Ω l (fun x => ue (t, x)) (fun x => g 1 (t, x) l)) ∧
    IsWeakCurrentBalance U Ω T cm 1 (M 0) h Iapp v₀ v (g 0) ∧
    IsWeakCurrentBalance U Ω T cm (-1) (M 1) h Iapp v₀ v (g 1)

-- Weak solutions of the monodomain equation, in the same sense.
def IsWeakMonodomainSolution (V : (Space → ℝ) → Prop) (U Ω : Set Space) (T cm : ℝ)
    (M : SpaceTime → Tensor) (h : SpaceTime → ℝ → ℝ) (Iapp : Field) (v₀ : Space → ℝ)
    (v : Field) : Prop :=
  (∀ x ∈ Ω, v (0, x) = v₀ x) ∧ MemLp v 2 (volume.restrict (cylinder Ω T)) ∧
  HasDualTimeDerivative U Ω T v ∧
  ∃ g : SpaceTime → Space, MemLp g 2 (volume.restrict (cylinder Ω T)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), V (fun x => v (t, x)) ∧
      ∀ l : Fin 3, IsWeakPartialDerivOn Ω l (fun x => v (t, x)) (fun x => g (t, x) l)) ∧
    IsWeakCurrentBalance U Ω T cm 1 M h Iapp v₀ v g

variable {Ω U : Set Space} {T cm CM lam : ℝ} {M : Fin 2 → SpaceTime → Tensor}
  {h : SpaceTime → ℝ → ℝ} {Iapp : Field} {v₀ : Space → ℝ} {ui ue v : Field}

-- With Dirichlet conditions these are the weak solutions of the bidomain model.
theorem isBidomainSolution_iff :
    IsBidomainSolution Ω T cm M h Iapp v₀ ui ue v ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, ui (t, x) = 0 ∧ ue (t, x) = 0) ∧
        IsWeakBidomainSolution (MemH10On Ω) Ω Ω T cm M h Iapp v₀ ui ue v := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, g, h7, h8, h9⟩
    refine ⟨h2, h1, h3, h4, h5, h6, g, h7, h8, fun ψ φ a b c d => ?_, fun ψ φ a b c d => ?_⟩
    · obtain ⟨p1, p2, p3, p4, p5, p6, -⟩ := h9 ψ φ a b c d
      exact ⟨p1, p2 0, p3, p4, p5, p6⟩
    · obtain ⟨p1, p2, p3, p4, p5, -, p6⟩ := h9 ψ φ a b c d
      exact ⟨p1, p2 1, p3, p4, p5, p6⟩
  · rintro ⟨h2, h1, h3, h4, h5, h6, g, h7, h8, h9, h10⟩
    refine ⟨h1, h2, h3, h4, h5, h6, g, h7, h8, fun ψ φ a b c d => ?_⟩
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h9 ψ φ a b c d
    obtain ⟨-, q2, -, -, -, q6⟩ := h10 ψ φ a b c d
    exact ⟨p1, Fin.forall_fin_two.2 ⟨p2, q2⟩, p3, p4, p5, p6, q6⟩

/-! ### Linear algebra of the conductivities -/

private theorem tensorApply_eq (A : Tensor) (ξ : Space) :
    tensorApply A ξ = WithLp.toLp 2 (A.mulVec ξ.ofLp) := rfl

private theorem tensorApply_add (A : Tensor) (ξ ζ : Space) :
    tensorApply A (ξ + ζ) = tensorApply A ξ + tensorApply A ζ := by
  simp [tensorApply_eq, Matrix.mulVec_add]

private theorem tensorApply_smul (A : Tensor) (b : ℝ) (ξ : Space) :
    tensorApply A (b • ξ) = b • tensorApply A ξ := by
  simp [tensorApply_eq, Matrix.mulVec_smul]

private theorem smul_tensorApply (A : Tensor) (b : ℝ) (ξ : Space) :
    tensorApply (b • A) ξ = b • tensorApply A ξ := by
  simp [tensorApply_eq, Matrix.smul_mulVec]

private theorem isUnit_det_of_coercive {A : Tensor} (hCM : 0 < CM)
    (hA : ∀ ξ : Space, CM * ‖ξ‖ ^ 2 ≤ inner ℝ (tensorApply A ξ) ξ) : IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin A)).2 fun w hw => ?_
  have h1 := hA (WithLp.toLp 2 w)
  have h2 : tensorApply A (WithLp.toLp 2 w) = 0 := congrArg (WithLp.toLp 2) hw
  rw [h2, inner_zero_left] at h1
  have h3 : ‖(WithLp.toLp 2 w : Space)‖ ^ 2 ≤ 0 := by nlinarith
  exact congrArg WithLp.ofLp
    (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))))

-- The harmonic mean of `M₀` and `M₁ = λ M₀` is `λ / (1 + λ) M₀`.
private theorem effectiveConductivity_eq {z : SpaceTime} (hCM : 0 < CM) (hlam : 0 < lam)
    (hM : M 1 z = lam • M 0 z)
    (hA : ∀ ξ : Space, CM * ‖ξ‖ ^ 2 ≤ inner ℝ (tensorApply (M 0 z) ξ) ξ) :
    effectiveConductivity M z = (lam / (1 + lam)) • M 0 z := by
  have hdet := isUnit_det_of_coercive hCM hA
  have : Invertible lam := invertibleOfNonzero hlam.ne'
  have : Invertible ((1 + lam) / lam) := invertibleOfNonzero (by positivity)
  have h1 : (lam • M 0 z)⁻¹ = lam⁻¹ • (M 0 z)⁻¹ := by
    simpa using Matrix.inv_smul (M 0 z) lam hdet
  have h2 : (M 0 z)⁻¹ + lam⁻¹ • (M 0 z)⁻¹ = ((1 + lam) / lam) • (M 0 z)⁻¹ := by
    rw [add_div, div_self hlam.ne', one_div, add_comm lam⁻¹, add_smul, one_smul]
  rw [effectiveConductivity, hM, h1, h2, Matrix.inv_smul _ _ (Matrix.isUnit_nonsing_inv_det _ hdet),
    Matrix.nonsing_inv_nonsing_inv _ hdet, invOf_eq_inv, inv_div]

-- If `p + λ q = 0`, the effective flux of `p - q` is the intracellular flux of `p`.
private theorem tensorApply_effective {A : Tensor} {p q : Space} (hlam : 0 < lam)
    (hpq : p + lam • q = 0) : tensorApply ((lam / (1 + lam)) • A) (p - q) = tensorApply A p := by
  have h1 : lam • q = -p := by rw [← add_eq_zero_iff_eq_neg, add_comm]; exact hpq
  have h2 : (lam / (1 + lam)) • (p - q) = (1 + lam)⁻¹ • (lam • p - lam • q) := by
    rw [← smul_sub, smul_smul, div_eq_inv_mul]
  have h3 : lam • p - lam • q = (1 + lam) • p := by rw [h1]; module
  rw [smul_tensorApply, ← tensorApply_smul, h2, h3, inv_smul_smul₀ (by positivity)]

/-! ### The classical case -/

-- The total current of the two media is `M₀ ∇(ui + λ ue)`, and it is divergence free.
private theorem classical_total_current (hM : ∀ z ∈ cylinder Ω T, M 1 z = lam • M 0 z)
    (hs : IsClassicalBidomainSolution Ω T cm M h Iapp ui ue v) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {x : Space} (hx : x ∈ Ω) :
    gradient (fun y => ui (t, y) + lam * ue (t, y)) x =
        gradient (fun y => ui (t, y)) x + lam • gradient (fun y => ue (t, y)) x ∧
      flux (M 0) ui t x + flux (M 1) ue t x =
        tensorApply (M 0 (t, x)) (gradient (fun y => ui (t, y) + lam * ue (t, y)) x) ∧
      ∑ l, fderiv ℝ (fun y => flux (M 0) ui t y + flux (M 1) ue t y) x
        (EuclideanSpace.single l 1) l = 0 := by
  obtain ⟨-, h0, h1⟩ := hs
  obtain ⟨-, d0, f0, e0⟩ := h0 t ht x hx
  obtain ⟨-, d1, f1, e1⟩ := h1 t ht x hx
  have hg : gradient (fun y => ui (t, y) + lam * ue (t, y)) x =
      gradient (fun y => ui (t, y)) x + lam • gradient (fun y => ue (t, y)) x := by
    simp [gradient, (d0.hasFDerivAt.fun_add (d1.hasFDerivAt.const_mul lam)).fderiv]
  refine ⟨hg, ?_, ?_⟩
  · rw [hg, tensorApply_add, tensorApply_smul, flux, flux, hM (t, x) ⟨ht, hx⟩, smul_tensorApply]
  · rw [(f0.hasFDerivAt.fun_add f1.hasFDerivAt).fderiv]
    simp only [add_apply, PiLp.add_apply, Finset.sum_add_distrib]
    linarith

-- If `ui + λ ue` is constant in space, the intracellular equation is the monodomain equation.
private theorem classical_monodomain (hlam : 0 < lam) (hΩ : IsOpen Ω)
    (hM : ∀ z ∈ cylinder Ω T, M 1 z = lam • M 0 z)
    (hMe : ∀ z ∈ cylinder Ω T, effectiveConductivity M z = (lam / (1 + lam)) • M 0 z)
    (hs : IsClassicalBidomainSolution Ω T cm M h Iapp ui ue v)
    (hk : ∀ t ∈ Ioo 0 T, ∃ k : ℝ, ∀ x ∈ Ω, ui (t, x) + lam * ue (t, x) = k) :
    (∀ t ∈ Ioo 0 T, EqOn (flux (effectiveConductivity M) v t) (flux (M 0) ui t) Ω) ∧
      IsClassicalMonodomainSolution Ω T cm (effectiveConductivity M) h Iapp v := by
  have ⟨hv, h0, h1⟩ := hs
  have hev (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) (hx : x ∈ Ω) :
      (fun y => v (t, y)) =ᶠ[𝓝 x] fun y => ui (t, y) - ue (t, y) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy using hv t ht y (subset_closure hy)
  have hflux (t : ℝ) (ht : t ∈ Ioo 0 T) :
      EqOn (flux (effectiveConductivity M) v t) (flux (M 0) ui t) Ω := fun x hx => by
    obtain ⟨-, d0, -, -⟩ := h0 t ht x hx
    obtain ⟨-, d1, -, -⟩ := h1 t ht x hx
    obtain ⟨k, hk⟩ := hk t ht
    have h2 : gradient (fun y => v (t, y)) x =
        gradient (fun y => ui (t, y)) x - gradient (fun y => ue (t, y)) x := by
      rw [(hev t ht x hx).gradient_eq]
      simp [gradient, (d0.hasFDerivAt.fun_sub d1.hasFDerivAt).fderiv]
    have h3 : gradient (fun y => ui (t, y) + lam * ue (t, y)) x = 0 := by
      have h4 : (fun y => ui (t, y) + lam * ue (t, y)) =ᶠ[𝓝 x] fun _ => k := by
        filter_upwards [hΩ.mem_nhds hx] with y hy using hk y hy
      rw [h4.gradient_eq, gradient_fun_const]
    rw [(classical_total_current hM hs ht hx).1] at h3
    rw [flux, h2, hMe (t, x) ⟨ht, hx⟩, tensorApply_effective hlam h3, flux]
  refine ⟨hflux, fun t ht x hx => ?_⟩
  obtain ⟨dt, d0, f0, e0⟩ := h0 t ht x hx
  obtain ⟨-, d1, -, -⟩ := h1 t ht x hx
  have hfl : flux (effectiveConductivity M) v t =ᶠ[𝓝 x] flux (M 0) ui t := by
    filter_upwards [hΩ.mem_nhds hx] with y hy using hflux t ht hy
  exact ⟨dt, (d0.fun_sub d1).congr_of_eventuallyEq (hev t ht x hx), f0.congr_of_eventuallyEq hfl,
    by rw [hfl.fderiv_eq]; exact e0⟩

private theorem classical_neumann {η : Space → Space} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsPreconnected Ω) (hη : IsOuterUnitNormal Ω η)
    (hlam : 0 < lam) (hCM : 0 < CM) (hM : ∀ z ∈ cylinder Ω T, M 1 z = lam • M 0 z)
    (hA : ∀ z ∈ cylinder Ω T, ∀ ξ : Space, CM * ‖ξ‖ ^ 2 ≤ inner ℝ (tensorApply (M 0 z) ξ) ξ)
    (hs : IsClassicalBidomainSolution Ω T cm M h Iapp ui ue v)
    (hi : HasZeroNormalFlux Ω T η (M 0) ui) (he : HasZeroNormalFlux Ω T η (M 1) ue) :
    (∀ t ∈ Ioo 0 T, ∃ k : ℝ, ∀ x ∈ Ω, ui (t, x) + lam * ue (t, x) = k) ∧
      IsClassicalMonodomainSolution Ω T cm (effectiveConductivity M) h Iapp v ∧
      HasZeroNormalFlux Ω T η (effectiveConductivity M) v := by
  have hk (t : ℝ) (ht : t ∈ Ioo 0 T) : ∃ k : ℝ, ∀ x ∈ Ω, ui (t, x) + lam * ue (t, x) = k := by
    obtain ⟨cui, Ji, cJi, eJi, nJi⟩ := hi t ht
    obtain ⟨cue, Je, cJe, eJe, nJe⟩ := he t ht
    have hJ (x : Space) (hx : x ∈ Ω) : (fun y => Ji y + Je y) =ᶠ[𝓝 x]
        fun y => flux (M 0) ui t y + flux (M 1) ue t y := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [eJi hy, eJe hy]
    refine const_of_classical_neumann hΩ hb hc hCM
      (J := fun y => Ji y + Je y) (fun p hp => ?_) (cui.add (continuousOn_const.mul cue))
      (fun x hx => ?_) (cJi.add cJe) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨ρ, ⟨-, h1, h2, -⟩, h3, h4⟩ := hη p hp
      refine ⟨ρ, h1.of_le (by norm_num), h2, h3, ?_⟩
      have h5 : ‖gradient ρ p‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 fun h => h2 (by
        simpa [gradient] using h))
      have h6 : inner ℝ (Ji p + Je p) (η p) = 0 := by
        rw [inner_add_left, nJi p hp, nJe p hp, add_zero]
      rw [h4, inner_smul_right] at h6
      rw [← inner_gradient_left, real_inner_comm]
      exact (mul_eq_zero.1 h6).resolve_left h5
    · exact ((hs.2.1 t ht x hx).2.1.fun_add
        ((hs.2.2 t ht x hx).2.1.const_mul lam)).differentiableWithinAt
    · exact (((hs.2.1 t ht x hx).2.2.1.fun_add
        (hs.2.2 t ht x hx).2.2.1).congr_of_eventuallyEq (hJ x hx)).differentiableWithinAt
    · rw [(hJ x hx).fderiv_eq]
      exact (classical_total_current hM hs ht hx).2.2
    · rw [eJi hx, eJe hx, (classical_total_current hM hs ht hx).2.1]
      exact hA (t, x) ⟨ht, hx⟩ _
  obtain ⟨hf, hm⟩ := classical_monodomain hlam hΩ hM
    (fun z hz => effectiveConductivity_eq hCM hlam (hM z hz) (hA z hz)) hs hk
  refine ⟨hk, hm, fun t ht => ?_⟩
  obtain ⟨cui, Ji, cJi, eJi, nJi⟩ := hi t ht
  exact ⟨(cui.sub (he t ht).1).congr fun x hx => hs.1 t ht x hx, Ji, cJi,
    fun x hx => (eJi hx).trans (hf t ht hx).symm, nJi⟩

private theorem classical_dirichlet (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hlam : 0 < lam) (hCM : 0 < CM) (hM : ∀ z ∈ cylinder Ω T, M 1 z = lam • M 0 z)
    (hA : ∀ z ∈ cylinder Ω T, ∀ ξ : Space, CM * ‖ξ‖ ^ 2 ≤ inner ℝ (tensorApply (M 0 z) ξ) ξ)
    (hs : IsClassicalBidomainSolution Ω T cm M h Iapp ui ue v)
    (hi : HasZeroBoundaryValues Ω T ui) (he : HasZeroBoundaryValues Ω T ue) :
    (∀ z ∈ cylinder Ω T, ui z + lam * ue z = 0) ∧
      IsClassicalMonodomainSolution Ω T cm (effectiveConductivity M) h Iapp v ∧
      HasZeroBoundaryValues Ω T v := by
  have h0 (t : ℝ) (ht : t ∈ Ioo 0 T) : ∀ x ∈ Ω, ui (t, x) + lam * ue (t, x) = 0 := by
    refine zero_of_classical_dirichlet (by norm_num) hΩ hb hCM
      (J := fun y => flux (M 0) ui t y + flux (M 1) ue t y)
      ((hi t ht).1.add (continuousOn_const.mul (he t ht).1)) (fun p hp => ?_) (fun x hx => ?_)
      (fun x hx => ?_) (fun x hx => (classical_total_current hM hs ht hx).2.2) (fun x hx => ?_)
    · simp [(hi t ht).2 p hp, (he t ht).2 p hp]
    · exact ((hs.2.1 t ht x hx).2.1.fun_add
        ((hs.2.2 t ht x hx).2.1.const_mul lam)).differentiableWithinAt
    · exact ((hs.2.1 t ht x hx).2.2.1.fun_add (hs.2.2 t ht x hx).2.2.1).differentiableWithinAt
    · rw [(classical_total_current hM hs ht hx).2.1]
      exact hA (t, x) ⟨ht, hx⟩ _
  refine ⟨fun z hz => h0 z.1 hz.1 z.2 hz.2, (classical_monodomain hlam hΩ hM
    (fun z hz => effectiveConductivity_eq hCM hlam (hM z hz) (hA z hz)) hs
      fun t ht => ⟨0, h0 t ht⟩).2, fun t ht => ⟨?_, fun p hp => ?_⟩⟩
  · exact ((hi t ht).1.sub (he t ht).1).congr fun x hx => hs.1 t ht x hx
  · rw [hs.1 t ht p (frontier_subset_closure hp), (hi t ht).2 p hp, (he t ht).2 p hp, sub_zero]

/-! ### Slices of the cylinder -/

private theorem restrict_cylinder (Ω : Set Space) (T : ℝ) :
    volume.restrict (cylinder Ω T) = (volume.restrict (Ioo 0 T)).prod (volume.restrict Ω) := by
  rw [cylinder, Measure.prod_restrict, Measure.volume_eq_prod]

private theorem ae_memLp_slice {F : Type*} [NormedAddCommGroup F] {f : SpaceTime → F}
    (hf : MemLp f 2 (volume.restrict (cylinder Ω T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (fun x => f (t, x)) 2 (volume.restrict Ω) := by
  rw [restrict_cylinder] at hf
  have hm := hf.aestronglyMeasurable
  filter_upwards [hm.prodMk_left, ((memLp_two_iff_integrable_sq_norm hm).1 hf).prod_right_ae]
    with t h1 h2 using (memLp_two_iff_integrable_sq_norm h1).2 h2

private theorem ae_eq_zero_of_slices {F : Type*} [NormedAddCommGroup F] {f : SpaceTime → F}
    (hf : MemLp f 2 (volume.restrict (cylinder Ω T)))
    (h0 : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict Ω, f (t, x) = 0) :
    ∀ᵐ z ∂volume.restrict (cylinder Ω T), f z = 0 := by
  rw [restrict_cylinder] at hf ⊢
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have h1 : ∫ z, ‖f z‖ ^ 2 ∂(volume.restrict (Ioo 0 T)).prod (volume.restrict Ω) = 0 := by
    rw [integral_prod _ hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with t ht
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ht] with x hx
    simp [hx]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hi).1 h1] with z hz
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz)

private theorem continuous_gradient_test {φ : Space → ℝ} (hφ : IsTestFunctionOn U φ) :
    Continuous (gradient φ) ∧ HasCompactSupport (gradient φ) :=
  ⟨(InnerProductSpace.toDual ℝ Space).symm.continuous.comp (hφ.1.continuous_fderiv (by simp)),
    (hφ.2.1.fderiv ℝ).comp_left (map_zero _)⟩

private theorem memLp_gradient_test {φ : Space → ℝ} (hφ : IsTestFunctionOn U φ) :
    MemLp (gradient φ) 2 (volume.restrict Ω) :=
  (continuous_gradient_test hφ).1.memLp_of_hasCompactSupport (continuous_gradient_test hφ).2

-- A field on the cylinder orthogonal to all `ψ(t) ∇φ(x)` is, at almost every time, orthogonal to
-- `∇φ` for every test function `φ`.
private theorem ae_slice_orthogonal (hb : Bornology.IsBounded Ω) {K : SpaceTime → Space}
    (hK : MemLp K 2 (volume.restrict (cylinder Ω T)))
    (h0 : ∀ (ψ : ℝ → ℝ) (φ : Space → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo 0 T → IsTestFunctionOn U φ →
        ∫ z in cylinder Ω T, ψ z.1 * inner ℝ (K z) (gradient φ z.2) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ φ, IsTestFunctionOn U φ →
      ∫ x in Ω, inner ℝ (K (t, x)) (gradient φ x) = 0 := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hfinT : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  have hslice := ae_memLp_slice hK
  -- for a fixed test function
  have hfix (φ : Space → ℝ) (hφ : IsTestFunctionOn U φ) : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∫ x in Ω, inner ℝ (K (t, x)) (gradient φ x) = 0 := by
    obtain ⟨hc, hcs⟩ := continuous_gradient_test hφ
    have hKi : Integrable (fun z : SpaceTime => inner ℝ (K z) (gradient φ z.2))
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) := by
      rw [restrict_cylinder] at hK
      obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hcs
      refine ((hK.integrable (by norm_num)).norm.const_mul B).mono' (hK.aestronglyMeasurable.inner
        (hc.comp continuous_snd).aestronglyMeasurable) (.of_forall fun z => ?_)
      rw [mul_comm]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB z.2) (norm_nonneg _))
    refine (ae_restrict_iff' measurableSet_Ioo).2 <|
      isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (locallyIntegrableOn_of_locallyIntegrable_restrict hKi.integral_prod_left.locallyIntegrable)
        fun ψ h1 h2 h3 => ?_
    obtain ⟨B, hB⟩ := h1.continuous.bounded_above_of_compact_support h2
    have hi := hKi.bdd_mul (c := B) (f := fun z : SpaceTime => ψ z.1)
      (h1.continuous.comp continuous_fst).aestronglyMeasurable (.of_forall fun z => hB z.1)
    have h4 := h0 ψ φ h1 h2 h3 hφ
    rw [restrict_cylinder, integral_prod _ hi] at h4
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T) fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport fun h => ht (h3 h), zero_smul]]
    simpa only [smul_eq_mul, integral_const_mul] using h4
  -- a countable family of test functions with dense gradients suffices
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let e : {φ : Space → ℝ // IsTestFunctionOn U φ} → Lp Space 2 (volume.restrict Ω) :=
    fun φ => (memLp_gradient_test φ.2).toLp (gradient φ.1)
  let _ : TopologicalSpace {φ : Space → ℝ // IsTestFunctionOn U φ} :=
    TopologicalSpace.induced e inferInstance
  have : SecondCountableTopology {φ : Space → ℝ // IsTestFunctionOn U φ} :=
    TopologicalSpace.secondCountableTopology_induced _ _ e
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense
    {φ : Space → ℝ // IsTestFunctionOn U φ}
  filter_upwards [hslice, (ae_ball_iff hs).2 fun φ _ => hfix φ.1 φ.2] with t ht hts φ hφ
  have hpair (φ : {φ : Space → ℝ // IsTestFunctionOn U φ}) :
      inner ℝ (ht.toLp _) (e φ) = ∫ x in Ω, inner ℝ (K (t, x)) (gradient φ.1 x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ht.coeFn_toLp, (memLp_gradient_test φ.2).coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hclosed : IsClosed {φ : {φ : Space → ℝ // IsTestFunctionOn U φ} |
      inner ℝ (ht.toLp _) (e φ) = 0} :=
    isClosed_eq (continuous_const.inner continuous_induced_dom) continuous_const
  exact (hpair ⟨φ, hφ⟩).symm.trans (hclosed.closure_subset_iff.2
    (fun φ hφs => (hpair φ).trans (hts φ hφs)) (hsd ⟨φ, hφ⟩))

/-! ### Linear combinations in `H¹(Ω)` and `H¹₀(Ω)` -/

private theorem memLp_add_mul (hΩ : MeasurableSet Ω) {p q w : Space → ℝ} {b : ℝ}
    (hp : MemLp p 2 (volume.restrict Ω)) (hq : MemLp q 2 (volume.restrict Ω))
    (hw : ∀ x ∈ Ω, w x = p x + b * q x) : MemLp w 2 (volume.restrict Ω) :=
  (hp.add (hq.const_mul b)).ae_eq
    ((ae_restrict_iff' hΩ).2 (.of_forall fun x hx => (hw x hx).symm))

private theorem weakPartial_add_mul (hΩ : MeasurableSet Ω) {l : Fin 3} {p p' q q' w : Space → ℝ}
    {b : ℝ} (hp : MemLp p 2 (volume.restrict Ω)) (hq : MemLp q 2 (volume.restrict Ω))
    (hp' : MemLp p' 2 (volume.restrict Ω)) (hq' : MemLp q' 2 (volume.restrict Ω))
    (h1 : IsWeakPartialDerivOn Ω l p p') (h2 : IsWeakPartialDerivOn Ω l q q')
    (hw : ∀ x ∈ Ω, w x = p x + b * q x) :
    IsWeakPartialDerivOn Ω l w fun x => p' x + b * q' x := by
  intro φ hφ
  have hφ2 : MemLp φ 2 (volume.restrict Ω) := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hD : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single l 1)) 2 (volume.restrict Ω) :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.fderiv_apply (𝕜 := ℝ) _)
  have i1 := hp.integrable_mul hD
  have i2 := (hq.integrable_mul hD).const_mul b
  have i3 := hp'.integrable_mul hφ2
  have i4 := (hq'.integrable_mul hφ2).const_mul b
  have e1 := h1 φ hφ
  have e2 := h2 φ hφ
  calc _ = ∫ x in Ω, (p x * fderiv ℝ φ x (EuclideanSpace.single l 1) +
        b * (q x * fderiv ℝ φ x (EuclideanSpace.single l 1))) :=
        setIntegral_congr_fun hΩ fun x hx => by
          simp only [hw x hx, partialDeriv]
          ring
    _ = -(∫ x in Ω, p' x * φ x) + b * -∫ x in Ω, q' x * φ x := by
        rw [← e1, ← e2]
        exact (integral_add i1 i2).trans (congrArg _ (integral_const_mul _ _))
    _ = -∫ x in Ω, (p' x * φ x + b * (q' x * φ x)) := by
        have h3 := (integral_add i3 i4).trans (congrArg _ (integral_const_mul _ _))
        simp only [Pi.mul_apply] at h3
        rw [h3]; ring
    _ = _ := by simp only [add_mul, mul_assoc]

private theorem memH1On_add_mul (hΩ : MeasurableSet Ω) {p q w : Space → ℝ} {b : ℝ}
    (hp : MemH1On Ω p) (hq : MemH1On Ω q) (hw : ∀ x ∈ Ω, w x = p x + b * q x) :
    MemH1On Ω w := by
  refine ⟨memLp_add_mul hΩ hp.1 hq.1 hw, fun l => ?_⟩
  obtain ⟨p', hp', hpp'⟩ := hp.2 l
  obtain ⟨q', hq', hqq'⟩ := hq.2 l
  exact ⟨_, hp'.add (hq'.const_mul b), weakPartial_add_mul hΩ hp.1 hq.1 hp' hq' hpp' hqq' hw⟩

private theorem tendsto_eLpNorm_add_mul {f f' : ℕ → Space → ℝ} {p q w : Space → ℝ} {b : ℝ}
    (h1 : Tendsto (fun k => eLpNorm (f k - p) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (h2 : Tendsto (fun k => eLpNorm (f' k - q) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (hw : w =ᵐ[volume.restrict Ω] fun x => p x + b * q x) :
    Tendsto (fun k => eLpNorm ((fun x => f k x + b * f' k x) - w) 2 (volume.restrict Ω))
      atTop (𝓝 0) := by
  have hle (k : ℕ) : eLpNorm ((fun x => f k x + b * f' k x) - w) 2 (volume.restrict Ω) ≤
      eLpNorm (f k - p) 2 (volume.restrict Ω) +
        ‖b‖ₑ * eLpNorm (f' k - q) 2 (volume.restrict Ω) := by
    have h3 : (fun x => f k x + b * f' k x) - w =ᵐ[volume.restrict Ω]
        (f k - p) + b • (f' k - q) := by
      filter_upwards [hw] with x hx
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx]
      ring
    rw [eLpNorm_congr_ae h3, ← eLpNorm_const_smul]
    exact eLpNorm_add_le (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
  simpa using h1.add (ENNReal.Tendsto.const_mul (a := ‖b‖ₑ) h2 (Or.inr (by simp)))

private theorem memH10On_add_mul (hΩ : MeasurableSet Ω) {p q w : Space → ℝ} {b : ℝ}
    (hp : MemH10On Ω p) (hq : MemH10On Ω q) (hw : ∀ x ∈ Ω, w x = p x + b * q x) :
    MemH10On Ω w := by
  obtain ⟨hp2, D, hD, φ, hφ, hl, hlD⟩ := hp
  obtain ⟨hq2, D', hD', φ', hφ', hl', hlD'⟩ := hq
  refine ⟨memLp_add_mul hΩ hp2 hq2 hw, fun l x => D l x + b * D' l x, fun l =>
    ⟨(hD l).1.add ((hD' l).1.const_mul b),
      weakPartial_add_mul hΩ hp2 hq2 (hD l).1 (hD' l).1 (hD l).2 (hD' l).2 hw⟩,
    fun k x => φ k x + b * φ' k x, fun k => ?_, ?_, fun l => ?_⟩
  · exact ⟨(hφ k).1.add (contDiff_const.mul (hφ' k).1),
      (hφ k).2.1.add ((hφ' k).2.1.mul_left (f := fun _ => b)),
      (tsupport_add _ _).trans (union_subset (hφ k).2.2
        (tsupport_mul_subset_right.trans (hφ' k).2.2))⟩
  · exact tendsto_eLpNorm_add_mul hl hl' ((ae_restrict_iff' hΩ).2 (.of_forall hw))
  · refine (tendsto_eLpNorm_add_mul (b := b) (hlD l) (hlD' l) (ae_eq_refl _)).congr fun k => ?_
    congr 2
    funext x
    have h1 := ((hφ k).1.differentiable (by simp) x).hasFDerivAt.fun_add
      (((hφ' k).1.differentiable (by simp) x).hasFDerivAt.const_mul b)
    simp [partialDeriv, h1.fderiv]

/-! ### The weak case -/

variable {g : Fin 2 → SpaceTime → Space}

-- Subtracting the two weak equations leaves only the total current.
private theorem weak_total_current (h0 : IsWeakCurrentBalance U Ω T cm 1 (M 0) h Iapp v₀ v (g 0))
    (h1 : IsWeakCurrentBalance U Ω T cm (-1) (M 1) h Iapp v₀ v (g 1)) {ψ : ℝ → ℝ} {φ : Space → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψT : tsupport ψ ⊆ Ioo 0 T)
    (hφ : IsTestFunctionOn U φ) :
    ∫ z in cylinder Ω T, ψ z.1 * inner ℝ
      (tensorApply (M 0 z) (g 0 z) + tensorApply (M 1 z) (g 1 z)) (gradient φ z.2) = 0 := by
  obtain ⟨p1, p2, p3, p4, -, p6⟩ := h0 ψ φ hψ hψc (hψT.trans fun t ht => ht.2) hφ
  obtain ⟨-, q2, -, -, -, q6⟩ := h1 ψ φ hψ hψc (hψT.trans fun t ht => ht.2) hφ
  have r1 : IntegrableOn (fun z => weakResidual cm 1 (M 0) h Iapp v (g 0) ψ φ z)
      (cylinder Ω T) := by
    refine ((((p1.const_mul (-cm)).add p2).add p3).sub p4).congr (.of_forall fun z => ?_)
    simp only [weakResidual, Pi.add_apply, Pi.sub_apply]; ring
  have r2 : IntegrableOn (fun z => weakResidual cm (-1) (M 1) h Iapp v (g 1) ψ φ z)
      (cylinder Ω T) := by
    refine ((((p1.const_mul (-cm)).sub q2).add p3).sub p4).congr (.of_forall fun z => ?_)
    simp only [weakResidual, Pi.add_apply, Pi.sub_apply]; ring
  have key := (integral_sub r1 r2).trans (by rw [p6, q6, sub_self])
  rw [← key]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [weakResidual, inner_add_left]; ring

-- If `∇ui + λ ∇ue = 0`, the intracellular equation is the monodomain equation.
private theorem weakCurrentBalance_effective (hlam : 0 < lam)
    (hMe : ∀ᵐ z ∂volume.restrict (cylinder Ω T),
      effectiveConductivity M z = (lam / (1 + lam)) • M 0 z)
    (hg : ∀ᵐ z ∂volume.restrict (cylinder Ω T), g 0 z + lam • g 1 z = 0)
    (h0 : IsWeakCurrentBalance U Ω T cm 1 (M 0) h Iapp v₀ v (g 0)) :
    IsWeakCurrentBalance U Ω T cm 1 (effectiveConductivity M) h Iapp v₀ v
      fun z => g 0 z - g 1 z := by
  intro ψ φ hψ hψc hψT hφ
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h0 ψ φ hψ hψc hψT hφ
  have hz : ∀ᵐ z ∂volume.restrict (cylinder Ω T),
      tensorApply (effectiveConductivity M z) (g 0 z - g 1 z) = tensorApply (M 0 z) (g 0 z) := by
    filter_upwards [hMe, hg] with z h1 h2
    rw [h1, tensorApply_effective hlam h2]
  refine ⟨p1, p2.congr ?_, p3, p4, p5, (integral_congr_ae ?_).trans p6⟩
  · filter_upwards [hz] with z hz
    rw [hz]
  · filter_upwards [hz] with z hz
    simp only [weakResidual, hz]

private theorem memLp_tensorApply {A : SpaceTime → Tensor} {G : SpaceTime → Space}
    (hA : ∀ l k, MemLp (fun z => A z l k) ⊤ (volume.restrict (cylinder Ω T)))
    (hG : MemLp G 2 (volume.restrict (cylinder Ω T))) :
    MemLp (fun z => tensorApply (A z) (G z)) 2 (volume.restrict (cylinder Ω T)) := by
  refine memLp_piLp_iff.2 fun l => ?_
  change MemLp (fun z => ∑ k, A z l k * G z k) 2 _
  exact memLp_finsetSum _ fun k _ => (hA l k).fun_mul (memLp_piLp_iff.1 hG k)

-- The weak case, for a space `V` of slices and a set `U` of test functions for which the
-- homogeneous problem in divergence form has only solutions with the property `R`.
private theorem weak_reduction {V R : (Space → ℝ) → Prop} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) (hlam : 0 < lam) (hCM : 0 < CM)
    (hV : ∀ (p q w : Space → ℝ) (b : ℝ), V p → V q → (∀ x ∈ Ω, w x = p x + b * q x) → V w)
    (hR : ∀ (w : Space → ℝ) (J G : Space → Space), V w → MemLp w 2 (volume.restrict Ω) →
      MemLp J 2 (volume.restrict Ω) → MemLp G 2 (volume.restrict Ω) →
      (∀ l, IsWeakPartialDerivOn Ω l w fun x => G x l) →
      (∀ φ, IsTestFunctionOn U φ → ∫ x in Ω, inner ℝ (J x) (gradient φ x) = 0) →
      (∀ᵐ x ∂volume.restrict Ω, CM * ‖G x‖ ^ 2 ≤ inner ℝ (J x) (G x)) →
        G =ᵐ[volume.restrict Ω] 0 ∧ R w)
    (hM : ∀ᵐ z ∂volume.restrict (cylinder Ω T), M 1 z = lam • M 0 z)
    (hA : ∀ᵐ z ∂volume.restrict (cylinder Ω T), ∀ ξ : Space,
      CM * ‖ξ‖ ^ 2 ≤ inner ℝ (tensorApply (M 0 z) ξ) ξ)
    (hMb : ∀ l k, MemLp (fun z => M 0 z l k) ⊤ (volume.restrict (cylinder Ω T)))
    (hs : IsWeakBidomainSolution V U Ω T cm M h Iapp v₀ ui ue v) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), R fun x => ui (t, x) + lam * ue (t, x)) ∧
      IsWeakMonodomainSolution V U Ω T cm (effectiveConductivity M) h Iapp v₀ v := by
  obtain ⟨hv, hv0, hui, hue, hvt, g, hg, hslice, h0, h1⟩ := hs
  have hQ : MeasurableSet (cylinder Ω T) := measurableSet_Ioo.prod hΩ
  let G : SpaceTime → Space := fun z => g 0 z + lam • g 1 z
  have hG : MemLp G 2 (volume.restrict (cylinder Ω T)) := (hg 0).add ((hg 1).const_smul lam)
  let K : SpaceTime → Space := fun z => tensorApply (M 0 z) (G z)
  have hK : MemLp K 2 (volume.restrict (cylinder Ω T)) := memLp_tensorApply hMb hG
  have hKo := ae_slice_orthogonal hb hK (U := U) fun ψ φ hψ hψc hψT hφ => by
    rw [← weak_total_current h0 h1 hψ hψc hψT hφ]
    refine integral_congr_ae ?_
    filter_upwards [hM] with z hz
    simp only [K, G, hz, tensorApply_add, tensorApply_smul, smul_tensorApply]
  have hae {p : SpaceTime → Prop} (hp : ∀ᵐ z ∂volume.restrict (cylinder Ω T), p z) :
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict Ω, p (t, x) := by
    rw [restrict_cylinder] at hp
    exact Measure.ae_ae_of_ae_prod hp
  have hmain : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (∀ᵐ x ∂volume.restrict Ω, G (t, x) = 0) ∧
      R fun x => ui (t, x) + lam * ue (t, x) := by
    filter_upwards [hKo, hae hA, hslice, ae_memLp_slice hK, ae_memLp_slice hG, ae_memLp_slice hui,
      ae_memLp_slice hue, ae_memLp_slice (hg 0), ae_memLp_slice (hg 1)] with t k1 k2 k3 k4 k5 k6 k7
        k8 k9
    refine hR _ _ _ (hV _ _ _ lam k3.1 k3.2.1 fun x _ => rfl)
      (memLp_add_mul hΩ k6 k7 fun x _ => rfl) k4 k5 (fun l => ?_) k1 (k2.mono fun x hx => hx _)
    exact weakPartial_add_mul hΩ k6 k7 (memLp_piLp_iff.1 k8 l) (memLp_piLp_iff.1 k9 l)
      (k3.2.2 l).1 (k3.2.2 l).2 fun x _ => rfl
  have hG0 := ae_eq_zero_of_slices hG (hmain.mono fun t ht => ht.1)
  have hMe : ∀ᵐ z ∂volume.restrict (cylinder Ω T),
      effectiveConductivity M z = (lam / (1 + lam)) • M 0 z := by
    filter_upwards [hM, hA] with z h2 h3 using effectiveConductivity_eq hCM hlam h2 h3
  refine ⟨hmain.mono fun t ht => ht.2, hv0, (hui.sub hue).ae_eq
    ((ae_restrict_iff' hQ).2 (.of_forall fun z hz => (hv z hz).symm)), hvt, _,
    (hg 0).sub (hg 1), ?_, weakCurrentBalance_effective hlam hMe hG0 h0⟩
  filter_upwards [hslice, ae_restrict_mem measurableSet_Ioo, ae_memLp_slice hui,
    ae_memLp_slice hue, ae_memLp_slice (hg 0), ae_memLp_slice (hg 1)] with t k3 ht k6 k7 k8 k9
  have hvx (x : Space) (hx : x ∈ Ω) : v (t, x) = ui (t, x) + -1 * ue (t, x) := by
    rw [hv (t, x) ⟨ht, hx⟩]; ring
  refine ⟨hV _ _ _ (-1) k3.1 k3.2.1 hvx, fun l => ?_⟩
  have h2 := weakPartial_add_mul hΩ k6 k7 (memLp_piLp_iff.1 k8 l) (memLp_piLp_iff.1 k9 l)
    (k3.2.2 l).1 (k3.2.2 l).2 hvx
  simpa [sub_eq_add_neg] using h2

/-! ### The reduction -/

/-- **Monodomain reduction under equal anisotropy ratio.** Let `Ω ⊆ ℝ³` be open, bounded and
connected, with `C²` boundary and outer unit normal `η`, and let `Q_T = (0,T) × Ω`. Let the
conductivities `M_i = M 0` and `M_e = M 1` satisfy `M_e = λ M_i` on `Q_T` for a constant
`λ = lam > 0`, and `(M_i ξ) · ξ ≥ CM |ξ|²` on `Q_T` for every `ξ ∈ ℝ³`, with `CM > 0`. Then the
effective conductivity `M_eff = (M_i⁻¹ + M_e⁻¹)⁻¹` equals `λ / (1 + λ) M_i` on `Q_T`. Let `(ui, ue)`
solve the bidomain equations in `Q_T`, with `v = ui - ue`:
`cm ∂_t v - div(M_i ∇ui) + h(t,x,v) = Iapp` and `cm ∂_t v + div(M_e ∇ue) + h(t,x,v) = Iapp`.

1. If `(M_i ∇ui) · η = (M_e ∇ue) · η = 0` on `(0,T) × ∂Ω`, then `ui + λ ue` is constant in space at
   each time, and `v` solves the monodomain equation `cm ∂_t v - div(M_eff ∇v) + h(t,x,v) = Iapp` in
   `Q_T` with `(M_eff ∇v) · η = 0` on `(0,T) × ∂Ω`.
2. If `ui = ue = 0` on `(0,T) × ∂Ω`, then `ui + λ ue = 0` on `Q_T`, and `v` solves the same equation
   with `v = 0` on `(0,T) × ∂Ω`.

The boundary is `C²` in the sense that near each of its points `Ω` is `{ρ < 0}` for a `C²` function
`ρ` with nonzero gradient that vanishes exactly on the boundary; there `η = ∇ρ / |∇ρ|`.

The theorem states this twice. First, for classical solutions, every hypothesis and conclusion
holds at every point. The potentials need only have the derivatives in the equations: `v(·,x)` is
differentiable in time, and `ui(t,·)`, `ue(t,·)`, `M_i ∇ui` and `M_e ∇ue` are differentiable in `Ω`.
At each time `v = ui - ue` also holds on the closure of `Ω`, the potentials are continuous there,
and in 1 the fluxes `M_i ∇ui` and `M_e ∇ue` extend continuously to the closure, where the boundary
condition is that of the extensions.

Second, for weak solutions, the hypotheses on `M_i` and `M_e` hold almost everywhere in `Q_T`, and
`M_i ∈ L^∞(Q_T)`, as the bidomain model assumes. In 2, `(ui, ue)` is a weak solution of the bidomain
model, `IsBidomainSolution`. In 1 it satisfies the same definition with `H¹(Ω)` in place of
`H¹₀(Ω)`, no boundary values, and test functions `ψ(t) φ(x)` with `φ ∈ C_c^∞(ℝ³)` in place of
`C_c^∞(Ω)`; this is the weak form of the Neumann conditions. The conclusions are that
`M_eff = λ / (1 + λ) M_i` almost everywhere; that `ui + λ ue` is almost everywhere constant in `Ω`
for almost every `t` in 1, and is `0` almost everywhere in `Q_T` in 2; and that `v` is a weak
solution of the monodomain equation in the same sense and with the same initial value `v₀`, whose
slices `v(t,·)` lie in `H¹(Ω)` in 1 and in `H¹₀(Ω)` in 2 for almost every `t`. In 2 this is the
condition `v = 0` on the boundary.

There is no condition on `cm`, `T`, `h`, `Iapp` or `v₀`; in particular `cm > 0` is not needed.

Source: P. Colli Franzone, L. F. Pavarino and S. Scacchi, *Mathematical Cardiac Electrophysiology*,
MS&A 13, Springer (2014), Chapter 2 (equal anisotropy ratio and monodomain reduction),
https://doi.org/10.1007/978-3-319-04801-7 (not read; unverified), and J. Keener and J. Sneyd,
*Mathematical Physiology II: Systems Physiology*, 2nd ed., Springer (2009), Chapter 12 (bidomain and
monodomain equations), https://doi.org/10.1007/978-0-387-79388-7 (not read; unverified). The
statement for these two notions of solution and its proof are derived here. -/
theorem monodomain_reduction {η : Space → Space} (hΩopen : IsOpen Ω)
    (hΩbounded : Bornology.IsBounded Ω) (hΩconnected : IsConnected Ω)
    (hη : IsOuterUnitNormal Ω η) (hCM : 0 < CM) (hlam : 0 < lam) :
    -- classical solutions: every hypothesis and conclusion holds pointwise
    ((∀ z ∈ cylinder Ω T, M 1 z = lam • M 0 z) →
      (∀ z ∈ cylinder Ω T, ∀ ξ : Space, CM * ‖ξ‖ ^ 2 ≤ inner ℝ (tensorApply (M 0 z) ξ) ξ) →
      (∀ z ∈ cylinder Ω T, effectiveConductivity M z = (lam / (1 + lam)) • M 0 z) ∧
      (IsClassicalBidomainSolution Ω T cm M h Iapp ui ue v →
        HasZeroNormalFlux Ω T η (M 0) ui → HasZeroNormalFlux Ω T η (M 1) ue →
          (∀ t ∈ Ioo 0 T, ∃ k : ℝ, ∀ x ∈ Ω, ui (t, x) + lam * ue (t, x) = k) ∧
          IsClassicalMonodomainSolution Ω T cm (effectiveConductivity M) h Iapp v ∧
          HasZeroNormalFlux Ω T η (effectiveConductivity M) v) ∧
      (IsClassicalBidomainSolution Ω T cm M h Iapp ui ue v →
        HasZeroBoundaryValues Ω T ui → HasZeroBoundaryValues Ω T ue →
          (∀ z ∈ cylinder Ω T, ui z + lam * ue z = 0) ∧
          IsClassicalMonodomainSolution Ω T cm (effectiveConductivity M) h Iapp v ∧
          HasZeroBoundaryValues Ω T v)) ∧
    -- weak solutions: the hypotheses and conclusions hold almost everywhere
    ((∀ᵐ z ∂volume.restrict (cylinder Ω T), M 1 z = lam • M 0 z) →
      (∀ᵐ z ∂volume.restrict (cylinder Ω T), ∀ ξ : Space,
        CM * ‖ξ‖ ^ 2 ≤ inner ℝ (tensorApply (M 0 z) ξ) ξ) →
      (∀ l k, MemLp (fun z => M 0 z l k) ⊤ (volume.restrict (cylinder Ω T))) →
      (∀ᵐ z ∂volume.restrict (cylinder Ω T),
        effectiveConductivity M z = (lam / (1 + lam)) • M 0 z) ∧
      (IsWeakBidomainSolution (MemH1On Ω) univ Ω T cm M h Iapp v₀ ui ue v →
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ k : ℝ, ∀ᵐ x ∂volume.restrict Ω,
          ui (t, x) + lam * ue (t, x) = k) ∧
        IsWeakMonodomainSolution (MemH1On Ω) univ Ω T cm (effectiveConductivity M) h Iapp v₀ v) ∧
      (IsBidomainSolution Ω T cm M h Iapp v₀ ui ue v →
        (∀ᵐ z ∂volume.restrict (cylinder Ω T), ui z + lam * ue z = 0) ∧
        IsWeakMonodomainSolution (MemH10On Ω) Ω Ω T cm (effectiveConductivity M) h Iapp v₀ v)) := by
  have hΩm := hΩopen.measurableSet
  refine ⟨fun hM hA => ⟨fun z hz => effectiveConductivity_eq hCM hlam (hM z hz) (hA z hz),
    classical_neumann hΩopen hΩbounded hΩconnected.isPreconnected hη hlam hCM hM hA,
    classical_dirichlet hΩopen hΩbounded hlam hCM hM hA⟩, fun hM hA hMb => ⟨?_, fun hs => ?_,
    fun hs => ?_⟩⟩
  · filter_upwards [hM, hA] with z h1 h2 using effectiveConductivity_eq hCM hlam h1 h2
  · refine weak_reduction (R := fun w => ∃ k : ℝ, ∀ᵐ x ∂volume.restrict Ω, w x = k) hΩm hΩbounded
      hlam hCM (fun _ _ _ _ hp hq hw => memH1On_add_mul hΩm hp hq hw)
      (fun w J G _ h1 h2 h3 h4 h5 h6 => ?_) hM hA hMb hs
    refine ae_const_of_weak_neumann hΩopen hΩbounded hΩconnected.isPreconnected (fun p hp => ?_)
      hCM h1 h2 h3 h4 h5 h6
    obtain ⟨ρ, ⟨-, k1, k2, -⟩, k3, -⟩ := hη p hp
    exact ⟨ρ, k1.of_le (by norm_num), k2, k3⟩
  · have hs' := (isBidomainSolution_iff.1 hs).2
    obtain ⟨h1, h2⟩ := weak_reduction (R := fun w => w =ᵐ[volume.restrict Ω] 0) hΩm hΩbounded hlam
      hCM (fun _ _ _ _ hp hq hw => memH10On_add_mul hΩm hp hq hw)
      (fun w J G h0 _ h2 h3 h4 h5 h6 =>
        ae_zero_of_weak_dirichlet (by norm_num) hΩopen hΩbounded hCM h0 h2 h3 h4 h5 h6)
      hM hA hMb hs'
    exact ⟨ae_eq_zero_of_slices (hs'.2.2.1.add (hs'.2.2.2.1.const_mul lam)) h1, h2⟩

end Domains.Biology.Physiology.MonodomainReduction
