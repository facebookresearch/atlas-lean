/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardDarcy
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Optimal distributed control of the Cahn–Hilliard–Darcy tumour model

The distributed control problem for the Cahn–Hilliard–Darcy tumour model of
`Domains.Biology.CancerGenomics.CahnHilliardDarcy`: minimize the tracking cost
`J(φ, R) = α₁/2 ‖φ(T) - φ_Ω‖²_{L²(Ω)} + α₂/2 ‖φ - φ_Q‖²_{L²(Q)} + β/2 ‖R‖²_{L²(Q)}` (`cost`)
over the admissible controls `𝒰_ad` (`admissibleControls`), a subset of the enlarged set `𝒰̃`
(`enlargedControls`), subject to the state system.

This file defines the control space `𝒰 = L²(0, T; H¹(Ω)) ∩ H¹(0, T; (H¹(Ω))')` and its norm, the
sets `𝒰_ad ⊆ 𝒰̃`, the cost, local optimality, the critical cone and the derivative of the
control-to-costate map. It proves that `𝒰_ad ⊆ 𝒰̃`, that the `L¹` bounds of `𝒰_ad` and `𝒰̃` imply
the mean constraint (3.3) (`meanConstraint_of_mem_admissible`, `meanConstraint_of_mem_enlarged`),
and that the cost is nonnegative and jointly convex. The
existence and optimality theorems are in
`WantedExt.Biology.CancerGenomics.CahnHilliardDarcyControlWanted`.

## References

* M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, "Optimal distributed control for a
  Cahn-Hilliard-Darcy system with mass sources, unmatched viscosities and singular potential",
  arXiv:2308.01569v3 (2024), <https://arxiv.org/abs/2308.01569>: Section 3.2, (3.20),
  Definition 3.1, (4.1), Definition 4.1, Proposition 6.2 and Definition 6.2. Published version:
  ESAIM Control Optim. Calc. Var. 30 (2024), 52, <https://doi.org/10.1051/cocv/2024041>.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CahnHilliardDarcyControl

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
open Domains.Biology.CancerGenomics.CahnHilliardDarcy

variable (M : Model)

/-- **Control space `𝒰`.** The controls `R ∈ L²(0, T; H¹(Ω))` (`MemLqSobolev`) with
`‖∂ₜR‖_{L²(0,T;(H¹(Ω))')} < ∞` in the sense of `dualTimeDerivNorm`, modelling
`𝒰 = L²(0, T; H¹(Ω)) ∩ H¹(0, T; (H¹(Ω))')`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, "Optimal distributed control for a
Cahn-Hilliard-Darcy system with mass sources, unmatched viscosities and singular potential",
arXiv:2308.01569v3 (2024), Section 3.2. -/
def controlSpace : Set (ℝ → E 2 → ℝ) :=
  {R | MemLqSobolev 2 1 2 M.T M.Ω.carrier R ∧ dualTimeDerivNorm M.T M.Ω.carrier R < ⊤}

/-- **Norm of the control space.**
`‖R‖_𝒰 = ‖R‖_{L²(0,T;H¹(Ω))} + ‖∂ₜR‖_{L²(0,T;(H¹(Ω))')}` (`l2H1Norm`, `dualTimeDerivNorm`).

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
3.2. -/
noncomputable def controlNorm (R : ℝ → E 2 → ℝ) : ℝ≥0∞ :=
  l2H1Norm M.T M.Ω.carrier R + dualTimeDerivNorm M.T M.Ω.carrier R

/-- **Mass budget (3.20).** `r₀ = (1 - 2δ₀ - |φ̄₀|) |Ω|`, where `φ̄₀` is the spatial mean of the
initial datum and `|Ω|` the area of the domain.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (3.20). -/
noncomputable def massBudget (φ₀ : E 2 → ℝ) (δ₀ : ℝ) : ℝ :=
  (1 - 2 * δ₀ - |spatialMean M.Ω.carrier φ₀|) * (volume M.Ω.carrier).toReal

/-- **Admissible controls `𝒰_ad`.** For a radius `r₁`, a margin `δ₀` and bounds `R_min`, `R_max`
(the source takes `r₁ > 0` and `R_min ≤ R_max` in `L^∞(Q)`):
`𝒰_ad = {R ∈ 𝒰 ∩ L^∞(Q) | ‖R‖_𝒰 ≤ r₁, ‖R‖_{L¹(Q)} ≤ r₀, R_min ≤ R ≤ R_max a.e. in Q}`, with
`r₀ = (1 - 2δ₀ - |φ̄₀|) |Ω|` (`massBudget`).

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024),
Definition 3.1. -/
def admissibleControls (φ₀ : E 2 → ℝ) (r₁ δ₀ : ℝ) (Rmin Rmax : ℝ → E 2 → ℝ) :
    Set (ℝ → E 2 → ℝ) :=
  {R | R ∈ controlSpace M ∧ MemLp (Function.uncurry R) ⊤ (volume.restrict M.Q) ∧
    controlNorm M R ≤ ENNReal.ofReal r₁ ∧
    eLpNorm (Function.uncurry R) 1 (volume.restrict M.Q) ≤ ENNReal.ofReal (massBudget M φ₀ δ₀) ∧
    ∀ᵐ q ∂volume.restrict M.Q, Rmin q.1 q.2 ≤ R q.1 q.2 ∧ R q.1 q.2 ≤ Rmax q.1 q.2}

/-- **Enlarged control set `𝒰̃`.**
`𝒰̃ = {R ∈ 𝒰 ∩ L^∞(Q) | ‖R‖_𝒰 < 2 r₁, ‖R‖_{L¹(Q)} < r₀ + δ₀ |Ω|}`, with
`r₀ = (1 - 2δ₀ - |φ̄₀|) |Ω|` (`massBudget`).

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
3.2. -/
def enlargedControls (φ₀ : E 2 → ℝ) (r₁ δ₀ : ℝ) : Set (ℝ → E 2 → ℝ) :=
  {R | R ∈ controlSpace M ∧ MemLp (Function.uncurry R) ⊤ (volume.restrict M.Q) ∧
    controlNorm M R < ENNReal.ofReal (2 * r₁) ∧
    eLpNorm (Function.uncurry R) 1 (volume.restrict M.Q) <
      ENNReal.ofReal (massBudget M φ₀ δ₀ + δ₀ * (volume M.Ω.carrier).toReal)}

/-- **Tracking cost (4.1).**
`J(φ, R) = α₁/2 ‖φ(T) - φ_Ω‖²_{L²(Ω)} + α₂/2 ‖φ - φ_Q‖²_{L²(Q)} + β/2 ‖R‖²_{L²(Q)}`, with each
squared norm written as an integral.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (4.1). -/
noncomputable def cost (α₁ α₂ β : ℝ) (φΩ : E 2 → ℝ) (φQ φ R : ℝ → E 2 → ℝ) : ℝ :=
  α₁ / 2 * (∫ x in M.Ω.carrier, (φ M.T x - φΩ x) ^ 2) +
    α₂ / 2 * (∫ q in M.Q, (φ q.1 q.2 - φQ q.1 q.2) ^ 2) + β / 2 * ∫ q in M.Q, R q.1 q.2 ^ 2

/-- **Locally optimal control.** `R* ∈ 𝒰_ad` is locally optimal in the sense of `𝒰` when, for some
`λ > 0`, `J(φ*, R*) ≤ J(φ, R)` for every `R ∈ 𝒰_ad` with `‖R - R*‖_𝒰 ≤ λ`, where `φ*` and `φ` are
the phase fields of strong solutions for `R*` and `R`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024),
Definition 4.1(2). -/
def IsLocallyOptimal (S : ℝ → E 2 → ℝ) (φ₀ : E 2 → ℝ) (α₁ α₂ β : ℝ) (φΩ : E 2 → ℝ)
    (φQ : ℝ → E 2 → ℝ) (Uad : Set (ℝ → E 2 → ℝ)) (Rs : ℝ → E 2 → ℝ) : Prop :=
  Rs ∈ Uad ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ R ∈ Uad, controlNorm M (R - Rs) ≤ ENNReal.ofReal lam →
    ∀ ss s : State, M.IsStrongSolution S Rs φ₀ ss → M.IsStrongSolution S R φ₀ s →
      cost M α₁ α₂ β φΩ φQ ss.φ Rs ≤ cost M α₁ α₂ β φΩ φQ s.φ R

/-- **Critical cone (Definition 6.2).** For a control `R*` with costate `ρ*`, `C(R*)` is the set
of `h ∈ 𝒰 ∩ L^∞(Q)` such that, almost everywhere in `Q`, `h = 0` where `ρ* + β R* ≠ 0`, `h ≥ 0`
where `ρ* + β R* = 0` and `R* = R_min`, and `h ≤ 0` where `ρ* + β R* = 0` and `R* = R_max`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024),
Definition 6.2, (6.27). -/
def criticalCone (β : ℝ) (Rmin Rmax Rs ρs : ℝ → E 2 → ℝ) : Set (ℝ → E 2 → ℝ) :=
  {h | h ∈ controlSpace M ∧ MemLp (Function.uncurry h) ⊤ (volume.restrict M.Q) ∧
    ∀ᵐ q ∂volume.restrict M.Q,
      (ρs q.1 q.2 + β * Rs q.1 q.2 ≠ 0 → h q.1 q.2 = 0) ∧
      (ρs q.1 q.2 + β * Rs q.1 q.2 = 0 → Rs q.1 q.2 = Rmin q.1 q.2 → 0 ≤ h q.1 q.2) ∧
      (ρs q.1 q.2 + β * Rs q.1 q.2 = 0 → Rs q.1 q.2 = Rmax q.1 q.2 → h q.1 q.2 ≤ 0)}

/-- **Directional derivative of the control-to-costate map.** `ρ̃` is the derivative at `R`, in
the direction `h`, of the map `R ↦ ρ` sending a control to the costate of its adjoint state: for
some `ε₀ > 0`, every control `R + ε h` with `|ε| < ε₀` has a strong solution and an adjoint state,
and for every such choice of states `s ε` and adjoint states `a ε`,
`‖(ρ_{R+εh} - ρ_R)/ε - ρ̃‖_{L²(Q)} → 0` as `ε → 0`, `ε ≠ 0`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024),
Definition 6.1 and Proposition 6.2. -/
def HasCostateDirDeriv (S : ℝ → E 2 → ℝ) (φ₀ : E 2 → ℝ) (α₁ α₂ : ℝ) (φΩ : E 2 → ℝ)
    (φQ R h ρ' : ℝ → E 2 → ℝ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
    (∀ ε : ℝ, |ε| < ε₀ → ∃ (s : State) (a : Adjoint),
      M.IsStrongSolution S (R + ε • h) φ₀ s ∧ M.IsAdjointState α₁ α₂ φΩ φQ s a) ∧
    ∀ (s : ℝ → State) (a : ℝ → Adjoint), (∀ ε : ℝ, |ε| < ε₀ →
      M.IsStrongSolution S (R + ε • h) φ₀ (s ε) ∧ M.IsAdjointState α₁ α₂ φΩ φQ (s ε) (a ε)) →
      Tendsto (fun ε : ℝ => eLpNorm (fun q : ℝ × E 2 =>
          ((a ε).ρ q.1 q.2 - (a 0).ρ q.1 q.2) / ε - ρ' q.1 q.2) 2 (volume.restrict M.Q))
        (𝓝[≠] 0) (𝓝 0)

/-! ### Properties of the control problem -/

/-- **`𝒰_ad ⊆ 𝒰̃`.** For `r₁ > 0`, `δ₀ > 0` and `r₀ ≥ 0`, every admissible control lies in the
enlarged set: `‖R‖_𝒰 ≤ r₁ < 2 r₁` and `‖R‖_{L¹(Q)} ≤ r₀ < r₀ + δ₀ |Ω|`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section
3.2. -/
theorem admissibleControls_subset_enlargedControls {φ₀ : E 2 → ℝ} {r₁ δ₀ : ℝ}
    {Rmin Rmax : ℝ → E 2 → ℝ} (hr₁ : 0 < r₁) (hδ₀ : 0 < δ₀) (hr₀ : 0 ≤ massBudget M φ₀ δ₀) :
    admissibleControls M φ₀ r₁ δ₀ Rmin Rmax ⊆ enlargedControls M φ₀ r₁ δ₀ := by
  rintro R ⟨hU, hinf, hnorm, hL1, -⟩
  have hΩ := ENNReal.toReal_pos M.Ω.volume_carrier_pos.ne' M.Ω.volume_carrier_lt_top.ne
  refine ⟨hU, hinf, hnorm.trans_lt ?_, hL1.trans_lt ?_⟩
  · exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  · exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)

private theorem volume_restrict_Q :
    volume.restrict M.Q =
      (volume.restrict (Ioo 0 M.T)).prod (volume.restrict M.Ω.carrier) := by
  rw [Model.Q, cylinder, Measure.prod_restrict]
  rfl

/-- **Accumulated mean of a control.** For `R ∈ L¹(Q)` and `t ∈ [0, T]`,
`|∫₀ᵗ R̄(τ) dτ| ≤ |Ω|⁻¹ ‖R‖_{L¹(Q)}`, where `R̄(τ)` is the spatial mean of `R(τ)`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), the
constraint (3.3) and the choice (3.20) of `r₀` and `r̃₀`. -/
theorem abs_integral_spatialMean_le {R : ℝ → E 2 → ℝ}
    (hR : Integrable (Function.uncurry R) (volume.restrict M.Q)) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    |∫ τ in 0..t, spatialMean M.Ω.carrier (R τ)| ≤
      (volume M.Ω.carrier).toReal⁻¹ *
        (eLpNorm (Function.uncurry R) 1 (volume.restrict M.Q)).toReal := by
  set c := (volume M.Ω.carrier).toReal⁻¹ with hc_def
  have hc : 0 ≤ c := inv_nonneg.2 ENNReal.toReal_nonneg
  have hR' : Integrable (Function.uncurry R)
      ((volume.restrict (Ioo 0 M.T)).prod (volume.restrict M.Ω.carrier)) := by
    rwa [← volume_restrict_Q M]
  have hnorm : (eLpNorm (Function.uncurry R) 1 (volume.restrict M.Q)).toReal =
      ∫ τ in Ioo 0 M.T, ∫ x in M.Ω.carrier, |R τ x| := by
    rw [eLpNorm_one_eq_lintegral_eNorm hR.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hR.aestronglyMeasurable,
      volume_restrict_Q M, integral_prod _ hR'.norm]
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs]
  have hint : IntegrableOn (fun τ => ∫ x in M.Ω.carrier, |R τ x|) (Ioo 0 M.T) :=
    hR'.integral_norm_prod_left
  have hint' : IntegrableOn (fun τ => ∫ x in M.Ω.carrier, |R τ x|) (Ioc 0 M.T) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hint
  rw [hnorm, ← integral_Ioc_eq_integral_Ioo]
  calc |∫ τ in 0..t, spatialMean M.Ω.carrier (R τ)|
      ≤ ∫ τ in 0..t, |spatialMean M.Ω.carrier (R τ)| :=
        intervalIntegral.abs_integral_le_integral_abs ht.1
    _ = ∫ τ in Ioc 0 t, |spatialMean M.Ω.carrier (R τ)| := intervalIntegral.integral_of_le ht.1
    _ ≤ ∫ τ in Ioc 0 t, c * ∫ x in M.Ω.carrier, |R τ x| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun τ => abs_nonneg _) ?_
          (ae_of_all _ fun τ => ?_)
        · exact IntegrableOn.mono_set (hint'.const_mul c) (Ioc_subset_Ioc_right ht.2)
        · simp only [spatialMean, abs_mul, ← hc_def, abs_of_nonneg hc]
          exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) hc
    _ ≤ ∫ τ in Ioc 0 M.T, c * ∫ x in M.Ω.carrier, |R τ x| := by
        refine setIntegral_mono_set (hint'.const_mul c)
          (ae_of_all _ fun τ => mul_nonneg hc (integral_nonneg fun x => abs_nonneg _)) ?_
        exact ae_of_all _ fun x hx => Ioc_subset_Ioc_right ht.2 hx
    _ = c * ∫ τ in Ioc 0 M.T, ∫ x in M.Ω.carrier, |R τ x| := integral_const_mul _ _

/-- **The `L¹` bound of `𝒰̃` gives the mean constraint with margin `δ₀`.** If `R ∈ 𝒰̃`, so that
`‖R‖_{L¹(Q)} < r₀ + δ₀ |Ω|` with `r₀ = (1 - 2δ₀ - |φ̄₀|) |Ω|`, then
`|φ̄₀ + ∫₀ᵗ R̄(τ) dτ| ≤ 1 - δ₀` for all `t ∈ [0, T]`, where `v̄` is the spatial mean over `Ω`: the
constraint (3.3) holds with `δ₀`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (3.3),
(3.20) and Section 3.2. -/
theorem meanConstraint_of_mem_enlarged {φ₀ : E 2 → ℝ} {r₁ δ₀ : ℝ} {R : ℝ → E 2 → ℝ}
    (hR : R ∈ enlargedControls M φ₀ r₁ δ₀) : M.MeanConstraint φ₀ R δ₀ := by
  obtain ⟨-, -, -, hL1⟩ := hR
  have hint : Integrable (Function.uncurry R) (volume.restrict M.Q) :=
    memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
      (hL1.trans ENNReal.ofReal_lt_top))
  intro t ht
  have hb := abs_integral_spatialMean_le M hint ht
  have hΩ := ENNReal.toReal_pos M.Ω.volume_carrier_pos.ne' M.Ω.volume_carrier_lt_top.ne
  have hlt := ENNReal.toReal_lt_of_lt_ofReal hL1
  have hc : 0 ≤ (volume M.Ω.carrier).toReal⁻¹ := inv_nonneg.2 hΩ.le
  have key : (volume M.Ω.carrier).toReal⁻¹ *
      (massBudget M φ₀ δ₀ + δ₀ * (volume M.Ω.carrier).toReal) =
      1 - δ₀ - |spatialMean M.Ω.carrier φ₀| := by
    unfold massBudget
    field_simp
    ring
  calc |spatialMean M.Ω.carrier φ₀ + ∫ τ in 0..t, spatialMean M.Ω.carrier (R τ)|
      ≤ |spatialMean M.Ω.carrier φ₀| + |∫ τ in 0..t, spatialMean M.Ω.carrier (R τ)| :=
        abs_add_le _ _
    _ ≤ |spatialMean M.Ω.carrier φ₀| + (volume M.Ω.carrier).toReal⁻¹ *
        (massBudget M φ₀ δ₀ + δ₀ * (volume M.Ω.carrier).toReal) := by
        gcongr
        exact hb.trans (mul_le_mul_of_nonneg_left hlt.le hc)
    _ = 1 - δ₀ := by rw [key]; ring

/-- **The `L¹` bound of `𝒰_ad` gives the mean constraint with margin `2δ₀`.** If `R ∈ 𝒰_ad` and
`r₀ = (1 - 2δ₀ - |φ̄₀|) |Ω| ≥ 0`, then `|φ̄₀ + ∫₀ᵗ R̄(τ) dτ| ≤ 1 - 2δ₀` for all `t ∈ [0, T]`, where
`v̄` is the spatial mean over `Ω`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (3.20)
and Definition 3.1. -/
theorem meanConstraint_of_mem_admissible {φ₀ : E 2 → ℝ} {r₁ δ₀ : ℝ}
    {Rmin Rmax R : ℝ → E 2 → ℝ} (hr₀ : 0 ≤ massBudget M φ₀ δ₀)
    (hR : R ∈ admissibleControls M φ₀ r₁ δ₀ Rmin Rmax) : M.MeanConstraint φ₀ R (2 * δ₀) := by
  obtain ⟨-, -, -, hL1, -⟩ := hR
  have hint : Integrable (Function.uncurry R) (volume.restrict M.Q) :=
    memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
      (hL1.trans_lt ENNReal.ofReal_lt_top))
  intro t ht
  have hb := abs_integral_spatialMean_le M hint ht
  have hΩ := ENNReal.toReal_pos M.Ω.volume_carrier_pos.ne' M.Ω.volume_carrier_lt_top.ne
  have hle := ENNReal.toReal_le_of_le_ofReal hr₀ hL1
  have hc : 0 ≤ (volume M.Ω.carrier).toReal⁻¹ := inv_nonneg.2 hΩ.le
  have key : (volume M.Ω.carrier).toReal⁻¹ * massBudget M φ₀ δ₀ =
      1 - 2 * δ₀ - |spatialMean M.Ω.carrier φ₀| := by
    unfold massBudget
    field_simp
  calc |spatialMean M.Ω.carrier φ₀ + ∫ τ in 0..t, spatialMean M.Ω.carrier (R τ)|
      ≤ |spatialMean M.Ω.carrier φ₀| + |∫ τ in 0..t, spatialMean M.Ω.carrier (R τ)| :=
        abs_add_le _ _
    _ ≤ |spatialMean M.Ω.carrier φ₀| + (volume M.Ω.carrier).toReal⁻¹ * massBudget M φ₀ δ₀ := by
        gcongr
        exact hb.trans (mul_le_mul_of_nonneg_left hle hc)
    _ = 1 - 2 * δ₀ := by rw [key]; ring

/-- **The tracking cost is nonnegative** for nonnegative weights `α₁, α₂, β`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), proof of
Theorem 4.1. -/
theorem cost_nonneg {α₁ α₂ β : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hβ : 0 ≤ β) (φΩ : E 2 → ℝ)
    (φQ φ R : ℝ → E 2 → ℝ) : 0 ≤ cost M α₁ α₂ β φΩ φQ φ R := by
  unfold cost
  have h1 : 0 ≤ ∫ x in M.Ω.carrier, (φ M.T x - φΩ x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ ∫ q in M.Q, (φ q.1 q.2 - φQ q.1 q.2) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h3 : 0 ≤ ∫ q in M.Q, R q.1 q.2 ^ 2 := integral_nonneg fun _ => sq_nonneg _
  positivity

private theorem integral_sq_convex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∫ x, ((1 - θ) * f x + θ * g x) ^ 2 ∂μ ≤
      (1 - θ) * ∫ x, f x ^ 2 ∂μ + θ * ∫ x, g x ^ 2 ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hf.integrable_sq.const_mul _) (hg.integrable_sq.const_mul _)]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    ((hf.integrable_sq.const_mul _).add (hg.integrable_sq.const_mul _)) (ae_of_all _ fun x => ?_)
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (f x - g x))]

/-- **The tracking cost is jointly convex.** For nonnegative weights, `θ ∈ [0, 1]` and
`(φᵢ, Rᵢ)` with `φᵢ(T) - φ_Ω ∈ L²(Ω)`, `φᵢ - φ_Q ∈ L²(Q)` and `Rᵢ ∈ L²(Q)`,
`J((1 - θ)(φ₁, R₁) + θ (φ₂, R₂)) ≤ (1 - θ) J(φ₁, R₁) + θ J(φ₂, R₂)`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (4.1)
and the beginning of Section 5. -/
theorem cost_convex {α₁ α₂ β : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hβ : 0 ≤ β)
    {φΩ : E 2 → ℝ} {φQ φ₁ φ₂ R₁ R₂ : ℝ → E 2 → ℝ}
    (hT₁ : MemLp (fun x => φ₁ M.T x - φΩ x) 2 (volume.restrict M.Ω.carrier))
    (hT₂ : MemLp (fun x => φ₂ M.T x - φΩ x) 2 (volume.restrict M.Ω.carrier))
    (hQ₁ : MemLp (fun q : ℝ × E 2 => φ₁ q.1 q.2 - φQ q.1 q.2) 2 (volume.restrict M.Q))
    (hQ₂ : MemLp (fun q : ℝ × E 2 => φ₂ q.1 q.2 - φQ q.1 q.2) 2 (volume.restrict M.Q))
    (hR₁ : MemLp (Function.uncurry R₁) 2 (volume.restrict M.Q))
    (hR₂ : MemLp (Function.uncurry R₂) 2 (volume.restrict M.Q)) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) :
    cost M α₁ α₂ β φΩ φQ ((1 - θ) • φ₁ + θ • φ₂) ((1 - θ) • R₁ + θ • R₂) ≤
      (1 - θ) * cost M α₁ α₂ β φΩ φQ φ₁ R₁ + θ * cost M α₁ α₂ β φΩ φQ φ₂ R₂ := by
  have e1 : ∀ x, ((1 - θ) • φ₁ + θ • φ₂) M.T x - φΩ x =
      (1 - θ) * (φ₁ M.T x - φΩ x) + θ * (φ₂ M.T x - φΩ x) := by
    intro x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : ∀ q : ℝ × E 2, ((1 - θ) • φ₁ + θ • φ₂) q.1 q.2 - φQ q.1 q.2 =
      (1 - θ) * (φ₁ q.1 q.2 - φQ q.1 q.2) + θ * (φ₂ q.1 q.2 - φQ q.1 q.2) := by
    intro q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e3 : ∀ q : ℝ × E 2, ((1 - θ) • R₁ + θ • R₂) q.1 q.2 =
      (1 - θ) * R₁ q.1 q.2 + θ * R₂ q.1 q.2 := by
    intro q
    simp
  have i1 := integral_sq_convex hT₁ hT₂ h0 h1
  have i2 := integral_sq_convex hQ₁ hQ₂ h0 h1
  have i3 := integral_sq_convex hR₁ hR₂ h0 h1
  simp only [cost, e1, e2, e3]
  simp only [Function.uncurry] at i3
  have j1 := mul_le_mul_of_nonneg_left i1 (by positivity : (0 : ℝ) ≤ α₁ / 2)
  have j2 := mul_le_mul_of_nonneg_left i2 (by positivity : (0 : ℝ) ≤ α₂ / 2)
  have j3 := mul_le_mul_of_nonneg_left i3 (by positivity : (0 : ℝ) ≤ β / 2)
  linear_combination j1 + j2 + j3

end Domains.Biology.CancerGenomics.CahnHilliardDarcyControl
