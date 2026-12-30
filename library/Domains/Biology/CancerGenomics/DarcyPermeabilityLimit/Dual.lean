/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Nonlinear
import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
import MathlibExt.Probability.Distributions.GaussianL2Limit
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# The dual time derivatives at zero velocity

Use one coefficient for the test value and one for each first partial. Continuity on the
product of four spatial `L²` spaces gives a common exceptional set for the elliptic identities
and a countable collection of tests computing the dual norm.
-/

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates (mixedDeriv_single)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MeasureTheory Filter Topology TopologicalSpace Set
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Domains.Biology.CancerGenomics.DarcyPermeabilityLimit

local notation "X" => E 3
local notation "Field3" => ℝ → X → ℝ
local notation "Idx" => Fin 3 → ℕ
local notation "J" => Option (Fin 3)
local notation "Form" => J → Field3

variable {Ω : Set X} {T : ℝ} {ζ : X → ℝ} {D : Idx → X → ℝ} {A B : Form}

local notation "τ" => volume.restrict (Ioo 0 T)
local notation "σ" => volume.restrict Ω
local notation "Q" => Measure.prod τ σ

/-- The value of a spatial test in slot `none` and its specified first derivative in slot
`some i`. -/
@[expose] public def slot (ζ : X → ℝ) (D : Idx → X → ℝ) (j : J) : X → ℝ :=
  j.elim ζ (fun i => D (Pi.single i 1))

/-- The spatial integral of a zeroth-order coefficient times a test function plus the three
first-order coefficients times its specified first derivatives, evaluated at time `t`. -/
@[expose] public noncomputable def formValue (Ω : Set X) (A : Form) (t : ℝ) (ζ : X → ℝ)
    (D : Idx → X → ℝ) : ℝ := ∫ x in Ω, ∑ j, A j t x * slot ζ D j x

private theorem slot_mem (h : IsSobolevWitness 1 2 Ω ζ D) (j : J) : MemLp (slot ζ D j) 2 σ := by
  cases j with
  | none => exact h.1
  | some i => exact (h.2 (Pi.single i 1) (by simp)).1

private noncomputable def testData (h : IsSobolevWitness 1 2 Ω ζ D) : J → Lp ℝ 2 σ :=
  fun j => (slot_mem h j).toLp (slot ζ D j)

private noncomputable def evaluate {t : ℝ} (h : ∀ j, MemLp (A j t) 2 σ)
    (p : J → Lp ℝ 2 σ) : ℝ := ∑ j, ⟪(h j).toLp (A j t), p j⟫

private theorem continuous_evaluate {t : ℝ} (h : ∀ j, MemLp (A j t) 2 σ) :
    Continuous (evaluate h) :=
  continuous_finsetSum _ fun j _ => continuous_const.inner (continuous_apply j)

private theorem evaluate_eq {t : ℝ} (ha : ∀ j, MemLp (A j t) 2 σ) (h : IsSobolevWitness 1 2 Ω ζ D) :
    evaluate ha (testData h) = formValue Ω A t ζ D := by
  have hi (j) (_ : j ∈ Finset.univ) : Integrable (fun x => A j t x * slot ζ D j x) σ :=
    (ha j).integrable_mul (slot_mem h j)
  rw [evaluate, formValue, integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(ha j).coeFn_toLp, (slot_mem h j).coeFn_toLp] with x hx hy
  simp [testData, hx, hy, mul_comm]

private theorem extend_test (hΩ : IsBoundedC3Domain Ω) {s : Set (J → Lp ℝ 2 σ)} (hs : IsClosed s)
    (h : ∀ φ : X → ℝ, ∀ (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
      testData (smooth_witness Ω 2 hφ hc) ∈ s) (hζ : IsSobolevWitness 1 2 Ω ζ D) :
    testData hζ ∈ s := by
  obtain ⟨S, -, hs'⟩ := smooth_approximation hΩ
  obtain ⟨hc, hv, hd⟩ := hs' ζ D hζ
  let ht := fun n => smooth_witness Ω 2 (hc n).1 (hc n).2
  refine hs.mem_of_tendsto (f := fun n => testData (ht n)) (b := atTop)
    (tendsto_pi_nhds.mpr ?_) (Eventually.of_forall fun n => h _ (hc n).1 (hc n).2)
  intro j
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => slot_mem (ht n) j) _
    (slot_mem hζ j)).mpr ?_
  cases j with
  | none => exact hv
  | some i => simpa only [slot, Option.elim_some, mixedDeriv_single] using hd i

/-- On a bounded three-dimensional `C³` domain, two forms with square-integrable spatial
coefficient slices at almost every time agree simultaneously on all `H¹` tests at almost
every time if they agree almost everywhere for each smooth compactly supported ambient test.
The time measure is Lebesgue measure on `(0,T)`. -/
public theorem extend_forms (hΩ : IsBoundedC3Domain Ω)
    (ha : ∀ᵐ t ∂τ, ∀ j, MemLp (A j t) 2 σ) (hb : ∀ᵐ t ∂τ, ∀ j, MemLp (B j t) 2 σ)
    (he : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ᵐ t ∂τ, formValue Ω A t φ (fun m => mixedDeriv m φ) =
        formValue Ω B t φ (fun m => mixedDeriv m φ)) :
    ∀ᵐ t ∂τ, ∀ (ζ : X → ℝ) (D : Idx → X → ℝ), IsSobolevWitness 1 2 Ω ζ D →
      formValue Ω A t ζ D = formValue Ω B t ζ D := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let I := {φ : X → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}
  let F := fun i : I => testData (smooth_witness Ω 2 i.property.1 i.property.2)
  obtain ⟨s, hs, hsub, hd⟩ := exists_countable_dense_subset (range F)
  have H : ∀ᵐ t ∂τ, ∀ p ∈ s, ∀ (h₁ : ∀ j, MemLp (A j t) 2 σ) (h₂ : ∀ j, MemLp (B j t) 2 σ),
      evaluate h₁ p = evaluate h₂ p := by
    refine (ae_ball_iff hs).mpr fun p hp => ?_
    obtain ⟨i, rfl⟩ := hsub hp
    filter_upwards [he i.val i.property.1 i.property.2] with t ht h₁ h₂
    simpa only [F, evaluate_eq] using ht
  filter_upwards [ha, hb, H] with t h₁ h₂ ht ζ D hζ
  rw [← evaluate_eq h₁ hζ, ← evaluate_eq h₂ hζ]
  refine extend_test hΩ (isClosed_eq (continuous_evaluate h₁) (continuous_evaluate h₂)) ?_ hζ
  intro φ hφ hc
  exact closure_minimal (fun p hp => ht p hp h₁ h₂)
    (isClosed_eq (continuous_evaluate h₁) (continuous_evaluate h₂))
    (hd (mem_range_self (f := F) ⟨φ, hφ, hc⟩))

/-! ### The norm of the action on tests -/

/-- The action of a time-dependent form on a spatial test. Use a chosen `H¹` witness if
there is one and return zero otherwise. On open sets the choice does not affect the value. -/
public noncomputable def dualAction (Ω : Set X) (A : Form) (t : ℝ) (ζ : X → ℝ) : ℝ := by
  classical
  exact if h : ∃ D, IsSobolevWitness 1 2 Ω ζ D then formValue Ω A t ζ h.choose else 0

/-- On an open set, a form acts on an `H¹` test by the same spatial integral for every
choice of its derivative witnesses, at every time. -/
public theorem dualAction_eq (ho : IsOpen Ω) (A : Form) (t : ℝ) (h : IsSobolevWitness 1 2 Ω ζ D) :
    dualAction Ω A t ζ = formValue Ω A t ζ D := by
  classical
  have hex : ∃ P, IsSobolevWitness 1 2 Ω ζ P := ⟨D, h⟩
  rw [dualAction, dite_eq_left hex]
  have he (j : J) : slot ζ hex.choose j =ᵐ[σ] slot ζ D j := by
    cases j with
    | none => exact EventuallyEq.rfl
    | some i =>
      have h₁ := hex.choose_spec.2 (Pi.single i 1) (by simp)
      have h₂ := h.2 (Pi.single i 1) (by simp)
      refine ae_eq_of_test ho h₁.1 h₂.1 (fun φ hφ => ?_)
      have H := (h₁.2.2.2 φ hφ).symm.trans (h₂.2.2.2 φ hφ)
      simpa [slot] using H
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact Finset.sum_congr rfl fun j _ => congrArg (A j t x * ·) (hx j)

/-- On a bounded three-dimensional `C³` domain, if all four coefficient fields are square
integrable on the cylinder over `(0,T)`, then at almost every time all four spatial slices
are square integrable. -/
public theorem form_slices (hΩ : IsBoundedC3Domain Ω)
    (ha : ∀ j, MemLp (Function.uncurry (A j)) 2 Q) :
    ∀ᵐ t ∂τ, ∀ j, MemLp (A j t) 2 σ := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  refine ae_all_iff.mpr fun j => ?_
  filter_upwards [(ha j).aestronglyMeasurable.prodMk_left, (ha j).integrable_sq.prod_right_ae]
    with t ht ht'
  exact (memLp_two_iff_integrable_sq ht).mpr ht'

private theorem action_integrable (hΩ : IsBoundedC3Domain Ω)
    (ha : ∀ j, MemLp (Function.uncurry (A j)) 2 Q) (h : IsSobolevWitness 1 2 Ω ζ D) :
    Integrable (fun t => dualAction Ω A t ζ) τ := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  simp_rw [dualAction_eq hΩ.2.2.1 A _ h]
  have hi (j) (_ : j ∈ Finset.univ) :
      Integrable (fun y => A j y.1 y.2 * slot ζ D j y.2) Q :=
    (ha j).integrable_mul ((slot_mem h j).comp_snd τ)
  exact (integrable_finsetSum _ hi).integral_prod_left

private theorem dual_measurable (hΩ : IsBoundedC3Domain Ω)
    (ha : ∀ j, MemLp (Function.uncurry (A j)) 2 Q) :
    AEStronglyMeasurable (fun t => dualNorm 2 Ω (fun φ _ => dualAction Ω A t φ)) τ := by
  classical
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let U := {p : J → Lp ℝ 2 σ | ∃ (φ : X → ℝ) (P : Idx → X → ℝ)
    (h : IsSobolevWitness 1 2 Ω φ P), witnessSobolevNorm 1 2 Ω P ≤ 1 ∧ testData h = p}
  obtain ⟨s, hs, hsub, hd⟩ := exists_countable_dense_subset U
  have : Countable s := hs.to_subtype
  choose φ P hw hb he using fun i : s => hsub i.property
  let F := fun i t => ‖dualAction Ω A t (φ i)‖ₑ
  have hm (i) : AEMeasurable (F i) τ := (action_integrable hΩ ha (hw i)).aemeasurable.eNorm
  refine (AEMeasurable.iSup hm).aestronglyMeasurable.congr ?_
  filter_upwards [form_slices hΩ ha] with t ht
  apply le_antisymm
  · refine iSup_le fun i => ?_
    exact le_iSup_of_le (φ i) (le_iSup_of_le (P i) (le_iSup_of_le (hw i)
      (le_iSup_of_le (hb i) le_rfl)))
  · refine iSup_le fun ψ => iSup_le fun R => iSup_le fun hR => iSup_le fun h₁ => ?_
    have hc : IsClosed {p | ‖evaluate ht p‖ₑ ≤ ⨆ i, F i t} :=
      isClosed_le (continuous_evaluate ht).eNorm continuous_const
    have hle : s ⊆ {p | ‖evaluate ht p‖ₑ ≤ ⨆ i, F i t} := by
      intro p hp
      let i : s := ⟨p, hp⟩
      change ‖evaluate ht i.val‖ₑ ≤ _
      rw [← he i, evaluate_eq, ← dualAction_eq hΩ.2.2.1 A t (hw i)]
      exact le_iSup (fun j => F j t) i
    change ‖dualAction Ω A t ψ‖ₑ ≤ _
    rw [dualAction_eq hΩ.2.2.1 A t hR, ← evaluate_eq ht hR]
    exact closure_minimal hle hc (hd (show testData hR ∈ U from ⟨ψ, R, hR, h₁, rfl⟩))

private theorem dual_le (ho : IsOpen Ω) {t : ℝ} (ha : ∀ j, MemLp (A j t) 2 σ) :
    dualNorm 2 Ω (fun φ _ => dualAction Ω A t φ) ≤ ∑ j, eLpNorm (A j t) 2 σ := by
  refine iSup_le fun φ => iSup_le fun P => iSup_le fun h => iSup_le fun hb => ?_
  have hP (m : Idx) (hm : m ∈ multiIndices 3 1) : eLpNorm (P m) 2 σ ≤ 1 :=
    (Finset.single_le_sum (f := fun i => eLpNorm (P i) 2 σ) (fun _ _ => zero_le) hm).trans hb
  have hn (j) : eLpNorm (slot φ P j) 2 σ ≤ 1 := by
    cases j with
    | none =>
      change eLpNorm φ 2 σ ≤ 1
      rw [← eLpNorm_congr_ae (witness_zero ho h)]
      exact hP 0 (by simp [multiIndices, Fintype.mem_piFinset])
    | some i =>
      refine hP (Pi.single i 1) ?_
      rw [multiIndices, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j => ?_, by simp⟩
      by_cases hj : j = i <;> simp [hj]
  change ‖dualAction Ω A t φ‖ₑ ≤ _
  rw [dualAction_eq ho A t h, formValue, integral_finsetSum _
    (f := fun j x => A j t x * slot φ P j x) (fun j _ => (ha j).integrable_mul (slot_mem h j))]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_eNorm_le_eLpNorm_one.trans ?_)
  exact (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := A j t) (f := slot φ P j)
    (p := 2) (q := 2) zero_lt_one).trans (mul_le_of_le_one_right' (hn j))

/-- On a bounded three-dimensional `C³` domain, four square-integrable cylinder coefficients
define an action on `H¹` tests whose witness dual norm lies in `L²` in time on `(0,T)`. -/
public theorem dual_mem (hΩ : IsBoundedC3Domain Ω) (ha : ∀ j, MemLp (Function.uncurry (A j)) 2 Q) :
    MemLp (fun t => dualNorm 2 Ω (fun φ _ => dualAction Ω A t φ)) 2 τ := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  have hm (j) (_ : j ∈ Finset.univ) : MemLp (fun t => eLpNorm (A j t) 2 σ) 2 τ := by
    have h := (ha j).eLpNorm_lt_top
    rw [cylinder_norm_eq (ha j).aestronglyMeasurable (by norm_num) (by simp)] at h
    exact h
  refine lt_of_le_of_lt (eLpNorm_mono_eNorm_ae (dual_measurable hΩ ha) ?_)
    (memLp_finsetSum Finset.univ hm).eLpNorm_lt_top
  filter_upwards [form_slices hΩ ha] with t ht using dual_le hΩ.2.2.1 ht

/-! ### Recovery of the time identities for all witnesses -/

variable {u : Field3} {u₀ : X → ℝ} {θ : ℝ → ℝ}

private theorem pair_tendsto (hΩ : IsBoundedC3Domain Ω) {φ : ℕ → X → ℝ}
    (hu : MemLp (Function.uncurry u) 2 Q) (hθ : MemLp θ ⊤ τ)
    (hm : ∀ n, MemLp (φ n) 2 σ) (hζ : MemLp ζ 2 σ)
    (ht : Tendsto (fun n => eLpNorm (φ n - ζ) 2 σ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, θ t * (∫ x in Ω, u t x * φ n x) ∂τ) atTop
      (𝓝 (∫ t, θ t * (∫ x in Ω, u t x * ζ x) ∂τ)) := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  let F := fun z : ℝ × X => θ z.1 * u z.1 z.2
  have hF : MemLp F 2 Q := (hθ.comp_fst σ).mul hu
  let v := fun (g : X → ℝ) (z : ℝ × X) => g z.2
  have e {g : X → ℝ} (hg : MemLp g 2 σ) : (∫ z, F z * v g z ∂Q) =
      ∫ t, θ t * (∫ x in Ω, u t x * g x) ∂τ := by
    rw [integral_prod (fun z => F z * v g z) (hF.integrable_mul (hg.comp_snd τ))]
    simp only [F, v, mul_assoc, integral_const_mul]
  have hl : Tendsto (fun n => eLpNorm (v (φ n) - v ζ) 2 Q) atTop (𝓝 0) := by
    have hfin : (volume.restrict (Ioo 0 T)) univ ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
    have H := ENNReal.Tendsto.mul_const ht (.inr hfin)
    rw [zero_mul] at H
    refine H.congr' (Eventually.of_forall fun n => ?_)
    have hh : MemLp (v (φ n) - v ζ) 2 Q := ((hm n).comp_snd τ).sub (hζ.comp_snd τ)
    dsimp only
    rw [cylinder_norm_eq hh.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]
    exact (eLpNorm_const' (eLpNorm (φ n - ζ) 2 σ) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simp) (μ := τ)).symm
  have H := ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm
    («X» := fun _ => F) (Z := fun n => v (φ n)) (fun _ => hF) (fun n => (hm n).comp_snd τ)
    hF (hζ.comp_snd τ) (by simp) hl
  rw [← e hζ]
  exact H.congr' (Eventually.of_forall fun n => e (hm n))

private theorem integral_form (hΩ : IsBoundedC3Domain Ω)
    (ha : ∀ j, MemLp (Function.uncurry (A j)) 2 Q) (hθ : MemLp θ ⊤ τ)
    (h : IsSobolevWitness 1 2 Ω ζ D) :
    (∫ t, θ t * formValue Ω A t ζ D ∂τ) =
      ∑ j, ∫ t, θ t * (∫ x in Ω, A j t x * slot ζ D j x) ∂τ := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  have hi (j) (_ : j ∈ Finset.univ) :
      Integrable (fun t => θ t * ∫ x in Ω, A j t x * slot ζ D j x) τ :=
    hθ.integrable_mul (memLp_one_iff_integrable.mpr
      (((ha j).integrable_mul ((slot_mem h j).comp_snd τ)).integral_prod_left))
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  filter_upwards [form_slices hΩ ha] with t ht
  simp only [formValue, integral_finsetSum _ (f := fun j x => A j t x * slot ζ D j x)
    (fun j _ => (ht j).integrable_mul (slot_mem h j)), Finset.mul_sum]

private theorem form_tendsto (hΩ : IsBoundedC3Domain Ω)
    (ha : ∀ j, MemLp (Function.uncurry (A j)) 2 Q) (hθ : MemLp θ ⊤ τ)
    (h : IsSobolevWitness 1 2 Ω ζ D) {φ : ℕ → X → ℝ}
    (hm : ∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n))
    (ht : Tendsto (fun n => eLpNorm (φ n - ζ) 2 σ) atTop (𝓝 0))
    (hd : ∀ i : Fin 3, Tendsto (fun n => eLpNorm (partialDeriv i (φ n) - D (Pi.single i 1)) 2 σ)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, θ t * formValue Ω A t (φ n) (fun m => mixedDeriv m (φ n)) ∂τ) atTop
      (𝓝 (∫ t, θ t * formValue Ω A t ζ D ∂τ)) := by
  have hw (n) := smooth_witness Ω 2 (hm n).1 (hm n).2
  rw [integral_form hΩ ha hθ h]
  have he (j : J) (_ : j ∈ Finset.univ) := pair_tendsto hΩ (ha j) hθ
    (fun n => slot_mem (hw n) j) (slot_mem h j) (by
      cases j with
      | none => exact ht
      | some i => simpa only [slot, Option.elim_some, mixedDeriv_single] using hd i)
  exact (tendsto_finsetSum _ he).congr'
    (Eventually.of_forall fun n => (integral_form hΩ ha hθ (hw n)).symm)

/-- On a bounded three-dimensional `C³` domain and a finite time interval, suppose a field
and all four form coefficients are square integrable on the cylinder and the initial datum
is square integrable on the domain. If the weak time identity holds for every compactly
supported smooth ambient spatial test and every smooth compact time test supported below
`T`, the form gives a weak time derivative in `L²` with values in the dual of `H¹`, including
the given initial value. -/
public theorem time_derivative_of_smooth (hΩ : IsBoundedC3Domain Ω)
    (hu : MemLp (Function.uncurry u) 2 Q) (h₀ : MemLp u₀ 2 σ)
    (ha : ∀ j, MemLp (Function.uncurry (A j)) 2 Q)
    (he : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Iio T →
        -(∫ t in Ioo 0 T, deriv θ t * ∫ x in Ω, u t x * φ x) - θ 0 * (∫ x in Ω, u₀ x * φ x) =
          ∫ t in Ioo 0 T, θ t * formValue Ω A t φ (fun m => mixedDeriv m φ)) :
    IsWeakTimeDerivDual 2 2 Ω T u u₀ (dualAction Ω A) := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  refine ⟨h₀, ?_, ?_, ?_, fun _ _ h => (action_integrable hΩ ha h).aestronglyMeasurable,
    dual_mem hΩ ha, ?_⟩
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hu.aestronglyMeasurable
  · filter_upwards [hu.aestronglyMeasurable.prodMk_left, hu.integrable_sq.prod_right_ae]
      with t ht ht'
    exact (memLp_two_iff_integrable_sq ht).mpr ht'
  · have h : MemLp (fun t => eLpNorm (u t) 2 σ) 2 τ := by
      have h := hu.eLpNorm_lt_top
      rw [cylinder_norm_eq hu.aestronglyMeasurable (by norm_num) (by simp)] at h
      exact h
    exact h.mono_exponent (by norm_num)
  intro ζ D hζ θ hθ hc hs
  obtain ⟨S, -, hS⟩ := smooth_approximation hΩ
  obtain ⟨hm, ht, hd⟩ := hS ζ D hζ
  have htest (n) : MemLp (S n ζ) 2 σ := (hm n).1.continuous.memLp_of_hasCompactSupport (hm n).2
  have hinit := ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm
    («X» := fun _ => u₀) (Z := fun n => S n ζ) (fun _ => h₀) htest h₀ hζ.1 (by simp) ht
  have hleft := (pair_tendsto hΩ hu
    ((hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv) htest hζ.1 ht).neg.sub
      (hinit.const_mul (θ 0))
  have hright := form_tendsto hΩ ha (hθ.continuous.memLp_of_hasCompactSupport hc) hζ
    (φ := fun n => S n ζ) hm ht hd
  simp_rw [dualAction_eq hΩ.2.2.1 A _ hζ]
  exact tendsto_nhds_unique (hleft.congr' (Eventually.of_forall fun n =>
    he (S n ζ) (hm n).1 (hm n).2 θ hθ hc hs)) hright

end Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
