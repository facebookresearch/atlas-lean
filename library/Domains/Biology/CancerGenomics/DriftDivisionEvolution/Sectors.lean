/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Trace
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp

/-! # Sector integrals and first moments of labelled configurations -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section

variable {u : LabelledConfig → ℝ} {n : ℕ}

private theorem sector_embedding (n : ℕ) :
    MeasurableEmbedding (Sigma.mk (β := fun k : ℕ => Fin k → ℝ) n) := by
  refine ⟨sigma_mk_injective,
    fun _ hs => MeasurableSpace.measurableSet_iInf.mp hs n, ?_⟩
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro j
  change MeasurableSet ((Sigma.mk (β := fun k : ℕ => Fin k → ℝ) j) ⁻¹'
    (Sigma.mk (β := fun k : ℕ => Fin k → ℝ) n '' s))
  by_cases h : n = j
  · subst j
    rwa [Set.preimage_image_eq _ sigma_mk_injective]
  · have he : (Sigma.mk (β := fun k : ℕ => Fin k → ℝ) j) ⁻¹'
        (Sigma.mk (β := fun k : ℕ => Fin k → ℝ) n '' s) = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro _ ⟨x, _, e⟩
      exact h (congrArg Sigma.fst e)
    rw [he]
    exact MeasurableSet.empty

private theorem sector_coefficient (n : ℕ) :
    (n.factorial : ℝ≥0∞)⁻¹ ≠ 0 ∧ (n.factorial : ℝ≥0∞)⁻¹ ≠ ⊤ := by
  rw [ENNReal.inv_ne_zero, ENNReal.inv_ne_top]
  exact ⟨ENNReal.natCast_ne_top _, by exact_mod_cast Nat.factorial_ne_zero n⟩

/-- An almost-everywhere assertion for Lebesgue–Poisson measure is equivalent to the
corresponding assertion almost everywhere in every sector. -/
public theorem ae_sectors {p : LabelledConfig → Prop} :
    (∀ᵐ γ ∂lebesguePoisson, p γ) ↔ ∀ n, ∀ᵐ x ∂sector n, p ⟨n, x⟩ := by
  rw [lebesguePoisson, Measure.ae_sum_iff]
  refine forall_congr' fun n => ?_
  rw [(sector_embedding n).ae_map_iff, ae_iff, ae_iff, smul_apply, smul_eq_mul,
    mul_eq_zero, or_iff_right (sector_coefficient n).1]

/-- The signed integral over a single sector including its reciprocal factorial. -/
@[expose] public def sectorIntegral (u : LabelledConfig → ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∫ x, u ⟨n, x⟩ ∂sector n

private theorem sectorIntegral_eq (u : LabelledConfig → ℝ) (n : ℕ) :
    (∫ γ, u γ ∂Measure.map (Sigma.mk (β := fun k : ℕ => Fin k → ℝ) n)
      (((n.factorial : ℝ≥0∞)⁻¹) • sector n)) = sectorIntegral u n := by
  rw [(sector_embedding n).integral_map, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  rfl

/-- Integrability on the full space is sectorwise integrability and summability of the
absolute sector integrals. -/
public theorem integrable_sectors : Integrable u lebesguePoisson ↔
    (∀ n, Integrable (fun x => u ⟨n, x⟩) (sector n)) ∧
      Summable (sectorIntegral (fun γ => |u γ|)) := by
  rw [lebesguePoisson, integrable_sum_measure_iff]
  apply and_congr
  · refine forall_congr' fun n => ?_
    rw [(sector_embedding n).integrable_map_iff,
      integrable_smul_measure (sector_coefficient n).1 (sector_coefficient n).2]
    rfl
  · simp only [Real.norm_eq_abs]
    exact iff_of_eq (congrArg Summable (funext (sectorIntegral_eq (fun γ => |u γ|))))

/-- For an integrable function the factorial-weighted signed sector integrals sum to the
full integral. -/
public theorem hasSum_sectors (hu : Integrable u lebesguePoisson) :
    HasSum (sectorIntegral u) (∫ γ, u γ ∂lebesguePoisson) := by
  rw [lebesguePoisson] at hu ⊢
  rw [← funext (sectorIntegral_eq u)]
  exact hasSum_integral_measure hu

/-- Multiplication by the size on a nonempty sector removes one factor from the factorial. -/
public theorem sectorIntegral_size (u : LabelledConfig → ℝ) (k : ℕ) :
    sectorIntegral (fun γ => (γ.1 : ℝ) * u γ) (k + 1) =
      (k.factorial : ℝ)⁻¹ * ∫ x, u ⟨k + 1, x⟩ ∂sector (k + 1) := by
  simp only [sectorIntegral, integral_const_mul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp

/-- The configuration size is measurable. -/
public theorem measurable_size : Measurable (fun γ : LabelledConfig => (γ.1 : ℝ)) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro k
  exact (show Measurable (fun _ : Fin k → ℝ => (k : ℝ)) from measurable_const) hs

/-- The configuration weight is measurable for all real parameters. -/
public theorem measurable_weight (σ α : ℝ) : Measurable (weight σ α) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro k
  have hc : Continuous (fun x : Fin k → ℝ => weight σ α ⟨k, x⟩) := by
    simp only [weight]
    exact continuous_const.add (continuous_finsetSum
      (f := fun i (x : Fin k → ℝ) => Real.exp (-(α * x i))) Finset.univ (fun _ _ => by fun_prop))
  exact hc.measurable hs

/-- For a nonnegative size coefficient, the weight is at least one. -/
public theorem one_le_weight {σ : ℝ} (hσ : 0 ≤ σ) (α : ℝ) (γ : LabelledConfig) :
    1 ≤ weight σ α γ := by
  unfold weight
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

private theorem weighted_integrable_iff {w : LabelledConfig → ℝ} (hw : Measurable w)
    (hn : ∀ γ, 0 ≤ w γ) (hu : AEStronglyMeasurable u lebesguePoisson) :
    (∫⁻ γ, ENNReal.ofReal (w γ) * ‖u γ‖ₑ ∂lebesguePoisson) ≠ ⊤ ↔
      Integrable (fun γ => w γ * u γ) lebesguePoisson := by
  have he (γ) : ‖w γ * u γ‖ₑ = ENNReal.ofReal (w γ) * ‖u γ‖ₑ := by
    rw [eNorm_mul, Real.eNorm_eq_ofReal (hn γ)]
  simp only [Integrable, hasFiniteIntegral_iff_eNorm, he, lt_top_iff_ne_top]
  exact ⟨fun h => ⟨hw.aestronglyMeasurable.mul hu, h⟩, And.right⟩

/-- For an integrable density and positive death rate the moment condition is equivalent to
integrability after multiplication by the size. -/
public theorem finiteMoment_iff_size {m : ℝ} (hm : 0 < m) (hu : Integrable u lebesguePoisson) :
    HasFiniteMoment m u ↔ Integrable (fun γ => (γ.1 : ℝ) * u γ) lebesguePoisson := by
  let w (γ : LabelledConfig) := 1 + m * (γ.1 : ℝ)
  have hw : Measurable w := measurable_const.add (measurable_const.mul measurable_size)
  have hn (γ) : 0 ≤ w γ := by unfold w; positivity
  refine (weighted_integrable_iff hw hn hu.aestronglyMeasurable).trans ?_
  constructor
  · intro h
    convert ((h.sub hu).const_mul m⁻¹) using 1
    ext γ
    simp only [Pi.sub_apply, w]
    field_simp
    ring
  · intro h
    convert hu.add (h.const_mul m) using 1
    ext γ
    simp only [Pi.add_apply, w]
    ring

/-- A finite weighted norm is equivalent to integrability of the weight times the function,
provided its size coefficient is nonnegative and the function is a.e. measurable. -/
public theorem weightedNorm_ne_top_iff {σ α : ℝ} (hσ : 0 ≤ σ)
    (hu : AEStronglyMeasurable u lebesguePoisson) :
    weightedNorm σ α u ≠ ⊤ ↔ Integrable (fun γ => weight σ α γ * u γ) lebesguePoisson := by
  exact weighted_integrable_iff (measurable_weight σ α)
    (fun γ => zero_le_one.trans (one_le_weight hσ α γ)) hu

/-- For integrable data with finite first moment at a positive death rate, all weights with
nonnegative parameters give integrable products by `weightedNorm_lt_top`. -/
public theorem integrable_weight {m σ α : ℝ} (hm : 0 < m) (hσ : 0 ≤ σ) (hα : 0 ≤ α)
    (hu : Integrable u lebesguePoisson) (hf : HasFiniteMoment m u) :
    Integrable (fun γ => weight σ α γ * u γ) lebesguePoisson :=
  (weightedNorm_ne_top_iff hσ hu.aestronglyMeasurable).mp (weightedNorm_lt_top hm hα hf).ne

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
