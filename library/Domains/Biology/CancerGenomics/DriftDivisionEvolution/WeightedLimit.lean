/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Residual
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Passage of positive weighted bounds to limits in the ordinary norm -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section
local notation "P" => lebesguePoisson

variable {σ α c : ℝ} {x : StateSpace} {f : ℕ → StateSpace}

/-- Nonnegativity of states is closed under sequential limits in `L¹` by
`Lp.coeFn_nonneg` and `ge_of_tendsto`. -/
public theorem positive_limit (ht : Tendsto f atTop (𝓝 x)) (hp : ∀ n, IsPositive (f n)) :
    IsPositive x := by
  exact (Lp.coeFn_nonneg x).mpr (ge_of_tendsto ht (Eventually.of_forall fun n =>
    (Lp.coeFn_nonneg (f n)).mp (hp n)))

/-- Nonnegative scalar multiples preserve positive data, and their weighted mass scales by
the same scalar. -/
public theorem PositiveData.smul (hx : PositiveData σ α x) (hc : 0 ≤ c) :
    PositiveData σ α (c • x : StateSpace) ∧
      weightedMass σ α (c • x : StateSpace) = c * weightedMass σ α x := by
  have h : PositiveData σ α (c • (x : LabelledConfig → ℝ)) := by
    refine ⟨hx.integrable.const_mul c, ?_, ?_, ?_⟩
    · rw [mul_smul_comm]
      exact hx.weighted.const_mul c
    · filter_upwards [hx.nonneg] with γ h using mul_nonneg hc h
    · intro k e
      filter_upwards [hx.symm k e] with z hz using congrArg (c • ·) hz
  refine ⟨h.congr (Lp.coeFn_smul c x).symm, ?_⟩
  rw [weightedMass_congr σ α (Lp.coeFn_smul c x)]
  unfold weightedMass
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun γ => mul_left_comm (weight σ α γ) c (x γ))

private theorem weightedNorm_eq_integral (hs : 0 ≤ σ) (α : ℝ) (x : StateSpace) :
    weightedNorm σ α x = ∫⁻ γ, ‖weight σ α γ * x γ‖ₑ ∂P := by
  apply lintegral_congr
  intro γ
  rw [eNorm_mul, Real.eNorm_eq_ofReal (zero_le_one.trans (one_le_weight hs α γ))]

/-- For positive data with `σ ≥ 0`, the weighted norm is the nonnegative extended real
associated with the weighted mass. -/
public theorem PositiveData.weightedNorm_eq (hx : PositiveData σ α x) (hs : 0 ≤ σ) :
    weightedNorm σ α x = ENNReal.ofReal (weightedMass σ α x) := by
  have hi : Integrable (fun γ => weight σ α γ * x γ) P := hx.weighted
  rw [weightedNorm_eq_integral hs, ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  apply congrArg ENNReal.ofReal
  apply integral_congr_ae
  filter_upwards [hx.nonneg] with γ hγ
  exact (Real.norm_eq_abs _).trans
    (abs_of_nonneg (mul_nonneg (zero_le_one.trans (one_le_weight hs α γ)) hγ))

private theorem weighted_fatou (hs : 0 ≤ σ) (ht : Tendsto f atTop (𝓝 x))
    {b : ℕ → ℝ} {B : ℝ} (hb : Tendsto b atTop (𝓝 B))
    (h : ∀ n, weightedNorm σ α (f n) ≤ ENNReal.ofReal (b n)) :
    weightedNorm σ α x ≤ ENNReal.ofReal B := by
  obtain ⟨s, hs', hseq⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  let g (n : ℕ) (γ : LabelledConfig) := ‖weight σ α γ * f (s n) γ‖ₑ
  have hg (n) : AEMeasurable (g n) P :=
    ((measurable_weight σ α).aestronglyMeasurable.mul (Lp.aestronglyMeasurable (f (s n)))).eNorm
  have hi (n) : (∫⁻ γ, g n γ ∂P) ≤ ENNReal.ofReal (b (s n)) := by
    rw [← weightedNorm_eq_integral hs α (f (s n))]
    exact h (s n)
  rw [weightedNorm_eq_integral hs]
  calc
    _ = ∫⁻ γ, liminf (fun n => g n γ) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hseq] with γ hγ
      exact ((hγ.const_mul (weight σ α γ)).eNorm.liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ γ, g n γ ∂P) atTop := lintegral_liminf_le' hg
    _ ≤ liminf (fun n => ENNReal.ofReal (b (s n))) atTop :=
      liminf_le_liminf (Eventually.of_forall hi)
    _ = _ := (ENNReal.tendsto_ofReal (hb.comp hs'.tendsto_atTop)).liminf_eq

/-- If positive data converge in `L¹` and their weighted masses are bounded above by a
convergent real sequence, the limit is positive data and satisfies the limiting bound
for nonnegative size coefficient. -/
public theorem positiveData_limit (hs : 0 ≤ σ) (ht : Tendsto f atTop (𝓝 x))
    (hp : ∀ n, PositiveData σ α (f n)) {b : ℕ → ℝ} {B : ℝ} (hb : Tendsto b atTop (𝓝 B))
    (h : ∀ n, weightedMass σ α (f n) ≤ b n) :
    PositiveData σ α x ∧ weightedMass σ α x ≤ B := by
  have he := weighted_fatou (α := α) hs ht hb fun n => by
    rw [(hp n).weightedNorm_eq hs]
    exact ENNReal.ofReal_le_ofReal (h n)
  have hi := (weightedNorm_ne_top_iff hs (Lp.aestronglyMeasurable x)).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)
  have hx : PositiveData σ α x := ⟨L1.integrable_coeFn x, hi,
    positive_limit ht (fun n => (hp n).nonneg),
    symmetricSpace_closed.mem_of_tendsto ht (Eventually.of_forall fun n => (hp n).symm)⟩
  have hB : 0 ≤ B := ge_of_tendsto hb (Eventually.of_forall fun n =>
    (PositiveData.mass_nonneg (hp n) hs).trans (h n))
  rw [hx.weightedNorm_eq hs] at he
  exact ⟨hx, (ENNReal.ofReal_le_ofReal_iff hB).mp he⟩

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
