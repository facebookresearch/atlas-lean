/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SpatialMutationModelTendstoInDistributionWaitingTimeFast

/-!
# Tests for the waiting time limit when later mutations are fast

Uses of
`WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted.tendstoInDistribution_waitingTime_fast`:
for `k = 2` and `k = 3` under the abstract hypotheses; on the concrete rates `μ_1 = 1/(N+1)` and
`μ_i = N + 1` for `i ≥ 2` in dimension `1` with speed `1`, where all asymptotic hypotheses are
checked, so `N/(N+1) σ_k` converges in distribution to `Exp(1)`; with the limit realised as the
identity under `Exp(1)`; and through the continuous map `x ↦ exp(-x)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.CancerGenomics.SpatialMutationModel
open WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted

namespace DomainsTest.Biology.CancerGenomics.SpatialMutationModelTendstoInDistributionWaitingTimeFast

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ} {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ}

/-- Two mutations: `N μ_1 σ_2 → Exp(1)`. -/
example (hd : 1 ≤ d) (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hM : IsSpatialMutationModel P d μ η) (hinc : AsympIncreasing μ)
    (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    (hsweep : MuchGreater (fun N => μ N 2) (sweepThreshold d α μ))
    (hW : HasLaw W (expMeasure 1) P') :
    TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * μ N 1 * waitingTime α η N 2 ω) atTop W
      (fun _ => P) P' :=
  tendstoInDistribution_waitingTime_fast hd hα hμ hM hinc hfill hsweep le_rfl hW

/-- Three mutations: `N μ_1 σ_3 → Exp(1)`. -/
example (hd : 1 ≤ d) (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hM : IsSpatialMutationModel P d μ η) (hinc : AsympIncreasing μ)
    (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    (hsweep : MuchGreater (fun N => μ N 2) (sweepThreshold d α μ))
    (hW : HasLaw W (expMeasure 1) P') :
    TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * μ N 1 * waitingTime α η N 3 ω) atTop W
      (fun _ => P) P' :=
  tendstoInDistribution_waitingTime_fast hd hα hμ hM hinc hfill hsweep (by norm_num) hW

/-- Through the continuous map `x ↦ exp(-x)`: `exp(-N μ_1 σ_k) → exp(-W)` in distribution. -/
example (hd : 1 ≤ d) (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hM : IsSpatialMutationModel P d μ η) (hinc : AsympIncreasing μ)
    (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    (hsweep : MuchGreater (fun N => μ N 2) (sweepThreshold d α μ)) {k : ℕ} (hk : 2 ≤ k)
    (hW : HasLaw W (expMeasure 1) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω => Real.exp (-((N : ℝ) * μ N 1 * waitingTime α η N k ω))) atTop
      (fun ω' => Real.exp (-W ω')) (fun _ => P) P' := by
  have h := TendstoInDistribution.continuous_comp (g := fun x : ℝ => Real.exp (-x))
    (by fun_prop) (tendstoInDistribution_waitingTime_fast hd hα hμ hM hinc hfill hsweep hk hW)
  exact h

end Abstract

/-! ### Concrete rates in dimension `1` -/

/-- The rates `μ_1 = 1/(N+1)` and `μ_i = N + 1` for `i ≠ 1`. -/
noncomputable def rate (N i : ℕ) : ℝ := if i = 1 then 1 / ((N : ℝ) + 1) else (N : ℝ) + 1

theorem rate_one (N : ℕ) : rate N 1 = 1 / ((N : ℝ) + 1) := by simp [rate]

theorem rate_of_ne {i : ℕ} (hi : i ≠ 1) (N : ℕ) : rate N i = (N : ℝ) + 1 := by simp [rate, hi]

theorem rate_pos (N i : ℕ) (_ : 1 ≤ i) : 0 < rate N i := by
  unfold rate
  split_ifs <;> positivity

/-- The concrete rates increase asymptotically: every ratio `μ_i / μ_{i+1}` with `i ≥ 1` is at most
`1`. -/
theorem rate_asympIncreasing : AsympIncreasing rate := by
  intro i hi
  refine isBoundedUnder_of ⟨1, fun N => ?_⟩
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  change rate N i / rate N (i + 1) ≤ 1
  rw [rate_of_ne (by omega : i + 1 ≠ 1) N, div_le_one hN]
  rcases eq_or_ne i 1 with rfl | hi1
  · rw [rate_one, div_le_iff₀ hN]
    nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  · rw [rate_of_ne hi1]

/-- `μ_1 ≫ α / N²` for `α = 1`: the ratio is `N² / (N + 1) ≥ N - 1`. -/
theorem rate_fill : MuchGreater (fun N => rate N 1) (fillingThreshold 1 fun _ => 1) := by
  unfold MuchGreater
  refine tendsto_atTop_mono (fun N => ?_)
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  simp only [fillingThreshold, rate_one, Nat.cast_one]
  rw [show ((1 : ℝ) + 1) / 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    div_div_eq_mul_div, div_one, one_div_mul_eq_div, le_div_iff₀ hN]
  nlinarith

/-- `μ_2 ≫ (N μ_1)² / α` for `α = 1`: the ratio is at least `N + 1` once `N ≥ 1`. -/
theorem rate_sweep : MuchGreater (fun N => rate N 2) (sweepThreshold 1 (fun _ => 1) rate) := by
  unfold MuchGreater
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hq : ((N : ℝ) * (1 / ((N : ℝ) + 1))) ^ 2 ≤ 1 := by
    rw [mul_one_div, div_pow, div_le_one (by positivity)]
    nlinarith
  have h0 : 0 < ((N : ℝ) * (1 / ((N : ℝ) + 1))) ^ 2 := by positivity
  simp only [sweepThreshold, rate_one, rate_of_ne (by norm_num : (2 : ℕ) ≠ 1), one_pow,
    div_one]
  rw [le_div_iff₀ h0]
  nlinarith

section Concrete

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : ℕ → ℕ → Ω → Measure (SpaceTime 1)}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ}

/-- For the concrete rates with speed `1` in dimension `1`, `N/(N+1) σ_k → Exp(1)`. -/
theorem tendstoInDistribution_rate (hM : IsSpatialMutationModel P 1 rate η) {k : ℕ}
    (hk : 2 ≤ k) (hW : HasLaw W (expMeasure 1) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω => (N : ℝ) / ((N : ℝ) + 1) * waitingTime (fun _ => 1) η N k ω) atTop W
      (fun _ => P) P' := by
  have h := tendstoInDistribution_waitingTime_fast le_rfl (fun _ => one_pos) rate_pos hM
    rate_asympIncreasing rate_fill rate_sweep hk hW
  simpa only [rate_one, mul_one_div] using h

end Concrete

/-- `Exp(1)` is a probability measure. -/
theorem isProbabilityMeasure_expMeasure_one : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

attribute [local instance] isProbabilityMeasure_expMeasure_one

/-- The limit realised as the identity on `ℝ` under `Exp(1)`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℕ → ℕ → Ω → Measure (SpaceTime 1)} (hM : IsSpatialMutationModel P 1 rate η) :
    TendstoInDistribution
      (fun (N : ℕ) ω => (N : ℝ) / ((N : ℝ) + 1) * waitingTime (fun _ => 1) η N 2 ω) atTop id
      (fun _ => P) (expMeasure 1) :=
  tendstoInDistribution_rate hM le_rfl ⟨aemeasurable_id, Measure.map_id⟩

end DomainsTest.Biology.CancerGenomics.SpatialMutationModelTendstoInDistributionWaitingTimeFast
