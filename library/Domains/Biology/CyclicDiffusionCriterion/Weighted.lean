/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Rates
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Weighted populations

The same calculation covers a single species on a two-species face and a product with
positive powers on the interior. No log of an absent species enters the fluctuation bound.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal

variable {d : KolmogorovData} {P : Kernel State Trajectory} {S : Finset (Fin 3)}
  {l : Lyapunov d} {G : Set Trajectory} {w : Ambient} {x : State}

/-- The product of the three population densities raised to the specified real powers. -/
@[expose] public def product (w : Ambient) (x : State) : ℝ := ∏ i, (x i : ℝ) ^ w i

/-- The weighted sum of the three invasion rates. -/
@[expose] public def score (d : KolmogorovData) (w : Ambient) (ν : ProbabilityMeasure State) : ℝ :=
  ∑ i, w i * invasionRate d ν i

/-- Nonnegative weights, zero off the set of species `S`. -/
@[expose] public def Supported (S : Finset (Fin 3)) (w : Ambient) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ i, i ∉ S → w i = 0

/-- Nonnegative powers give a continuous product on the closed orthant. -/
public theorem continuous_product (hw : ∀ i, 0 ≤ w i) : Continuous (product w) := by
  refine continuous_finsetProd _ fun i _ => ?_
  exact (Real.continuous_rpow_const (hw i)).comp
    (show Continuous (fun x : State => (x i : ℝ)) by fun_prop)

/-- On the exact face, supported weights give a positive product. -/
public theorem Supported.pos (hw : Supported S w) (hx : x ∈ Face.states S) :
    0 < product w x := by
  refine Finset.prod_pos fun i _ => ?_
  by_cases hi : i ∈ S
  · exact Real.rpow_pos_of_pos (NNReal.coe_pos.mpr ((hx i).mpr hi)) _
  simp [hw.2 _ hi]

/-- The logarithm of the product is the weighted sum of log populations on the face
when the weights are supported there. -/
public theorem Supported.log_eq (hw : Supported S w) (hx : x ∈ Face.states S) :
    log (product w x) = ∑ i, w i * log (x i : ℝ) := by
  have h (i : Fin 3) (_ : i ∈ Finset.univ) : (x i : ℝ) ^ w i ≠ 0 := by
    by_cases hi : i ∈ S
    · exact (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr ((hx i).mpr hi)) _).ne'
    simp [hw.2 _ hi]
  rw [product, Real.log_prod h]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · exact Real.log_rpow (NNReal.coe_pos.mpr ((hx i).mpr hi)) _
  simp [hw.2 _ hi]

/-- Under the standing assumptions, for supported weights, the log product increment
divided by time converges to the score of a weak occupation limit along good paths at times
tending to infinity. -/
public theorem Good.score_limit (h : Good l P S G) (hd : StandingAssumptions d)
    (hw : Supported S w) {ω : ℕ → Trajectory} {t : ℕ → ℝ≥0} {ν : ProbabilityMeasure State}
    (hg : ∀ n, ω n ∈ G) (ht : Tendsto t atTop atTop)
    (hv : Tendsto (fun n => occupationMeasure (ω n) (t n)) atTop (𝓝 ν)) :
    Tendsto (fun n => (log (product w (ω n (t n))) - log (product w (ω n 0))) / (t n : ℝ))
      atTop (𝓝 (score d w ν)) := by
  have he (i : Fin 3) (_ : i ∈ Finset.univ) : Tendsto
      (fun n => w i * (logChange i (ω n) (t n) / (t n : ℝ))) atTop
      (𝓝 (w i * invasionRate d ν i)) := by
    by_cases hi : i ∈ S
    · exact (h.log_limit hd hg ht hv hi).const_mul _
    simp [hw.2 _ hi]
  refine (tendsto_finsetSum Finset.univ he).congr fun n => ?_
  rw [hw.log_eq (h.face _ (hg n) _), hw.log_eq (h.face _ (hg n) 0),
    ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub, mul_div_assoc]; rfl

private theorem early_bound (h : Good l P S G) (hd : StandingAssumptions d)
    (T : ℝ≥0) {i : Fin 3} (hi : i ∈ S) :
    ∃ M : ℝ, ∀ ω ∈ G, ∀ t ≤ T, logChange i ω t ≤ M := by
  obtain ⟨B, hB, hb⟩ := avg_bound hd h.start h.power_error
  obtain ⟨D, _, he⟩ := h.coord_error i hi 1 one_pos
  obtain ⟨C, hc, _, hg, _⟩ := noise_bound d
  have hc' := zero_le_one.trans hc
  refine ⟨D + T + C * (B * (1 + T)), ?_⟩
  intro ω hω t ht
  have hu := (le_abs_self _).trans (he ω hω t)
  have eq (r : ℝ) : generator d (fun z => log (z i)) (ω r.toNNReal) =
      correctedGrowth d i (ω r.toNNReal) :=
    (coordinate_test d i ((h.face _ hω r.toNNReal i).mpr hi)).1
  simp only [fluctuation, eq, coordinates, one_mul] at hu
  let X := fun r : ℝ => ω r.toNNReal
  have cx : Continuous X := ω.continuous.comp continuous_real_toNNReal
  have limit := intervalIntegral.integral_mono_on (μ := volume) t.coe_nonneg
    (((corrected_continuous hd i).comp cx).intervalIntegrable _ _)
    ((((l.continuous_cost hd).comp cx).intervalIntegrable _ _).const_mul C) (fun r _ =>
      (le_abs_self _).trans ((hg (X r) i).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (zero_le_one.trans (growth_one d _))
          (weight_one l.hc l.ha _)) hc')))
  rw [intervalIntegral.integral_const_mul] at limit
  have h₁ := limit.trans (mul_le_mul_of_nonneg_left (hb ω hω t).2.1 hc')
  have h₂ : C * (B * (1 + (t : ℝ))) ≤ C * (B * (1 + T)) := by
    have := zero_le_one.trans hB
    gcongr
  simp only [Function.comp_apply, X] at h₁
  unfold logChange
  linarith only [hu, h₁, h₂, NNReal.coe_le_coe.mpr ht]

/-- For supported weights, the increase of the log product during a fixed finite interval
has a common upper bound over every good family under the standing assumptions. -/
public theorem Good.early (h : Good l P S G) (hd : StandingAssumptions d)
    (hw : Supported S w) (T : ℝ≥0) :
    ∃ M : ℝ, ∀ ω ∈ G, ∀ t ≤ T, log (product w (ω t)) - log (product w (ω 0)) ≤ M := by
  have hb (i : Fin 3) : ∃ M : ℝ, ∀ ω ∈ G, ∀ t ≤ T, w i * logChange i ω t ≤ M := by
    by_cases hi : i ∈ S
    · obtain ⟨M, hM⟩ := early_bound h hd T hi
      exact ⟨w i * M, fun ω hω t ht => mul_le_mul_of_nonneg_left (hM ω hω t ht) (hw.1 i)⟩
    exact ⟨0, by simp [hw.2 i hi]⟩
  choose M hM using hb
  refine ⟨∑ i, M i, ?_⟩
  intro ω hω t ht
  rw [hw.log_eq (h.face _ hω t), hw.log_eq (h.face _ hω 0), ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [← mul_sub]; exact hM i ω hω t ht

end WantedExt.Biology.StochasticRockPaperScissorsWanted
