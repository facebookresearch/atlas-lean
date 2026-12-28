/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.WrightFisherCriticalCurve

/-!
# Tests for the critical curve of the Wright–Fisher quasispecies

The sharp-peak landscape with master fitness `2` is run through the three regimes of
`WantedExt.Biology.WrightFisherClassDependent.tendsto_classProportionLaw_critical_curve`: beyond
the error threshold, below the critical curve although the error threshold is met, and above the
critical curve, where the master class keeps half of the population.
-/

open MeasureTheory Filter Topology
open WantedExt.Biology.WrightFisherClassDependent

namespace DomainsTest.Biology.Dynamics.WrightFisherCriticalCurve

/-- The sharp-peak landscape with master fitness `2`. -/
private def peak (k : ℕ) : ℝ := if k = 0 then 2 else 1

private theorem peak_pos (k : ℕ) : 0 < peak k := by unfold peak; split_ifs <;> norm_num

private theorem peak_zero : peak 0 = 2 := by simp [peak]

private theorem peak_of_pos {k : ℕ} (hk : 0 < k) : peak k = 1 := by simp [peak, hk.ne']

/-- The mutation probability along genomes of length `n + 1`, with `(n + 1) q → a`. -/
private noncomputable def rate (a : ℝ) (n : ℕ) : ℝ := a / (n + 1 + a)

/-- The theorem for the sharp peak along `ℓ = n + 1`, `m = N (n + 1)`, `q = a / (n + 1 + a)`. -/
private theorem sharp_peak {κ N : ℕ} (hκ : 2 ≤ κ) (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a)
    (μ : ∀ n : ℕ, ProbabilityMeasure (Occupancy (n + 1) (N * (n + 1))))
    (hμ : ∀ n, IsInvariantOccupancyLaw peak κ (n + 1) (N * (n + 1)) (rate a n) (μ n)) :
    (((N : ℝ) : EReal) * criticalExponent peak 0 a < (Real.log κ : EReal) → ∀ k : ℕ,
      Tendsto (fun n ↦ classProportionLaw (μ n) k) atTop (𝓝 (diracProba 0)) ∧
      Tendsto (fun n ↦ stationaryMeanProportion (μ n) k) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ stationaryVarianceProportion (μ n) k) atTop (𝓝 0)) ∧
    ((Real.log κ : EReal) < ((N : ℝ) : EReal) * criticalExponent peak 0 a → ∀ k : ℕ,
      Tendsto (fun n ↦ classProportionLaw (μ n) k) atTop
        (𝓝 (diracProba fun i : Fin (k + 1) ↦ mainFixedPoint peak 0 a i)) ∧
      Tendsto (fun n ↦ stationaryMeanProportion (μ n) k) atTop (𝓝 (mainFixedPoint peak 0 a k)) ∧
      Tendsto (fun n ↦ stationaryVarianceProportion (μ n) k) atTop (𝓝 0)) :=
  have hd : ∀ n : ℕ, 0 < (n : ℝ) + 1 + a := fun n ↦ by positivity
  have h0 : Tendsto (rate a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  tendsto_classProportionLaw_critical_curve κ hκ peak 0 peak_pos
    (fun k hk ↦ by rw [peak_of_pos hk, peak_zero]; norm_num) (by rw [peak_zero]; norm_num)
    (fun k hk ↦ peak_of_pos hk) a N ha (by exact_mod_cast hN) (fun n ↦ n + 1)
    (fun n ↦ N * (n + 1)) (rate a) (fun n ↦ by omega)
    (fun n ↦ Nat.mul_pos hN n.succ_pos)
    (fun n ↦ ⟨div_pos ha (hd n), by
      rw [rate, div_lt_one (hd n)]
      linarith [Nat.cast_nonneg (α := ℝ) n]⟩)
    (tendsto_add_atTop_nat 1)
    ((tendsto_add_atTop_nat 1).const_mul_atTop' hN) h0
    (by
      have h1 : Tendsto (fun n ↦ a - a * rate a n) atTop (𝓝 a) := by
        simpa using (h0.const_mul a).const_sub a
      refine h1.congr fun n ↦ ?_
      have h2 := (hd n).ne'
      rw [rate]
      push_cast
      field_simp
      ring)
    (by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp)
    μ hμ

/-! ### Beyond the error threshold -/

private theorem criticalExponent_log_three : criticalExponent peak 0 (Real.log 3) = 0 := by
  have h1 : Real.exp (-Real.log 3) = 1 / 3 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [criticalExponent, ite_eq_right]
  rw [MathlibExt.Biology.Dynamics.Quasispecies.masterEquilibrium_pos_iff
    (by rw [peak_zero]; norm_num), h1, peak_zero]
  norm_num

-- With `a = log 3 > log 2` every class with bounded index is lost, whatever the population size
-- per site `N` and the alphabet size `κ`.
example {κ N : ℕ} (hκ : 2 ≤ κ) (hN : 1 ≤ N)
    (μ : ∀ n : ℕ, ProbabilityMeasure (Occupancy (n + 1) (N * (n + 1))))
    (hμ : ∀ n, IsInvariantOccupancyLaw peak κ (n + 1) (N * (n + 1)) (rate (Real.log 3) n) (μ n))
    (k : ℕ) : Tendsto (fun n ↦ classProportionLaw (μ n) k) atTop (𝓝 (diracProba 0)) ∧
      Tendsto (fun n ↦ stationaryMeanProportion (μ n) k) atTop (𝓝 0) := by
  have h1 := (sharp_peak hκ hN (Real.log_pos (by norm_num)) μ hμ).1 (by
    rw [criticalExponent_log_three, mul_zero]
    exact_mod_cast Real.log_pos (by exact_mod_cast hκ)) k
  exact ⟨h1.1, h1.2.1⟩

/-! ### The fixed point for `exp (-a) = 3 / 4` -/

private theorem exp_neg_log : Real.exp (-Real.log (4 / 3)) = 3 / 4 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The coordinates of the fixed point, computed one after the other. -/
private noncomputable def coord (a : ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | i + 1 => (∑ h : Fin (i + 1), coord a h * peak h *
      (Real.exp (-a) * a ^ (i + 1 - h) / (i + 1 - h : ℕ).factorial)) * (4 / 3)

private theorem limitMap_zero (a : ℝ) (r : ℕ → ℝ) :
    limitMap peak 0 a r 0 = (1 + r 0)⁻¹ * (r 0 * 2 * Real.exp (-a)) := by
  simp only [limitMap, meanFitness, zero_add, Finset.sum_range_one, peak_zero, Nat.sub_self,
    pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  norm_num

private theorem limitMap_coord (i : ℕ) :
    limitMap peak 0 (Real.log (4 / 3)) (coord (Real.log (4 / 3))) i =
      coord (Real.log (4 / 3)) i := by
  cases i with
  | zero =>
    rw [limitMap_zero, exp_neg_log, coord]
    norm_num
  | succ i =>
    have h1 : meanFitness peak 0 (coord (Real.log (4 / 3))) = 3 / 2 := by
      simp only [meanFitness, zero_add, Finset.sum_range_one, peak_zero, coord]
      norm_num
    have h2 : ∑ h ∈ Finset.range (i + 1), coord (Real.log (4 / 3)) h * peak h *
        (Real.exp (-Real.log (4 / 3)) * Real.log (4 / 3) ^ (i + 1 - h) /
          (i + 1 - h : ℕ).factorial) = 3 / 4 * coord (Real.log (4 / 3)) (i + 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun h ↦ coord (Real.log (4 / 3)) h * peak h *
        (Real.exp (-Real.log (4 / 3)) * Real.log (4 / 3) ^ (i + 1 - h) /
          (i + 1 - h : ℕ).factorial)) (i + 1), coord]
      ring
    rw [limitMap, h1, Finset.sum_range_succ, h2, peak_of_pos i.succ_pos, Nat.sub_self, exp_neg_log]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one]
    ring

/-- The master class holds half of the population at the fixed point: this is
`(A 0 * exp (-a) - 1) / (A 0 - 1)`. -/
private theorem mainFixedPoint_half : mainFixedPoint peak 0 (Real.log (4 / 3)) 0 = 1 / 2 := by
  have hex : ∃ ρ : ℕ → ℝ, (∀ i, limitMap peak 0 (Real.log (4 / 3)) ρ i = ρ i) ∧ 0 < ρ 0 :=
    ⟨coord (Real.log (4 / 3)), limitMap_coord, by rw [coord]; norm_num⟩
  rw [mainFixedPoint, dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  have h3 := h1 0
  rw [limitMap_zero, exp_neg_log, inv_mul_eq_iff_eq_mul₀ (by linarith)] at h3
  have h4 : hex.choose 0 * (hex.choose 0 - 1 / 2) = 0 := by linear_combination -h3
  rcases mul_eq_zero.mp h4 with h | h <;> linarith

private theorem criticalExponent_eq : criticalExponent peak 0 (Real.log (4 / 3)) =
    quasipotential peak 0 (Real.log (4 / 3)) (fun _ ↦ 1 / 2) 0 := by
  rw [criticalExponent, ite_eq_left]
  · congr 1
    funext i
    rw [show (i : ℕ) = 0 by omega]
    exact mainFixedPoint_half
  · rw [MathlibExt.Biology.Dynamics.Quasispecies.masterEquilibrium_pos_iff
      (by rw [peak_zero]; norm_num), exp_neg_log, peak_zero]
    norm_num

private theorem truncatedLimitMap_apply (r : Fin (0 + 1) → ℝ) :
    truncatedLimitMap peak 0 (Real.log (4 / 3)) r 0 = (1 + r 0)⁻¹ * (r 0 * (3 / 2)) := by
  have h1 := limitMap_zero (Real.log (4 / 3)) fun h ↦ if hh : h < 0 + 1 then r ⟨h, hh⟩ else 0
  rw [exp_neg_log] at h1
  refine h1.trans ?_
  simp only [zero_add, zero_lt_one, dite_true, Fin.zero_eta]
  ring

private theorem oneStepCost_eq (r t : Fin (0 + 1) → ℝ) :
    oneStepCost peak 0 (Real.log (4 / 3)) r t =
      entropyTerm (t 0) ((1 + r 0)⁻¹ * (r 0 * (3 / 2))) +
        entropyTerm (1 - t 0) (1 - (1 + r 0)⁻¹ * (r 0 * (3 / 2))) := by
  have h1 : ∀ f : Fin (0 + 1) → EReal, ∑ i, f i = f 0 := fun f ↦ Fin.sum_univ_one f
  have h2 : ∀ f : Fin (0 + 1) → ℝ, ∑ i, f i = f 0 := fun f ↦ Fin.sum_univ_one f
  rw [oneStepCost, multinomialRate, h1, h2, h2, truncatedLimitMap_apply]

/-! ### Below the critical curve, above the error threshold -/

/-- The master class can be lost in a single step, at the cost `log 2`. -/
private theorem criticalExponent_le_log_two :
    criticalExponent peak 0 (Real.log (4 / 3)) ≤ ((Real.log 2 : ℝ) : EReal) := by
  rw [criticalExponent_eq]
  have h1 : oneStepCost peak 0 (Real.log (4 / 3)) (fun _ ↦ 1 / 2) 0 =
      ((Real.log 2 : ℝ) : EReal) := by
    rw [oneStepCost_eq]
    norm_num [entropyTerm]
  rw [← h1, quasipotential]
  refine iInf_le_of_le 0 ?_
  rw [pathCost]
  refine iInf_le_of_le ![fun _ ↦ 1 / 2, 0] (iInf_le_of_le rfl (iInf_le_of_le rfl
    (iInf_le_of_le (fun j ↦ ?_) (le_of_eq ?_))))
  · fin_cases j
    · refine ⟨fun _ ↦ by norm_num, ?_⟩
      norm_num
    · refine ⟨fun _ ↦ le_rfl, ?_⟩
      norm_num
  · exact Fin.sum_univ_one _

-- With `a = log (4 / 3) < log 2`, four letters and as many individuals as sites, the error
-- threshold is met, but the population is too small to keep the quasispecies.
example (μ : ∀ n : ℕ, ProbabilityMeasure (Occupancy (n + 1) (1 * (n + 1))))
    (hμ : ∀ n, IsInvariantOccupancyLaw peak 4 (n + 1) (1 * (n + 1)) (rate (Real.log (4 / 3)) n)
      (μ n)) (k : ℕ) :
    Tendsto (fun n ↦ stationaryMeanProportion (μ n) k) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ stationaryVarianceProportion (μ n) k) atTop (𝓝 0) := by
  refine ((sharp_peak (by norm_num) le_rfl (Real.log_pos (by norm_num)) μ hμ).1 ?_ k).2
  rw [Nat.cast_one, EReal.coe_one, one_mul]
  refine criticalExponent_le_log_two.trans_lt ?_
  exact_mod_cast Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < 4)

/-! ### Above the critical curve -/

/-- A lower bound for the relative-entropy summand. -/
private theorem le_entropyTerm {t p : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) :
    ((t - p + (√t - √p) ^ 2 : ℝ) : EReal) ≤ entropyTerm t p := by
  have h1 := Real.sq_sqrt ht
  have h2 := Real.sq_sqrt hp
  unfold entropyTerm
  split_ifs with h3 h4
  · rw [h3, Real.sqrt_zero]
    exact_mod_cast (by nlinarith : (0 : ℝ) - p + (0 - √p) ^ 2 ≤ 0)
  · exact le_top
  · refine EReal.coe_le_coe_iff.mpr ?_
    have ht' : 0 < √t := Real.sqrt_pos.mpr (lt_of_le_of_ne ht (Ne.symm h3))
    have hp' : 0 < √p := Real.sqrt_pos.mpr (lt_of_le_of_ne hp (Ne.symm h4))
    have h5 : Real.log (t / p) = -(2 * Real.log (√p / √t)) := by
      rw [Real.log_div h3 h4, Real.log_div hp'.ne' ht'.ne', Real.log_sqrt ht, Real.log_sqrt hp]
      ring
    have h6 := Real.log_le_sub_one_of_pos (div_pos hp' ht')
    have h7 : t * (√p / √t) = √t * √p := by
      rw [mul_div_assoc', div_eq_iff ht'.ne']
      linear_combination -√p * h1
    rw [h5]
    have h8 := mul_le_mul_of_nonneg_left h6 ht
    nlinarith

/-- Going below one quarter from above one quarter costs at least `1 / 500`. -/
private theorem le_oneStepCost {r t : Fin (0 + 1) → ℝ} (hr : r ∈ truncatedSimplex 0)
    (ht : t ∈ truncatedSimplex 0) : 0 ≤ oneStepCost peak 0 (Real.log (4 / 3)) r t ∧
      (1 / 4 ≤ r 0 → t 0 < 1 / 4 →
        ((1 / 500 : ℝ) : EReal) ≤ oneStepCost peak 0 (Real.log (4 / 3)) r t) := by
  have h2 : ∀ f : Fin (0 + 1) → ℝ, ∑ i, f i = f 0 := fun f ↦ Fin.sum_univ_one f
  have hr0 := hr.1 0
  have hr1 := hr.2
  have ht0 := ht.1 0
  have ht1 := ht.2
  rw [h2] at hr1 ht1
  set p := (1 + r 0)⁻¹ * (r 0 * (3 / 2)) with hp
  have hpr : p * (1 + r 0) = r 0 * (3 / 2) := by
    rw [hp]
    field_simp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by nlinarith
  have h3 := add_le_add (le_entropyTerm ht0 hp0)
    (le_entropyTerm (by linarith : 0 ≤ 1 - t 0) (by linarith : 0 ≤ 1 - p))
  rw [← EReal.coe_add, ← oneStepCost_eq] at h3
  constructor
  · refine le_trans ?_ h3
    exact_mod_cast (by nlinarith [sq_nonneg (√(t 0) - √p), sq_nonneg (√(1 - t 0) - √(1 - p))] :
      (0 : ℝ) ≤ t 0 - p + (√(t 0) - √p) ^ 2 + (1 - t 0 - (1 - p) + (√(1 - t 0) - √(1 - p)) ^ 2))
  · intro h4 h5
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) h3
    have h6 : 3 / 10 ≤ p := by nlinarith
    have h7 : 109 / 200 ≤ √p := Real.le_sqrt_of_sq_le (by linarith)
    have h8 : √(t 0) ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    nlinarith [sq_nonneg (√(1 - t 0) - √(1 - p))]

/-- Every path from the fixed point to extinction crosses the level one quarter. -/
private theorem le_criticalExponent :
    ((1 / 500 : ℝ) : EReal) ≤ criticalExponent peak 0 (Real.log (4 / 3)) := by
  rw [criticalExponent_eq, quasipotential]
  refine le_iInf fun l ↦ ?_
  rw [pathCost]
  refine le_iInf fun s ↦ le_iInf fun h0 ↦ le_iInf fun hl ↦ le_iInf fun hs ↦ ?_
  obtain ⟨j, hj1, hj2⟩ : ∃ j : Fin (l + 1), 1 / 4 ≤ s j.castSucc 0 ∧ s j.succ 0 < 1 / 4 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ j, 1 / 4 ≤ s j 0 := fun j ↦ by
      induction j using Fin.induction with
      | zero => rw [h0]; norm_num
      | succ j ih => exact hcon j ih
    have h2 := h1 (Fin.last (l + 1))
    rw [hl] at h2
    norm_num at h2
  exact ((le_oneStepCost (hs _) (hs _)).2 hj1 hj2).trans (Finset.single_le_sum
    (f := fun j : Fin (l + 1) ↦ oneStepCost peak 0 (Real.log (4 / 3)) (s j.castSucc) (s j.succ))
    (fun i _ ↦ (le_oneStepCost (hs _) (hs _)).1) (Finset.mem_univ j))

-- With the same mutation rate, two letters and `500` individuals per site, the quasispecies
-- persists: half of the population is in the master class, with vanishing fluctuations.
example (μ : ∀ n : ℕ, ProbabilityMeasure (Occupancy (n + 1) (500 * (n + 1))))
    (hμ : ∀ n, IsInvariantOccupancyLaw peak 2 (n + 1) (500 * (n + 1))
      (rate (Real.log (4 / 3)) n) (μ n)) :
    Tendsto (fun n ↦ classProportionLaw (μ n) 0) atTop (𝓝 (diracProba fun _ ↦ 1 / 2)) ∧
      Tendsto (fun n ↦ stationaryMeanProportion (μ n) 0) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n ↦ stationaryVarianceProportion (μ n) 0) atTop (𝓝 0) := by
  have h1 := (sharp_peak le_rfl (by norm_num) (Real.log_pos (by norm_num)) μ hμ).2 (by
    have h2 : (0 : EReal) ≤ ((500 : ℕ) : ℝ) := by exact_mod_cast Nat.zero_le 500
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left le_criticalExponent h2)
    rw [← EReal.coe_mul]
    refine EReal.coe_lt_coe_iff.mpr ?_
    have h3 := Real.log_lt_sub_one_of_pos two_pos (by norm_num)
    push_cast
    linarith) 0
  have h4 : (fun i : Fin (0 + 1) ↦ mainFixedPoint peak 0 (Real.log (4 / 3)) i) =
      fun _ ↦ 1 / 2 := by
    funext i
    rw [show (i : ℕ) = 0 by omega]
    exact mainFixedPoint_half
  rw [h4, mainFixedPoint_half] at h1
  exact h1

end DomainsTest.Biology.Dynamics.WrightFisherCriticalCurve
