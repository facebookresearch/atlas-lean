/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Box
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic

/-!
# Logarithmic moments with a fixed coprimality condition

Partial summation removes the periodic restriction in one coordinate. Comparison
with an integral then gives a uniform error, including when the available range has
shrunk to a single integer. Inserting coordinates successively gives the factorials.
-/

namespace MetaMathlibExt.SmoothPrimePairsEH

open Finset Real Filter Topology

noncomputable section

/-- Proportion of residues coprime to `W`. -/
@[expose] public def density (W : ℕ) : ℝ := (W.totient : ℝ) / W

/-- The one-variable logarithmic moment with weight `1/n` over `reduced W X`. -/
@[expose] public def scalar (W b : ℕ) (X : ℝ) :=
  ∑ n ∈ reduced W X, (log X - log n) ^ b / n

/-- The logarithmic moment of degree `b` over ordered `k`-tuples in `reduced W X` whose
product `n` is at most `X`, weighted by `1/n`. -/
@[expose] public def moment (W k b : ℕ) (X : ℝ) :=
  box W X k (fun n => if n ∈ reduced W X then (log X - log n) ^ b else 0)

variable {W m k b : ℕ} {X : ℝ}

private def kernel (b : ℕ) (X t : ℝ) := (log X - log t) ^ b / t

private def fluctuation (W n : ℕ) : ℝ := (if W.Coprime n then 1 else 0) - density W

private theorem periodic_bound (hW : 0 < W) (n : ℕ) :
    |∑ i ∈ range n, fluctuation W i| ≤ (W : ℝ) := by
  have hw : (0 : ℝ) < W := by exact_mod_cast hW
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hh : n < W
    · have hd : 0 ≤ density W := by unfold density; positivity
      have hu : density W ≤ 1 := (div_le_one hw).mpr (Nat.cast_le.mpr (Nat.totient_le W))
      apply (abs_sum_le_sum_abs ..).trans
      apply le_trans (b := ∑ _i ∈ range n, (1 : ℝ))
      · apply sum_le_sum
        intro i _
        rw [fluctuation, abs_le]
        split <;> constructor <;> linarith
      · simpa using Nat.cast_le (α := ℝ) |>.mpr hh.le
    let a := n - W
    have hn : a + W = n := Nat.sub_add_cancel (le_of_not_gt hh)
    have hz : ∑ i ∈ Ico a (a + W), fluctuation W i = 0 := by
      unfold fluctuation density
      rw [sum_sub_distrib, sum_boole, Nat.filter_coprime_Ico_eq_totient, sum_const,
        Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_div_cancel₀ _ hw.ne', sub_self]
    rw [sum_Ico_eq_sub _ (Nat.le_add_right ..), hn, sub_eq_zero] at hz
    rw [hz]
    exact ih a (by omega)

private theorem weighted_bound (hW : 0 < W) (hm : 1 ≤ m) (f : ℕ → ℝ)
    (hf : ∀ i ∈ Icc 1 m, 0 ≤ f i) (ha : ∀ i ∈ Ico 1 m, f (i + 1) ≤ f i) :
    |∑ i ∈ Icc 1 m, f i * fluctuation W i| ≤ 2 * W * f 1 := by
  have he := sum_Ico_by_parts f (fluctuation W) (show 1 < m + 1 by omega)
  simp only [smul_eq_mul, Nat.add_sub_cancel, show Ico 1 (m + 1) = Icc 1 m from
    Ico_succ_right_eq_Icc 1 m] at he
  rw [he]
  have endpt (i n : ℕ) (hi : i ∈ Icc 1 m) :
      |f i * ∑ j ∈ range n, fluctuation W j| ≤ f i * W := by
    rw [abs_mul, abs_of_nonneg (hf i hi)]
    exact mul_le_mul_of_nonneg_left (periodic_bound hW _) (hf i hi)
  apply (abs_sub _ _).trans
  apply le_trans (add_le_add ((abs_sub _ _).trans (add_le_add (endpt m _ (mem_Icc.mpr ⟨hm, le_rfl⟩))
    (endpt 1 _ (mem_Icc.mpr ⟨le_rfl, hm⟩)))) (abs_sum_le_sum_abs ..))
  apply le_trans (b := f m * W + f 1 * W + ∑ i ∈ Ico 1 m, -((f (i + 1) - f i) * W))
  · gcongr with i hi
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (ha i hi)), ← neg_mul]
    exact mul_le_mul_of_nonneg_left (periodic_bound hW _) (by linarith [ha i hi])
  · rw [sum_neg_distrib, ← sum_mul, sum_Ico_sub f hm]
    exact le_of_eq (by ring)

private theorem decreasing (b : ℕ) (hx : (m : ℝ) ≤ X) :
    AntitoneOn (kernel b X) (Set.Icc (↑(1 : ℕ)) (m : ℝ)) := by
  intro x h y k hxy
  have h0 : 0 < x := lt_of_lt_of_le (by simp) h.1
  have hx' := log_le_log h0 (h.2.trans hx)
  have hy' := log_le_log (h0.trans_le hxy) (k.2.trans hx)
  unfold kernel
  exact div_le_div₀ (pow_nonneg (sub_nonneg.mpr hx') _) (pow_le_pow_left₀
    (sub_nonneg.mpr hy') (sub_le_sub_left (log_le_log h0 hxy) _) _) h0 hxy

private theorem integral_kernel (b : ℕ) (X : ℝ) (hm : 1 ≤ m) :
    (∫ x in ↑(1 : ℕ)..(m : ℝ), kernel b X x) =
      (log X ^ (b + 1) - (log X - log m) ^ (b + 1)) / (b + 1) := by
  have hle : ((1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr hm
  let F (x : ℝ) := -((log X - log x) ^ (b + 1) / (b + 1))
  have hder (x) (hx : x ∈ Set.uIcc ((1 : ℕ) : ℝ) (m : ℝ)) :
      HasDerivAt F (kernel b X x) x := by
    rw [Set.uIcc_of_le hle] at hx
    have h0 : 0 < x := lt_of_lt_of_le (by simp) hx.1
    have hh := ((((hasDerivAt_log h0.ne').const_sub (log X)).fun_pow (b + 1)).div_const
      ((b : ℝ) + 1)).neg
    convert hh using 1
    unfold kernel
    push_cast
    field_simp
  have hcont : ContinuousOn (kernel b X) (Set.uIcc ((1 : ℕ) : ℝ) (m : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    intro x hx
    have h0 : 0 < x := lt_of_lt_of_le (by simp) hx.1
    apply ContinuousAt.continuousWithinAt
    unfold kernel
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  simp only [F, Nat.cast_one, log_one, sub_zero]
  ring

private theorem full_bound (b : ℕ) (hx : 1 ≤ X) :
    |(∑ i ∈ Icc 1 ⌊X⌋₊, kernel b X i) - log X ^ (b + 1) / (b + 1)| ≤ log X ^ b := by
  let n := ⌊X⌋₊
  have hn : 1 ≤ n := Nat.floor_pos.mpr hx
  have hx0 : 0 < X := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnx : (n : ℝ) ≤ X := Nat.floor_le hx0.le
  have h := decreasing b hnx
  have h1 := h.integral_le_sum_Ico hn
  have h2 := h.sum_le_integral_Ico hn
  rw [integral_kernel b X hn, sub_div] at h1 h2
  have hd : 0 ≤ log X - log n := sub_nonneg.mpr (log_le_log hn0 hnx)
  have he : (log X - log n) ^ (b + 1) / (b + 1) ≤ kernel b X n := by
    have hd' : log X - log n ≤ 1 / n := by
      rw [← log_div hx0.ne' hn0.ne']
      apply (log_le_sub_one_of_pos (div_pos hx0 hn0)).trans
      rw [sub_le_iff_le_add, div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne', one_mul]
      linarith [show X < (n : ℝ) + 1 from Nat.lt_floor_add_one _]
    rw [kernel, pow_succ]
    apply le_trans (div_le_self (by positivity) (by simp : (1 : ℝ) ≤ b + 1))
    simpa only [← mul_div_assoc, mul_one] using
      mul_le_mul_of_nonneg_left hd' (pow_nonneg hd b)
  have ht := sum_Ico_sub (fun i => kernel b X i) hn
  rw [sum_sub_distrib, Nat.cast_one, show kernel b X 1 = log X ^ b by simp [kernel]] at ht
  rw [show Icc 1 ⌊X⌋₊ = Ico 1 (n + 1) from (Ico_succ_right_eq_Icc 1 n).symm,
    sum_Ico_succ_top hn, abs_le]
  have hl := log_nonneg hx
  have h0 : 0 ≤ (log X - log n) ^ (b + 1) / (b + 1) := by positivity
  constructor <;> linarith [pow_nonneg hl b]

/-- For `W > 0`, natural `b`, and `X ≥ 1`, the difference between `scalar W b X` and
`density W * log X ^ (b + 1) / (b + 1)` has absolute value at most `(2W + 1) * log X ^ b`. -/
public theorem scalar_bound (hW : 0 < W) (b : ℕ) (hx : 1 ≤ X) :
    |scalar W b X - density W / (b + 1) * log X ^ (b + 1)| ≤ (2 * W + 1) * log X ^ b := by
  have hm : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hx
  have hw : (0 : ℝ) < W := by exact_mod_cast hW
  have hD : 0 ≤ density W := by unfold density; positivity
  have hD' : density W ≤ 1 := (div_le_one hw).mpr (Nat.cast_le.mpr (Nat.totient_le W))
  have hnx := Nat.floor_le (by linarith : 0 ≤ X)
  have h1 := weighted_bound hW hm (fun i => kernel b X i) (by
    intro i hi
    obtain ⟨hi, hle⟩ := mem_Icc.mp hi
    have hi' : (0 : ℝ) < i := by exact_mod_cast hi
    have hd := sub_nonneg.mpr (log_le_log hi' ((Nat.cast_le.mpr hle).trans hnx))
    unfold kernel
    positivity) (by
      intro i hi
      obtain ⟨hi, hle⟩ := mem_Ico.mp hi
      apply decreasing b hnx <;> simp only [Set.mem_Icc, Nat.cast_le] <;> omega)
  have he : scalar W b X = (∑ i ∈ Icc 1 ⌊X⌋₊, kernel b X i * fluctuation W i) +
      density W * ∑ i ∈ Icc 1 ⌊X⌋₊, kernel b X i := by
    rw [scalar, reduced, sum_filter, Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold kernel fluctuation
    split <;> ring
  rw [he]
  rw [show kernel b X ↑(1 : ℕ) = log X ^ b by simp [kernel]] at h1
  have h2 := mul_le_mul_of_nonneg_left (full_bound b hx) hD
  rw [← abs_of_nonneg hD, ← abs_mul, abs_of_nonneg hD] at h2
  have h3 := mul_le_mul_of_nonneg_right hD' (pow_nonneg (log_nonneg hx) b)
  rw [show density W / (b + 1) * log X ^ (b + 1) =
    density W * (log X ^ (b + 1) / (b + 1)) by ring, add_sub_assoc, ← mul_sub, add_mul]
  exact (abs_add_le ..).trans (add_le_add h1 (h2.trans h3))

/-- `mass W X / log X` tends to the reduced-residue density when `W` is positive. -/
public theorem mass_limit (hW : 0 < W) :
    Tendsto (fun X => mass W X / log X) atTop (𝓝 (density W)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (tendsto_log_atTop.const_div_atTop (2 * W + 1))
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hx
  have h := scalar_bound hW 0 hx.le
  simp only [scalar, pow_zero, Nat.cast_zero, zero_add, div_one, pow_one, mul_one] at h
  rw [Real.norm_eq_abs, div_sub' (log_pos hx).ne', abs_div, abs_of_pos (log_pos hx),
    mul_comm (log X) (density W)]
  exact div_le_div_of_nonneg_right h (log_pos hx).le

/-- Restricting the inner variable by the product cutoff gives exactly the one-variable
moment at scale `X/g`, for each `g ∈ reduced W X`. -/
public theorem scalar_div (b : ℕ) (hg : m ∈ reduced W X) :
    (∑ a ∈ reduced W X, (if m * a ∈ reduced W X then (log X - log (m * a : ℕ)) ^ b else 0) / a) =
      scalar W b (X / m) := by
  obtain ⟨hm, hle, hc⟩ := mem_reduced.mp hg
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx := hm'.trans_le hle
  have he : (reduced W X).filter (fun a => m * a ∈ reduced W X) = reduced W (X / m) := by
    ext a
    rw [mem_filter]
    constructor
    · rintro ⟨ha, hma⟩
      obtain ⟨ha, _, hc'⟩ := mem_reduced.mp ha
      exact mem_reduced.mpr ⟨ha, (le_div_iff₀ hm').mpr (by
        simpa only [Nat.cast_mul, mul_comm] using (mem_reduced.mp hma).2.1), hc'⟩
    · intro ha
      obtain ⟨ha, hle', hc'⟩ := mem_reduced.mp ha
      have hma : m * a ∈ reduced W X := mem_reduced.mpr ⟨mul_pos hm ha, by
        simpa only [Nat.cast_mul, mul_comm] using (le_div_iff₀ hm').mp hle', hc.mul_right hc'⟩
      exact ⟨reduced_dvd hma (dvd_mul_left ..), hma⟩
  simp only [ite_div, zero_div, ← sum_filter, he, scalar]
  apply sum_congr rfl
  intro a ha
  have ha' := (mem_reduced.mp ha).1
  rw [Nat.cast_mul, log_mul hm'.ne' (by positivity), log_div hx.ne' hm'.ne', sub_sub]

private theorem moment_step (hW : 0 < W) (k b : ℕ) (hx : 1 ≤ X) :
    |moment W (k + 1) b X - density W / (b + 1) * moment W k (b + 1) X| ≤
      (2 * W + 1) * log X ^ b * mass W X ^ k := by
  rw [moment, moment, box_succ, ← box_const]
  unfold box
  rw [Finset.mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro x _
  dsimp only
  rw [← mul_div_assoc, ← sub_div, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  generalize (∏ i, x i) = g
  have hx' := log_nonneg hx
  by_cases hg : g ∈ reduced W X
  · obtain ⟨hg', hle, _⟩ := mem_reduced.mp hg
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg'
    have hy : 1 ≤ X / g := (one_le_div hg0).mpr hle
    have hh := scalar_bound hW b hy
    rw [scalar_div b hg, ite_eq_left hg, ← log_div (by linarith) hg0.ne']
    apply hh.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg hy)
      (log_le_log (by linarith) (div_le_self (by linarith) (by exact_mod_cast hg'))) b)
      (by positivity)
  · have he (a : ℕ) : g * a ∉ reduced W X := fun h => hg (reduced_dvd h (dvd_mul_right ..))
    simp only [ite_eq_right hg, ite_eq_right (he _), zero_div, sum_const_zero, mul_zero,
      sub_zero, abs_zero]
    positivity

private theorem step_limit (hW : 0 < W) (k b : ℕ) :
    Tendsto (fun X => (moment W (k + 1) b X - density W / (b + 1) * moment W k (b + 1) X) /
      log X ^ (k + 1 + b)) atTop (𝓝 0) := by
  have ht := (tendsto_log_atTop.const_div_atTop (2 * (W : ℝ) + 1)).mul ((mass_limit hW).pow k)
  rw [zero_mul] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hx
  have hl := log_pos hx
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hl _)]
  apply (div_le_div_of_nonneg_right (moment_step hW k b hx.le)
    (pow_nonneg hl.le (k + 1 + b))).trans
  rw [pow_add, pow_succ, div_pow]
  exact le_of_eq (by field_simp)

/-- With `W > 0`, the logarithmic moment divided by `log X ^ (k + b)` tends to
`density W ^ k * b! / (k + b)!` as `X` tends to infinity. -/
public theorem moment_limit (hW : 0 < W) (k b : ℕ) :
    Tendsto (fun X => moment W k b X / log X ^ (k + b)) atTop
      (𝓝 (density W ^ k * b.factorial / (k + b).factorial)) := by
  induction k generalizing b with
  | zero =>
    have hb : (b.factorial : ℝ) ≠ 0 := by positivity
    simp only [zero_add, pow_zero, one_mul, div_self hb]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hx
    have h1 : 1 ∈ reduced W X := mem_reduced.mpr ⟨by decide, by simpa using hx.le, by simp⟩
    simp [moment, box, h1, (log_pos hx).ne']
  | succ k ih =>
    have ht := (step_limit hW k b).add ((ih (b + 1)).const_mul (density W / (b + 1)))
    rw [zero_add, show k + (b + 1) = k + 1 + b by omega, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at ht
    convert ht using 2
    · ring
    · rw [pow_succ]
      field_simp

end

end MetaMathlibExt.SmoothPrimePairsEH
