/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassFunction
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A lower bound on a far right line

The hypothesis that the derivative omits the selected value on a right half-plane guarantees
that the shifted series has some nonzero term. Its first such term dominates the tail uniformly
in the imaginary part. This argument works for zero and nonzero target values alike.
-/

open Complex Filter Topology

namespace MetaMathlibExt.SelbergClassFunction

private lemma lower_bound_of_hasSum {b : ℕ → ℂ} {g : ℂ → ℂ}
    (h : ∀ s : ℂ, 1 < s.re → HasSum (LSeries.term b s) (g s))
    (hne : ∃ s : ℂ, 1 < s.re ∧ g s ≠ 0) :
    ∀ᶠ B : ℝ in atTop, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, δ ≤ ‖g (B + t * I)‖ := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ b m ≠ 0 := by
    by_contra! hall
    obtain ⟨s, hs, hs'⟩ := hne
    apply hs'
    apply (h s hs).unique
    apply (hasSum_zero (α := ℂ) (β := ℕ)).congr_fun
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, hall n (Nat.pos_of_ne_zero hn)]
  let m := Nat.find hex
  obtain ⟨hm, hm'⟩ := (show 0 < m ∧ b m ≠ 0 from Nat.find_spec hex)
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  let r (B : ℝ) (n : ℕ) := if m < n then ‖b n‖ * ((m : ℝ) / n) ^ B else 0
  have heq (B : ℝ) (s : ℂ) (hs : s.re = B) (n : ℕ) :
      ‖Function.update (fun k ↦ (m : ℂ) ^ s * LSeries.term b s k) m 0 n‖ = r B n := by
    rcases lt_trichotomy n m with hn | hn | hn
    · have hz : LSeries.term b s n = 0 := by
        by_cases h₀ : n = 0
        · simp [h₀]
        have hb : b n = 0 := by
          by_contra hne
          exact (Nat.find_min hex hn) ⟨Nat.pos_of_ne_zero h₀, hne⟩
        simp [h₀, hb]
      simp [Function.update_of_ne hn.ne, hz, r, hn.not_gt]
    · simp [hn, r]
    · rw [Function.update_of_ne hn.ne', norm_mul, norm_natCast_cpow_of_pos hm,
        LSeries.norm_term_eq, ite_eq_right (hm.trans hn).ne', hs]
      simp only [r, hn, ite_true, Real.div_rpow hmp.le (Nat.cast_nonneg n)]
      ring
  have hs : Summable (r 2) := by
    have h₂ := (((h 2 (by norm_num)).mul_left ((m : ℂ) ^ (2 : ℂ))).update m 0).summable.norm
    exact h₂.congr (heq 2 2 (by norm_num))
  have hlim : Tendsto (fun B : ℝ ↦ ∑' n, r B n) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) from tsum_zero.symm]
    refine tendsto_tsum_of_dominated_convergence hs (fun n ↦ ?_) ?_
    · by_cases hn : m < n
      · have hn' : 0 < (n : ℝ) := by exact_mod_cast hm.trans hn
        have hratio : (m : ℝ) / n < 1 := (div_lt_one hn').mpr (by exact_mod_cast hn)
        simpa [r, hn] using (tendsto_rpow_atTop_of_base_lt_one ((m : ℝ) / n)
          (by exact lt_of_lt_of_le neg_one_lt_zero (by positivity)) hratio).const_mul ‖b n‖
      · simp [r, hn]
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with B hB n
      by_cases hn : m < n
      · have hn' : 0 < (n : ℝ) := by exact_mod_cast hm.trans hn
        have hratio : (m : ℝ) / n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hn.le)
        simp only [r, hn, ite_true, Real.norm_of_nonneg (by positivity :
          0 ≤ ‖b n‖ * ((m : ℝ) / n) ^ B)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (by positivity) hratio hB) (norm_nonneg _)
      · simp [r, hn]
  have hpos : 0 < ‖b m‖ / 2 := half_pos (norm_pos_iff.mpr hm')
  filter_upwards [hlim.eventually_lt_const hpos, eventually_gt_atTop (1 : ℝ)] with B hB h₁
  refine ⟨‖b m‖ / 2 / (m : ℝ) ^ B, by positivity, fun t ↦ ?_⟩
  let s : ℂ := B + t * I
  have hre : s.re = B := by simp [s]
  have ht := ((h s (by rwa [hre])).mul_left ((m : ℂ) ^ s)).update m 0
  have he : (m : ℂ) ^ s * LSeries.term b s m = b m := by
    rw [LSeries.term_of_ne_zero hm.ne', mul_div_cancel₀ _
      (norm_pos_iff.mp (by rw [norm_natCast_cpow_of_pos hm]; positivity))]
  have htail := ht.norm_le_of_bounded (ht.summable.norm.congr (heq B s hre)).hasSum
    (fun n ↦ (heq B s hre n).le)
  rw [he, zero_sub, neg_add_eq_sub, norm_sub_rev] at htail
  have hnorm := (norm_sub_norm_le _ _).trans htail
  rw [norm_mul, norm_natCast_cpow_of_pos hm, hre] at hnorm
  rw [div_le_iff₀ (by positivity : 0 < (m : ℝ) ^ B), mul_comm]
  change _ ≤ (m : ℝ) ^ B * ‖g s‖
  linarith

/-- If the `k`-th derivative of a Selberg class function omits `a` on a right half-plane,
then on each sufficiently far right vertical line its distance from `a` has a strictly positive
lower bound, possibly depending on the line. -/
public theorem eventually_lower_bound_iteratedDeriv_sub (F : SelbergClassFunction)
    (k : ℕ) (a : ℂ) {E : ℝ} (hr : ∀ s : ℂ, E ≤ s.re → iteratedDeriv k F.toFun s ≠ a) :
    ∀ᶠ B : ℝ in atTop, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ,
      δ ≤ ‖iteratedDeriv k F.toFun (B + t * I) - a‖ := by
  let b := LSeries.logMul^[k] F.coeff
  let d (n : ℕ) := (-1) ^ k * b n
  refine lower_bound_of_hasSum (b := Function.update d 1 (d 1 - a))
    (g := fun z ↦ iteratedDeriv k F.toFun z - a) ?_ ?_
  · intro s hs
    have habs : LSeries.abscissaOfAbsConv F.coeff < s.re :=
      (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1)
        (fun y hy ↦ (F.lseries y (by simpa using hy)).1)).trans_lt (EReal.coe_lt_coe hs)
    have hsum : LSeriesSummable b s := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
      unfold b; rwa [LSeries.abscissaOfAbsConv_logPowMul])
    have he : Set.EqOn F.toFun (LSeries F.coeff) {z : ℂ | 1 < z.re} := fun z hz ↦
      (F.lseries z hz).2.symm
    rw [he.iteratedDeriv_of_isOpen (isOpen_lt continuous_const continuous_re) k hs,
      LSeries_iteratedDeriv k habs]
    have hd : HasSum (LSeries.term d s) ((-1) ^ k * LSeries b s) := by
      apply (hsum.hasSum.mul_left ((-1 : ℂ) ^ k)).congr_fun
      intro n
      by_cases hn : n = 0 <;> simp [hn, d, mul_div_assoc]
    have h' := hd.update 1 (d 1 - a)
    rw [LSeries.term_of_ne_zero one_ne_zero, Nat.cast_one, one_cpow, div_one,
      sub_right_comm, sub_self, zero_sub, neg_add_eq_sub] at h'
    apply h'.congr_fun
    intro n
    by_cases hn : n = 1
    · simp [hn]
    · simp [LSeries.term_def, Function.update_of_ne hn]
  · refine ⟨↑(max E 2), by simp, sub_ne_zero.mpr (hr _ (by simp))⟩

end MetaMathlibExt.SelbergClassFunction
