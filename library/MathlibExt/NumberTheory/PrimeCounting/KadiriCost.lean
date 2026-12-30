/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.KadiriArchimedean
public import MathlibExt.NumberTheory.PrimeCounting.KadiriKernelCheck
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit upper bounds for the weighted archimedean terms
-/

@[expose] public section

namespace MetaMathlibExt.KadiriZeroFreeRegionRefined

open Complex

/-- The real sequence with values `1.146444`, `1.96992`, `1.2452` and `0.54` at `k = 0, 1, 2, 3`
and the value `0.125` at every `k ≥ 4`. -/
noncomputable def P (k : ℕ) : ℝ :=
  if k = 0 then 1.146444 else if k = 1 then 1.96992 else
    if k = 2 then 1.2452 else if k = 3 then 0.54 else 0.125

private structure Stats (δ A B E : ℝ) : Prop where
  l : 0.999999 ≤ ∑ i, weights δ i
  u : (∑ i, weights δ i) ≤ 1.000001
  slope : (∑ i, weights δ i * offsets δ i) ≤ 0
  mass : (∑ i, |weights δ i|) ≤ A
  err : (∑ i, max (weights δ i) 0 * errTerm (offsets δ i)) ≤ B
  realErr : (∑ i, max (-weights δ i) 0 * offsets δ i ^ 2 / 6) ≤ E

variable {δ t A B E L : ℝ}

private noncomputable def average (δ T : ℝ) :=
  ∑ i, weights δ i * Q (((1 + offsets δ i : ℝ) : ℂ) + T * I)

private theorem at_real (hd : 0 < δ) (h : Stats δ A B E) :
    average δ 0 ≤ (∑ i, weights δ i / offsets δ i) + E / 2 - 0.29999 := by
  obtain ⟨a, s, ha, hs, ht⟩ := Q_tangent
  have aux (w x : ℝ) (hx : 0 < x) : w * Q ((1 + x : ℝ) : ℂ) ≤
      w / x + a * w + s * (w * x) + max (-w) 0 * x ^ 2 / 6 / 2 := by
    obtain ⟨hu, hl⟩ := ht x hx
    rw [show w / x = w * (1 / x) by ring]
    rcases le_total 0 w with hw | hw
    · rw [max_eq_right (by linarith : -w ≤ 0)]
      linarith only [mul_le_mul_of_nonneg_left hu hw]
    · rw [max_eq_left (by linarith : 0 ≤ -w)]
      linarith only [mul_le_mul_of_nonpos_left hl hw]
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => aux (weights δ i) _ (offsets_pos hd i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum
  have he := h.realErr
  rw [← Finset.sum_div] at he
  have hc := mul_le_mul_of_nonpos_left h.l (by linarith : a ≤ 0)
  simp only [average, ofReal_zero, zero_mul, add_zero]
  linarith only [ha, hc, he, mul_nonpos_of_nonneg_of_nonpos hs h.slope, hsum]

private noncomputable def cost (A B T : ℝ) := A / (T + 2) + B / T ^ 2

private theorem at_ordinate (hd : 0 < δ) (h : Stats δ A B E) {T U : ℝ}
    (hU : 0 < U) (hT : U ≤ T) :
    average δ T ≤ (∑ i, weights δ i) * (Real.log T / 2 - 0.89) + cost A B U := by
  have aux (w x : ℝ) (hx : 0 < x) : w * Q (((1 + x : ℝ) : ℂ) + T * I) ≤
      w * mainLog T + |w| / (U + 2) + max w 0 * errTerm x / U ^ 2 := by
    obtain ⟨hl, hu⟩ := Q_errors hx (hU.trans_le hT)
    have h₁ : 1 / (T + 2) ≤ 1 / (U + 2) := by gcongr
    have h₂ : errTerm x / T ^ 2 ≤ errTerm x / U ^ 2 := by unfold errTerm; gcongr
    rcases le_total 0 w with hw | hw
    · rw [max_eq_left hw, abs_of_nonneg hw]
      have H := mul_le_mul_of_nonneg_left (hu.trans (add_le_add h₁ h₂)) hw
      simp only [div_eq_mul_inv] at H ⊢
      linarith only [H]
    · rw [max_eq_right hw, abs_of_nonpos hw]
      have H := mul_le_mul_of_nonpos_left ((neg_le_neg h₁).trans hl) hw
      simp only [div_eq_mul_inv] at H ⊢
      linarith only [H]
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => aux (weights δ i) _ (offsets_pos hd i))
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div] at hsum
  have h₀ : 0 ≤ ∑ i, weights δ i := by linarith [h.l]
  exact hsum.trans (by
    rw [add_assoc, cost]
    exact add_le_add (mul_le_mul_of_nonneg_left (mainLog_le T) h₀)
      (add_le_add (div_le_div_of_nonneg_right h.mass (by positivity))
        (div_le_div_of_nonneg_right h.err (by positivity))))

private noncomputable def totalCost (A B E L : ℝ) :=
  1.146444 * (E / 2 - 0.29999) - 2.54 + 1.96992 * cost A B L +
    1.2452 * cost A B (2 * L) + 0.54 * cost A B (3 * L) + 0.125 * cost A B (4 * L)

private noncomputable def expense (δ t : ℝ) :=
  ∑ k ∈ Finset.range 5, ∑ i, P k * weights δ i *
    Q (((1 + offsets δ i : ℝ) : ℂ) + (k * t : ℝ) * I)

private theorem cost_bound (hd : 0 < δ) (h : Stats δ A B E) (hl : 0 < L)
    (ht : L ≤ t) (ht' : 1 ≤ t) :
    expense δ t ≤ 1.146444 * (∑ i, weights δ i / offsets δ i) +
      1.94007 * Real.log t + totalCost A B E L := by
  have h1 := at_ordinate hd h hl ht
  have h2 := at_ordinate hd h (show 0 < 2 * L by positivity)
    (show 2 * L ≤ 2 * t by linarith)
  have h3 := at_ordinate hd h (show 0 < 3 * L by positivity)
    (show 3 * L ≤ 3 * t by linarith)
  have h4 := at_ordinate hd h (show 0 < 4 * L by positivity)
    (show 4 * L ≤ 4 * t by linarith)
  have he : expense δ t = 1.146444 * average δ 0 + 1.96992 * average δ t +
      1.2452 * average δ (2 * t) + 0.54 * average δ (3 * t) + 0.125 * average δ (4 * t) := by
    norm_num [expense, average, Finset.sum_range_succ, P, mul_assoc, Finset.mul_sum]
  rw [he, totalCost]
  have ht0 : t ≠ 0 := by linarith
  rw [Real.log_mul (by norm_num) ht0] at h2 h3 h4
  have hl4 : Real.log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_two]
    linarith [Real.log_two_lt_d9]
  have hl3 := (Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 4)).trans hl4
  have hw : 0 ≤ ∑ i, weights δ i := by linarith [h.l]
  have ht1 := Real.log_nonneg ht'
  linarith only [h1, h2, h3, h4, at_real hd h, h.l, ht1,
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hw,
    mul_le_mul_of_nonneg_left hl3 hw, mul_le_mul_of_nonneg_left hl4 hw,
    mul_le_mul_of_nonneg_right h.u ht1]

private theorem first_stats (hl : 0 ≤ δ) (hu : δ < 0.01) :
    Stats δ 538 701 2.53 := by
  have hd : δ ^ 2 ≤ 0.01 ^ 2 := by nlinarith
  constructor <;>
    simp only [offsets, weights, ↓reduceIte, hu] <;>
    norm_num [errTerm, Fin.sum_univ_succ, max_def, abs_eq_max_neg] <;>
    linarith

private theorem second_stats (hl : 0.01 ≤ δ) (hu : δ < 0.03) :
    Stats δ 29 50 1.01 := by
  have hd : δ ^ 2 ≤ 0.03 ^ 2 := by nlinarith
  constructor <;>
    simp only [offsets, weights, ↓reduceIte, show ¬ δ < 0.01 by linarith,
      hu] <;>
    norm_num [errTerm, Fin.sum_univ_succ, max_def, abs_eq_max_neg] <;>
    linarith

private theorem third_stats (hl : 0.03 ≤ δ) (hu : δ < 0.06) :
    Stats δ 9 18 0.34 := by
  have hd : δ ^ 2 ≤ 0.06 ^ 2 := by nlinarith
  constructor <;>
    simp only [offsets, weights, ↓reduceIte, show ¬ δ < 0.01 by linarith,
      show ¬ δ < 0.03 by linarith,
      hu] <;>
    norm_num [errTerm, Fin.sum_univ_succ, max_def, abs_eq_max_neg] <;>
    linarith

private theorem fourth_stats (hl : 0.06 ≤ δ) (hu : δ ≤ 0.095) :
    Stats δ 3.5 6.2 0.08 := by
  have hd : δ ^ 2 ≤ 0.095 ^ 2 := by nlinarith
  constructor <;>
    simp only [offsets, weights, ↓reduceIte, show ¬ δ < 0.01 by linarith,
      show ¬ δ < 0.03 by linarith,
      show ¬ δ < 0.06 by linarith] <;>
    norm_num [errTerm, Fin.sum_univ_succ, max_def, abs_eq_max_neg] <;>
    linarith

private theorem log_lt {t : ℝ} (ht : 0 < t) (n : ℕ) (hn : t < 2 ^ n) :
    Real.log t < n * 0.694 := by
  have h := Real.log_lt_log ht hn
  rw [Real.log_pow] at h
  exact h.trans_le (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg _))

private theorem numerical {δ t : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.095) (ht : 6.4 < t)
    (hl : 1 / 9.71 < δ * Real.log t) (hu : δ * Real.log t ≤ 1 / 5.69693) :
    ∃ A B E L : ℝ, Stats δ A B E ∧ 0 < L ∧ L ≤ t ∧
      1.94007 * (δ * Real.log t) + δ * totalCost A B E L < poleRate δ + δ * poleConstant δ := by
  have hlog (n : ℕ) (hn : t < 2 ^ n) := mul_lt_mul_of_pos_left (log_lt (by linarith) n hn) hδ
  have h16 : δ < 0.03 → 16 ≤ t := by
    intro hd
    by_contra! h
    have h' := hlog 4 (by norm_num; linarith)
    norm_num at h'
    linarith
  rcases lt_or_ge δ 0.01 with h₁ | h₁
  · have ht' : 1024 ≤ t := by
      by_contra! h
      have h' := hlog 10 (by norm_num; linarith)
      norm_num at h'
      linarith
    refine ⟨_, _, _, 1024, first_stats hδ.le h₁, by norm_num, ht', ?_⟩
    simp only [poleRate, poleConstant, ↓reduceIte, h₁, show δ < 0.06 by linarith]
    norm_num [totalCost, cost]
    linarith
  have h₁' := not_lt.mpr h₁
  rcases lt_or_ge δ 0.03 with h₂ | h₂
  · have hs := second_stats h₁ h₂
    rcases lt_or_ge t 64 with h | h
    · refine ⟨_, _, _, 16, hs, by norm_num, h16 h₂, ?_⟩
      have h' := hlog 6 (by norm_num; linarith)
      simp only [poleRate, poleConstant, ↓reduceIte, h₁', h₂, show δ < 0.06 by linarith]
      norm_num [totalCost, cost] at h' ⊢
      linarith
    · refine ⟨_, _, _, 64, hs, by norm_num, h, ?_⟩
      simp only [poleRate, poleConstant, ↓reduceIte, h₁', h₂, show δ < 0.06 by linarith]
      norm_num [totalCost, cost]
      linarith
  have h₂' := not_lt.mpr h₂
  rcases lt_or_ge δ 0.06 with h₃ | h₃
  · have hs := third_stats h₂ h₃
    rcases lt_or_ge t 8 with h | h
    · refine ⟨_, _, _, 6.4, hs, by norm_num, ht.le, ?_⟩
      have h' := hlog 3 (by norm_num; linarith)
      simp only [poleRate, poleConstant, ↓reduceIte, h₁', h₂', h₃]
      norm_num [totalCost, cost] at h' ⊢
      linarith
    rcases lt_or_ge t 16 with h' | h'
    · refine ⟨_, _, _, 8, hs, by norm_num, h, ?_⟩
      have h'' := hlog 4 (by norm_num; linarith)
      simp only [poleRate, poleConstant, ↓reduceIte, h₁', h₂', h₃]
      norm_num [totalCost, cost] at h'' ⊢
      linarith
    · refine ⟨_, _, _, 16, hs, by norm_num, h', ?_⟩
      simp only [poleRate, poleConstant, ↓reduceIte, h₁', h₂', h₃]
      norm_num [totalCost, cost]
      linarith
  have h₃' := not_lt.mpr h₃
  have hs := fourth_stats h₃ hδ'
  rcases lt_or_ge t 8 with h | h
  · refine ⟨_, _, _, 6.4, hs, by norm_num, ht.le, ?_⟩
    have h' := hlog 3 (by norm_num; linarith)
    simp only [poleRate, poleConstant, ↓reduceIte, h₁', h₂', h₃']
    norm_num [totalCost, cost] at h' ⊢
    linarith
  · refine ⟨_, _, _, 8, hs, by norm_num, h, ?_⟩
    simp only [poleRate, poleConstant, ↓reduceIte, h₁', h₂', h₃']
    norm_num [totalCost, cost]
    linarith

/-- Let `0 < δ ≤ 0.095` and `t > 6.4` satisfy `1 / 9.71 < δ log t ≤ 1 / 5.69693`. Then the sum of
`P k * weights δ j * Q (1 + offsets δ j + k t I)` over `0 ≤ k ≤ 4` and the nine indices `j`, where
`I` is the imaginary unit, is less than `1.96992` times the sum over `j` of
`weights δ j * K (1 + offsets δ j) (1 - δ) 0`. -/
theorem weighted_cost {δ t : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.095) (ht : 6.4 < t)
    (hl : 1 / 9.71 < δ * Real.log t) (hu : δ * Real.log t ≤ 1 / 5.69693) :
    (∑ k ∈ Finset.range 5, ∑ i, P k * weights δ i *
      Q (((1 + offsets δ i : ℝ) : ℂ) + (k * t : ℝ) * I)) <
      1.96992 * ∑ i, weights δ i * K (1 + offsets δ i) (1 - δ) 0 := by
  obtain ⟨A, B, E, L, hs, hL, hL', hc⟩ := numerical hδ hδ' ht hl hu
  have hn : 1.94007 * Real.log t + totalCost A B E L - poleConstant δ < poleRate δ / δ := by
    rw [lt_div_iff₀ hδ]
    linarith only [hc]
  exact lt_of_le_of_lt (cost_bound hδ hs hL hL' (by linarith))
    (by linarith only [hn, weighted_pole hδ hδ'])

end MetaMathlibExt.KadiriZeroFreeRegionRefined
