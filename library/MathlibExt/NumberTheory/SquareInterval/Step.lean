/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareInterval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The induction step for the interval sieve

Removing a fraction `1 / p` of the main term increases the available absolute
quartic error. The child's two-sided estimate or short-interval bound controls
the error introduced by subtracting its count.
-/

namespace Nat.SquareInterval

/-- The reciprocal cube gives the increase in absolute error after a density reduction. -/
private theorem error_growth {q r : ℝ} (ha : 0 < 1 - q) :
    104 * r ^ 4 + q * (312 * r ^ 4) ≤ (1 - q) * (104 * (r / (1 - q)) ^ 4) := by
  have hcube : (1 + 3 * q) * (1 - q) ^ 3 ≤ 1 := by
    calc
      _ = 1 - q ^ 2 * (1 + 2 * (1 - q) + 3 * (1 - q) ^ 2) := by ring
      _ ≤ 1 := sub_le_self _ (by positivity)
  have hinv : 1 + 3 * q ≤ 1 / (1 - q) ^ 3 := (le_div_iff₀ (pow_pos ha 3)).2 hcube
  calc
    _ = (104 * r ^ 4) * (1 + 3 * q) := by ring
    _ ≤ (104 * r ^ 4) * (1 / (1 - q) ^ 3) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by field_simp [ha.ne']

/-- For a small parent ratio, the child uses at most three times the relative error. -/
private theorem child_quartic {r s : ℝ} (hr : 0 ≤ r) (hsmall : r ≤ 0.24)
    (hs : 0 ≤ s) (hrs : s ≤ r / (1 - r)) : 104 * s ^ 4 ≤ 312 * r ^ 4 := by
  have hdiv : r / (1 - r) ≤ r / 0.76 :=
    div_le_div_of_nonneg_left hr (by norm_num) (by linarith only [hsmall])
  calc
    104 * s ^ 4 ≤ 104 * (r / 0.76) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (hrs.trans hdiv) 4) (by norm_num)
    _ = (104 / 0.76 ^ 4) * r ^ 4 := by rw [div_pow]; ring
    _ ≤ 312 * r ^ 4 :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- The child's short-interval bound fits the available error at intermediate ratios. -/
private theorem child_cap_bound {r : ℝ} (hlo : 0.24 ≤ r) (hhi : r ≤ 0.32) :
    5.7 * r / (1 - r) ≤ 1 + 312 * r ^ 4 := by
  have htangent : (0.24 : ℝ) ^ 4 + 4 * 0.24 ^ 3 * (r - 0.24) ≤ r ^ 4 := by
    nlinarith only [sq_nonneg (r ^ 2 - (0.24 : ℝ) ^ 2), sq_nonneg (r - 0.24)]
  apply (div_le_iff₀ (by linarith only [hhi] : 0 < 1 - r)).2
  calc
    5.7 * r ≤ (1 + 312 * r ^ 4) * 0.68 := by nlinarith only [htangent, hlo]
    _ ≤ (1 + 312 * r ^ 4) * (1 - r) :=
      mul_le_mul_of_nonneg_left (by linarith only [hhi]) (by positivity)

/-- A secant bound for the quartic gives the cap when the new ratio crosses the threshold. -/
private theorem transition_bound {r : ℝ} (hlo : 0.24 * (10 / 11) ≤ r) (hhi : r ≤ 0.24) :
    1 + 104 * r ^ 4 ≤ 5.7 * r := by
  let a : ℝ := 0.24 * (10 / 11)
  let b : ℝ := 0.24
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have hr : 0 ≤ r := ha.trans hlo
  have hra : 0 ≤ r - a := sub_nonneg.mpr hlo
  have hbr : 0 ≤ b - r := sub_nonneg.mpr hhi
  have hsecant : 0 ≤ (r - a) * (b - r) * (r ^ 2 + (a + b) * r + (a ^ 2 + a * b + b ^ 2)) :=
    by positivity
  dsimp [a, b] at hsecant
  nlinarith only [hsecant, hlo]

/-- Let `V, t > 0`, `V t = 0.585`, `H > 1`, `p ≥ 11`, `log p ≤ t` and `0 ≤ D ≤ S`.
Assume the sieve estimate at density `V` and scale `t` holds for `S` at length `H`,
and for `D` at length `H/p` if `H/p > 1`. Then it holds for `S - D` at length `H`,
with density multiplied and scale divided by `1 - 1/p`. -/
public theorem sieve_step {V t H S D p : ℝ} (hv : 0 < V) (ht : 0 < t) (he : V * t = 0.585)
    (hH : 1 < H) (hp : 11 ≤ p) (hlog : Real.log p ≤ t) (hds : 0 ≤ D) (hsub : D ≤ S)
    (hparent : SieveEstimate V t H S) (hchild : 1 < H / p → SieveEstimate V t (H / p) D) :
    SieveEstimate (V * (1 - 1 / p)) (t / (1 - 1 / p)) H (S - D) := by
  let L := Real.log H
  let r := t / L
  let a := 1 - 1 / p
  let M := H * V
  let C := H / p * V
  let E := 104 * r ^ 4
  let E' := M * a * (104 * (r / a) ^ 4)
  have hH₀ : 0 < H := _root_.zero_lt_one.trans hH
  have hp₀ : 0 < p := by linarith only [hp]
  have hL : 0 < L := Real.log_pos hH
  have hr : 0 < r := _root_.div_pos ht hL
  have hrL : r * L = t := div_mul_cancel₀ t hL.ne'
  have hrecip : 1 / p ≤ (1 : ℝ) / 11 :=
    (div_le_div_iff₀ hp₀ (by norm_num)).2 (by linarith only [hp])
  have haMin : (10 : ℝ) / 11 ≤ a := by
    dsimp [a]
    linarith only [hrecip]
  have ha : 0 < a := by linarith only [haMin]
  have ha_le : a ≤ 1 := _root_.sub_le_self _ (by positivity)
  have hM : 0 < M := _root_.mul_pos hH₀ hv
  have hC : 0 < C := _root_.mul_pos (_root_.div_pos hH₀ hp₀) hv
  have hcenter : M * a = M - C := by dsimp [M, C, a]; ring
  have hbudget : M * E + C * (312 * r ^ 4) ≤ E' := by
    calc
      _ = M * (E + (1 / p) * (312 * r ^ 4)) := by dsimp [M, C]; ring
      _ ≤ M * (a * (104 * (r / a) ^ 4)) :=
        mul_le_mul_of_nonneg_left (error_growth ha) hM.le
      _ = E' := by dsimp [E']; ring
  obtain ⟨hSl, hSu, hSc⟩ := hparent
  change M * (1 - E) ≤ S at hSl
  change S ≤ M * (1 + E) at hSu
  have hlog_div : Real.log (H / p) = L - Real.log p := Real.log_div hH₀.ne' hp₀.ne'
  have hlog_lower : (1 - r) * L ≤ Real.log (H / p) := by
    rw [hlog_div, _root_.sub_mul, _root_.one_mul, hrL]
    exact _root_.sub_le_sub_left hlog L
  have child_data (hr₁ : r < 1) :
      SieveEstimate V t (H / p) D ∧ 0 < Real.log (H / p) ∧
        t / Real.log (H / p) ≤ r / (1 - r) := by
    have hb : 0 < 1 - r := sub_pos.mpr hr₁
    have hLc : 0 < Real.log (H / p) := (_root_.mul_pos hb hL).trans_le hlog_lower
    have hHp : 1 < H / p := (Real.log_pos_iff (_root_.div_pos hH₀ hp₀).le).1 hLc
    refine ⟨hchild hHp, hLc, (div_le_div_iff₀ hLc hb).2 ?_⟩
    calc
      t * (1 - r) = r * ((1 - r) * L) := by rw [← hrL]; ring
      _ ≤ r * Real.log (H / p) := mul_le_mul_of_nonneg_left hlog_lower hr.le
  have child_discrepancy (hsmall : r ≤ 0.24) :
      C - C * (312 * r ^ 4) ≤ D ∧ D ≤ C + C * (312 * r ^ 4) := by
    obtain ⟨⟨hl, hu, _⟩, hLc, hratio⟩ := child_data (by linarith only [hsmall])
    let Ec := 104 * (t / Real.log (H / p)) ^ 4
    change C * (1 - Ec) ≤ D at hl
    change D ≤ C * (1 + Ec) at hu
    have hEc : C * Ec ≤ C * (312 * r ^ 4) :=
      mul_le_mul_of_nonneg_left
        (child_quartic hr.le hsmall (_root_.div_pos ht hLc).le hratio) hC.le
    constructor <;> linarith only [hl, hu, hEc]
  have lower : M * a - E' ≤ S - D := by
    by_cases hsmall : r ≤ 0.24
    · linarith only [hSl, (child_discrepancy hsmall).2, hcenter, hbudget]
    by_cases hlarge : 0.32 ≤ r
    · have hr' := hlarge.trans (le_div_self hr.le ha ha_le)
      have hp4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.32) hr' 4
      have hunit : 1 ≤ 104 * (r / a) ^ 4 := by nlinarith only [hp4]
      have hE : M * a ≤ E' := by
        simpa only [_root_.mul_one] using mul_le_mul_of_nonneg_left hunit (_root_.mul_pos hM ha).le
      exact (_root_.sub_nonpos.mpr hE).trans (_root_.sub_nonneg.mpr hsub)
    have hlo : 0.24 ≤ r := (lt_of_not_ge hsmall).le
    have hhi : r ≤ 0.32 := (lt_of_not_ge hlarge).le
    have hb : 0 < 1 - r := by linarith only [hhi]
    obtain ⟨⟨_, _, hcap⟩, _, _⟩ := child_data (by linarith only [hhi])
    have hlog_upper : Real.log (H / p) ≤ L := by
      rw [hlog_div]
      exact _root_.sub_le_self _ (Real.log_nonneg (by linarith only [hp]))
    have htcap : 0.24 * Real.log (H / p) ≤ t := by
      calc
        _ ≤ 0.24 * L := mul_le_mul_of_nonneg_left hlog_upper (by norm_num)
        _ ≤ r * L := mul_le_mul_of_nonneg_right hlo hL.le
        _ = t := hrL
    have hprod : ((1 - r) * L) * D ≤ 5.7 * 0.585 * (H / p) :=
      (mul_le_mul_of_nonneg_right hlog_lower hds).trans (hcap htcap)
    have hD : D ≤ C * (5.7 * r / (1 - r)) := by
      apply (mul_le_mul_iff_of_pos_right (_root_.mul_pos hb hL)).1
      rw [← _root_.mul_assoc (C * (5.7 * r / (1 - r))) (1 - r) L, _root_.mul_assoc C,
        div_mul_cancel₀ _ hb.ne']
      calc
        D * ((1 - r) * L) = ((1 - r) * L) * D := _root_.mul_comm _ _
        _ ≤ 5.7 * 0.585 * (H / p) := hprod
        _ = 5.7 * (H / p) * (V * (r * L)) := by rw [hrL, he]; ring
        _ = C * (5.7 * r) * L := by dsimp [C]; ring
    have hD' := hD.trans (mul_le_mul_of_nonneg_left (child_cap_bound hlo hhi) hC.le)
    linarith only [hSl, hD', hcenter, hbudget]
  have upper : S - D ≤ M * a + E' := by
    have hD : C - C * (312 * r ^ 4) ≤ D := by
      by_cases hsmall : r ≤ 0.24
      · exact (child_discrepancy hsmall).1
      have hp4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.24) (lt_of_not_ge hsmall).le 4
      have hunit : 1 ≤ 312 * r ^ 4 := by nlinarith only [hp4]
      have hC' := mul_le_mul_of_nonneg_left hunit hC.le
      linarith only [hC', hds]
    linarith only [hSu, hD, hcenter, hbudget]
  have cap (hcap : 0.24 * L ≤ t / a) : L * (S - D) ≤ 5.7 * 0.585 * H := by
    refine (mul_le_mul_of_nonneg_left (_root_.sub_le_self S hds) hL.le).trans ?_
    by_cases htcap : 0.24 * L ≤ t
    · exact hSc htcap
    have hlo : 0.24 * (10 / 11) ≤ r := by
      refine (mul_le_mul_of_nonneg_left haMin (by norm_num)).trans ?_
      apply (le_div_iff₀ hL).2
      simpa only [_root_.mul_assoc, _root_.mul_left_comm, _root_.mul_comm] using
        (le_div_iff₀ ha).1 hcap
    have hhi : r ≤ 0.24 := (div_le_iff₀ hL).2 (lt_of_not_ge htcap).le
    calc
      L * S ≤ L * (M * (1 + E)) := mul_le_mul_of_nonneg_left hSu hL.le
      _ = (L * M) * (1 + 104 * r ^ 4) := (_root_.mul_assoc _ _ _).symm
      _ ≤ (L * M) * (5.7 * r) :=
        mul_le_mul_of_nonneg_left (transition_bound hlo hhi) (_root_.mul_pos hL hM).le
      _ = 5.7 * H * (V * (r * L)) := by dsimp [M]; ring
      _ = 5.7 * 0.585 * H := by rw [hrL, he]; ring
  have hratio : (t / a) / L = r / a := div_right_comm t a L
  have hnewCenter : H * (V * a) = M * a := (_root_.mul_assoc H V a).symm
  refine ⟨?_, ?_, cap⟩
  · change H * (V * a) * (1 - 104 * ((t / a) / L) ^ 4) ≤ S - D
    rw [hnewCenter, hratio, _root_.mul_sub, _root_.mul_one]
    exact lower
  · change S - D ≤ H * (V * a) * (1 + 104 * ((t / a) / L) ^ 4)
    rw [hnewCenter, hratio, _root_.mul_add, _root_.mul_one]
    exact upper

end Nat.SquareInterval
