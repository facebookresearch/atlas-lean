/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Choosing the differences and the returned classes
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/- A zero-one matrix with prescribed row sums and almost equal column sums. -/
private theorem exists_balanced_rows {t : ℕ} (ht : 0 < t) (h : ℕ) (a : ℕ → ℕ)
    (ha : ∀ j < h, a j ≤ t) :
    ∃ I : ℕ → Finset (Fin t), (∀ j < h, #(I j) = a j) ∧
      ∀ i, #{j ∈ range h | i ∈ I j} ≤ (∑ j ∈ range h, a j) / t + 1 := by
  classical
  let s : ℕ → ℕ := fun j => ∑ k ∈ range j, a k
  have hs (j) : s (j + 1) = s j + a j := sum_range_succ _ _
  have hmono : Monotone s := monotone_nat_of_le_succ fun j => by rw [hs]; omega
  let I : ℕ → Finset (Fin t) := fun j =>
    (range (a j)).image fun k => (⟨(s j + k) % t, Nat.mod_lt _ ht⟩ : Fin t)
  have hmem (j i) : i ∈ I j ↔ ∃ v, s j ≤ v ∧ v < s j + a j ∧ v % t = i.val := by
    simp only [I, mem_image, mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨s j + k, by omega, by omega, rfl⟩
    · rintro ⟨v, h1, h2, h3⟩
      exact ⟨v - s j, by omega, Fin.ext (by simp only; rw [show s j + (v - s j) = v by omega, h3])⟩
  refine ⟨I, fun j hj => ?_, fun i => ?_⟩
  · simp only [I]
    rw [card_image_of_injOn, card_range]
    intro k hk k' hk' hkk
    simp only [coe_range, Set.mem_Iio] at hk hk'
    have h1 := congrArg Fin.val hkk
    simp only at h1
    have h2 := ha j hj
    have h3 : (s j + k) ≡ (s j + k') [MOD t] := h1
    have h4 := Nat.ModEq.add_left_cancel' _ h3
    have h5 : k % t = k' % t := h4
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h5
  · choose! v hv1 hv2 hv3 using fun j (hj : i ∈ I j) => (hmem j i).mp hj
    have h1 : #{j ∈ range h | i ∈ I j} ≤ #{v ∈ range (s h) | v % t = i.val} := by
      refine card_le_card_of_injOn v ?_ ?_
      · intro j hj
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj ⊢
        refine ⟨?_, hv3 j hj.2⟩
        have h2 := hv2 j hj.2
        have h3 := hmono (show j + 1 ≤ h by omega)
        rw [hs] at h3; omega
      · intro j hj j' hj' hjj
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj hj'
        have key : ∀ j j', i ∈ I j → i ∈ I j' → j < j' → v j ≠ v j' := by
          intro j j' hj hj' hlt
          have h2 := hv2 j hj
          have h3 := hv1 j' hj'
          have h4 := hmono (show j + 1 ≤ j' by omega)
          rw [hs] at h4; omega
        rcases lt_trichotomy j j' with hlt | heq | hlt
        · exact absurd hjj (key j j' hj.2 hj'.2 hlt)
        · exact heq
        · exact absurd hjj.symm (key j' j hj'.2 hj.2 hlt)
    refine h1.trans ?_
    have h2 := Nat.count_modEq_card (s h) ht i.val
    rw [Nat.count_eq_card_filter_range] at h2
    have h3 : ({v ∈ range (s h) | v % t = i.val} : Finset ℕ) =
        {v ∈ range (s h) | v ≡ i.val [MOD t]} := by
      refine filter_congr fun v _ => ?_
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt i.isLt]
    rw [h3, h2]
    split_ifs <;> simp [s]

/-- Given the stated total and second-moment bounds on the counts and the size bounds on `h`, `d`
and `t`, one can choose `t` distinct differences in `[1, 2h]` and incidence sets meeting both load
bounds. -/
theorem exists_choice {h t d E : ℕ} (fo fd : ℕ → ℕ) (hE : E ≤ d * h)
    (hsumo : ∑ j ∈ range h, fo j = 2 * E)
    (hsqo : (∑ j ∈ range h, fo j ^ 2) * (2 * h - 3) ≤ 8 * (E * (2 * h - 3) + E ^ 2))
    (hsumd : ∑ δ ∈ range (2 * h + 1), fd δ ≤ 2 * E) (hdh : d ≤ h) (hh : 3 ≤ h) (ht : 8 ≤ t)
    (hth : t ≤ h) (htd : 80 * d * h ≤ t ^ 2) :
    ∃ (dl : Fin t → ℕ) (I : ℕ → Finset (Fin t)), Function.Injective dl ∧
      (∀ i, 1 ≤ dl i ∧ dl i ≤ 2 * h) ∧
      (∀ j < h, fo j + 4 * (t - #(I j)) ≤ 2 * (d + 2 * t)) ∧
      ∀ i, 2 * dl i + fd (dl i) + 4 * #{j ∈ range h | i ∈ I j} ≤ 2 * (d + 1 + 2 * t) := by
  classical
  let z : ℕ → ℕ := fun j => fo j - 2 * d
  let a : ℕ → ℕ := fun j => (z j + 3) / 4
  have haz (j) : a j ≤ z j := by simp only [a]; omega
  -- the second moment bound
  have hz2 : ∑ j ∈ range h, (z j : ℝ) ^ 2 ≤ 20 * d * h := by
    have hh0 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
    set μ : ℝ := 2 * E / h with hμ
    have hμd : μ ≤ 2 * d := by
      rw [hμ, div_le_iff₀ hh0]
      have : (E : ℝ) ≤ d * h := by exact_mod_cast hE
      linarith
    have h1 : ∀ j ∈ range h, (z j : ℝ) ^ 2 ≤ (fo j - μ) ^ 2 := by
      intro j _
      rcases Nat.lt_or_ge (fo j) (2 * d) with h2 | h2
      · have : z j = 0 := by simp only [z]; omega
        rw [this]; push_cast; nlinarith [sq_nonneg ((fo j : ℝ) - μ)]
      · have h3 : (z j : ℝ) = fo j - 2 * d := by simp only [z]; push_cast [Nat.cast_sub h2]; ring
        have h4 : (0 : ℝ) ≤ z j := by positivity
        rw [h3] at h4 ⊢
        nlinarith
    have h2 : ∑ j ∈ range h, ((fo j : ℝ) - μ) ^ 2 =
      ∑ j ∈ range h, (fo j : ℝ) ^ 2 - 4 * E ^ 2 / h := by
      have h3 : ∀ j, ((fo j : ℝ) - μ) ^ 2 = (fo j : ℝ) ^ 2 - 2 * μ * fo j + μ ^ 2 :=
          fun j => by ring
      have h4 : ∑ j ∈ range h, (fo j : ℝ) = 2 * E := by exact_mod_cast hsumo
      simp only [h3, sum_add_distrib, sum_sub_distrib, ← mul_sum, h4, sum_const, card_range,
        nsmul_eq_mul]
      rw [hμ]; field_simp; ring
    have h5 : (∑ j ∈ range h, (fo j : ℝ) ^ 2) * (2 * h - 3) ≤ 8 * (E * (2 * h - 3) + E ^ 2) := by
      have h6 : (((∑ j ∈ range h, fo j ^ 2) * (2 * h - 3) : ℕ) : ℝ) ≤
          ((8 * (E * (2 * h - 3) + E ^ 2) : ℕ) : ℝ) := by exact_mod_cast hsqo
      push_cast [Nat.cast_sub (show 3 ≤ 2 * h by omega)] at h6
      exact h6
    have h7 : (3 : ℝ) ≤ h := by exact_mod_cast hh
    have h8 : (0 : ℝ) < 2 * h - 3 := by linarith
    have h9 : ∑ j ∈ range h, (fo j : ℝ) ^ 2 ≤ 8 * E + 8 * E ^ 2 / (2 * h - 3) := by
      rw [← le_div_iff₀ h8] at h5
      refine h5.trans (le_of_eq ?_)
      field_simp
    calc _ ≤ ∑ j ∈ range h, ((fo j : ℝ) - μ) ^ 2 := sum_le_sum h1
      _ ≤ 8 * E + 8 * E ^ 2 / (2 * h - 3) - 4 * E ^ 2 / h := by rw [h2]; linarith
      _ = 8 * E + 12 * E ^ 2 / (h * (2 * h - 3)) := by field_simp; ring
      _ ≤ 8 * (d * h) + 12 * (d * h) ^ 2 / (h * (2 * h - 3)) := by
          have : (E : ℝ) ≤ d * h := by exact_mod_cast hE
          gcongr
      _ ≤ 8 * (d * h) + 12 * (d * h) := by
          have h10 : 12 * ((d : ℝ) * h) ^ 2 / (h * (2 * h - 3)) ≤ 12 * (d * h) := by
            rw [div_le_iff₀ (by positivity)]
            have h11 : (d : ℝ) ≤ h := by exact_mod_cast hdh
            have h12 : (d : ℝ) ≤ 2 * h - 3 + 0 := by linarith
            have h13 : (0 : ℝ) ≤ d := by positivity
            have h14 : (d : ℝ) * h ≤ h * (2 * h - 3) := by nlinarith
            have h15 : (0 : ℝ) ≤ 12 * (d * h) := by positivity
            nlinarith
          linarith
      _ = _ := by ring
  have htd' : (80 * d * h : ℝ) ≤ t ^ 2 := by exact_mod_cast htd
  have hat : ∀ j < h, a j ≤ t := by
    intro j hj
    refine (haz j).trans ?_
    have h1 : (z j : ℝ) ^ 2 ≤ t ^ 2 := by
      refine (single_le_sum (f := fun j => (z j : ℝ) ^ 2) (fun _ _ => by positivity)
        (mem_range.mpr hj)).trans (hz2.trans ?_)
      have : (0 : ℝ) ≤ d * h := by positivity
      nlinarith
    have h2 : (z j : ℝ) ≤ t := by
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp h1
    exact_mod_cast h2
  have hS : 16 * ∑ j ∈ range h, a j ≤ t ^ 2 := by
    have h1 : (∑ j ∈ range h, (z j : ℝ)) ^ 2 ≤ h * (20 * d * h) := by
      have := sq_sum_le_card_mul_sum_sq (s := range h) (f := fun j => (z j : ℝ))
      rw [card_range] at this
      exact this.trans (by gcongr)
    have h2 : (16 * ∑ j ∈ range h, (z j : ℝ)) ≤ t ^ 2 := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · have : (∑ j ∈ range h, (z j : ℝ)) ^ 2 ≤ 0 := by simpa using h1
        have h3 : ∑ j ∈ range h, (z j : ℝ) = 0 := by
            nlinarith [sq_nonneg (∑ j ∈ range h, (z j : ℝ))]
        rw [h3, mul_zero]; positivity
      · have h0 : (0 : ℝ) ≤ 16 * ∑ j ∈ range h, (z j : ℝ) :=
          mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity)
        have h0' : (0 : ℝ) ≤ (t : ℝ) ^ 2 := by positivity
        refine (sq_le_sq₀ h0 h0').mp ?_
        have h3 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have h4 : (80 * d * h : ℝ) ^ 2 ≤ (t ^ 2) ^ 2 := by gcongr
        have h5 : (0 : ℝ) ≤ d * h ^ 2 := by positivity
        have h6 : (d * h ^ 2 : ℝ) ≤ (d * h) ^ 2 := by
          have : (d * h : ℝ) ^ 2 = d * (d * h ^ 2) := by ring
          rw [this]; nlinarith
        nlinarith
    have h3 : ∑ j ∈ range h, a j ≤ ∑ j ∈ range h, z j := sum_le_sum fun j _ => haz j
    have h4 : 16 * ∑ j ∈ range h, z j ≤ t ^ 2 := by exact_mod_cast h2
    omega
  obtain ⟨I, hI1, hI2⟩ := exists_balanced_rows (show 0 < t by omega) h a hat
  -- the differences
  set T := t + 2 * E / t + 1 with hT
  have hEt : 40 * E ≤ t ^ 2 := by
    have : 40 * E ≤ 40 * (d * h) := by omega
    nlinarith
  have hEt' : 2 * E / t ≤ t / 20 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h1 := Nat.div_mul_le_self (2 * E) t
    have h2 : 2 * E / t * t * 20 ≤ t * t := by nlinarith
    exact Nat.le_of_mul_le_mul_right (by nlinarith : 2 * E / t * 20 * t ≤ t * t) (by omega)
  have hT2 : T ≤ 2 * h := by omega
  let Gd : Finset ℕ := {δ ∈ Icc 1 T | fd δ ≤ t}
  have hbad : #{δ ∈ Icc 1 T | ¬ fd δ ≤ t} * t ≤ 2 * E := by
    refine le_trans ?_ hsumd
    rw [← smul_eq_mul]
    refine (card_nsmul_le_sum _ fd t fun δ hδ => ?_).trans (sum_le_sum_of_subset ?_)
    · have := (mem_filter.mp hδ).2; omega
    · intro δ hδ
      have := mem_Icc.mp (mem_filter.mp hδ).1
      rw [mem_range]; omega
  have hGd : t ≤ #Gd := by
    have h1 := card_filter_add_card_filter_not (s := Icc 1 T) (fun δ => fd δ ≤ t)
    rw [Nat.card_Icc] at h1
    have h2 : #{δ ∈ Icc 1 T | ¬ fd δ ≤ t} ≤ 2 * E / t := (Nat.le_div_iff_mul_le (by omega)).mpr hbad
    simp only [Gd]; omega
  obtain ⟨Gd', hGd', hcard⟩ := exists_subset_card_eq hGd
  let e : Fin t ≃ Gd' := (finCongr hcard.symm).trans Gd'.equivFin.symm
  refine ⟨fun i => e i, I, fun i j hij => e.injective (Subtype.ext hij), fun i => ?_,
    fun j hj => ?_,
    fun i => ?_⟩
  · have := mem_Icc.mp (mem_filter.mp (hGd' (e i).2)).1
    exact ⟨this.1, this.2.trans hT2⟩
  · rw [hI1 j hj]
    have := hat j hj
    simp only [a, z] at this ⊢
    omega
  · have h1 := mem_filter.mp (hGd' (e i).2)
    have h2 := mem_Icc.mp h1.1
    have h3 := hI2 i
    have h4 : (∑ j ∈ range h, a j) / t ≤ t / 16 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have h5 := Nat.div_mul_le_self (∑ j ∈ range h, a j) t
      exact Nat.le_of_mul_le_mul_right
        (by nlinarith : (∑ j ∈ range h, a j) / t * 16 * t ≤ t * t) (by omega)
    have h5 := h1.2
    change 2 * ((e i : Gd') : ℕ) + fd ((e i : Gd') : ℕ) + 4 * #{j ∈ range h | i ∈ I j} ≤
      2 * (d + 1 + 2 * t)
    omega

end MathlibExt.GraphTheory.HamiltonCyclePacking
