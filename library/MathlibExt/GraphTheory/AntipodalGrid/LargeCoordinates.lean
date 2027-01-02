/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Rev
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vectors with many large coordinates

The signed alphabet consists of the odd integers from `1 - 16d` to `16d - 1`. Reflection
changes all signs. At most one eighth of the alphabet has magnitude below `2d`.
-/

open Finset

namespace MathlibExt.GraphTheory.AntipodalGrid

@[expose] public noncomputable section

/-- A word of length `d` over an alphabet of size `16d`. -/
abbrev Point (d : ℕ) := Fin d → Fin (16 * d)

variable {d : ℕ}

/-- The signed odd coordinate corresponding to a letter of a grid word. -/
def coord (x : Point d) (i : Fin d) : ℝ := 2 * ((x i).val : ℝ) + 1 - 16 * d

/-- Coordinates of magnitude at least `2d`. -/
def large (x : Point d) := univ.filter fun i => 2 * (d : ℝ) ≤ |coord x i|

/-- Grid words with at least three quarters of their coordinates large. -/
def good (d : ℕ) := univ.filter fun x : Point d => 3 * d ≤ 4 * (large x).card

/-- Reflect exactly the letters whose positions belong to `s`. -/
def flip (s : Finset (Fin d)) (x : Point d) : Point d :=
  fun i => if i ∈ s then (x i).rev else x i

/-- Reflection negates the signed coordinates in `s` and leaves the others unchanged. -/
theorem coord_flip (s : Finset (Fin d)) (x : Point d) (i : Fin d) :
    coord (flip s x) i = if i ∈ s then -coord x i else coord x i := by
  unfold coord flip
  split
  · rw [Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast
    ring
  · rfl

/-- Applying the same reflection twice gives the original word. -/
theorem flip_flip (s : Finset (Fin d)) (x : Point d) : flip s (flip s x) = x := by
  funext i
  by_cases h : i ∈ s <;> simp [flip, h]

/-- Reflection does not change the set of large coordinates. -/
theorem large_flip (s : Finset (Fin d)) (x : Point d) : large (flip s x) = large x := by
  ext i
  simp [large, coord_flip, apply_ite abs]

/-- Good words are preserved by every coordinate reflection. -/
theorem flip_mem (s : Finset (Fin d)) {x : Point d} (hx : x ∈ good d) :
    flip s x ∈ good d := by
  simpa [good, large_flip] using (show 3 * d ≤ 4 * (large x).card from (mem_filter.mp hx).2)

private theorem few_small (i : Fin d) :
    8 * (univ.filter (fun x : Point d => i ∉ large x)).card ≤ (16 * d) ^ d := by
  let s := univ.filter fun j : Fin (16 * d) => 7 * d ≤ j.val ∧ j.val < 9 * d
  have hcard : s.card ≤ 2 * d := by
    have h := card_le_card_of_injOn (s := s) (t := Ico (7 * d) (9 * d)) Fin.val
      (fun _ hj => mem_Ico.mpr (mem_filter.mp hj).2) Fin.val_injective.injOn
    rw [Nat.card_Ico] at h
    omega
  let b := univ.filter fun x : Point d => i ∉ large x
  have hmap : Set.MapsTo (fun x : Point d => x i) (↑b) (↑s) := by
    intro x hx
    have h : |coord x i| < 2 * (d : ℝ) := lt_of_not_ge fun h =>
      (mem_filter.mp hx).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [coord, abs_lt] at h
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · have h₁ : 7 * d < (x i).val + (1 : ℝ) := by linarith
      exact Nat.le_of_lt_succ (by exact_mod_cast h₁)
    · have h₂ : ((x i).val : ℝ) < 9 * d := by linarith
      exact_mod_cast h₂
  have hbase (j : Fin (16 * d)) : (b.filter (fun x => x i = j)).card ≤ (16 * d) ^ (d - 1) := by
    have he := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset (Fin (16 * d))) i
      (mem_univ j)
    simp only [Fintype.piFinset_univ, card_univ, Fintype.card_fin] at he
    exact (card_le_card (filter_subset_filter _ (subset_univ b))).trans he.le
  have hcount : b.card ≤ 2 * d * (16 * d) ^ (d - 1) := by
    rw [card_eq_sum_card_fiberwise hmap]
    apply (sum_le_sum (fun j _ => hbase j)).trans
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  apply (Nat.mul_le_mul_left 8 hcount).trans
  have hd : 1 ≤ d := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [show 8 * (2 * d * (16 * d) ^ (d - 1)) = (16 * d) ^ (d - 1) * (16 * d) by ring,
    ← pow_succ, Nat.sub_add_cancel hd]

/-- At least half the words in a grid of positive dimension are good. -/
theorem good_card (hd : 0 < d) : (16 * d) ^ d ≤ 2 * (good d).card := by
  let bad := univ.filter fun x : Point d => ¬ 3 * d ≤ 4 * (large x).card
  let miss : Point d → Fin d → ℕ := fun x i => if i ∉ large x then 1 else 0
  have hlo : bad.card * d ≤ 4 * ∑ x : Point d, ∑ i, miss x i := by
    have hx (x : Point d) (hx : x ∈ bad) : d ≤ 4 * ∑ i, miss x i := by
      have h := (mem_filter.mp hx).2
      simp only [miss, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      have e := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ large x)
      simp only [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] at e
      omega
    rw [mul_sum]
    have := sum_le_sum hx
    rw [sum_const, smul_eq_mul] at this
    exact this.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity))
  have hhi : 8 * (∑ x : Point d, ∑ i, miss x i) ≤ d * (16 * d) ^ d := by
    rw [Finset.sum_comm, mul_sum]
    have he (i : Fin d) : 8 * (∑ x : Point d, miss x i) ≤ (16 * d) ^ d := by
      simpa only [miss, card_filter] using few_small i
    simpa using sum_le_sum (s := univ) (fun i _ => he i)
  have ht := card_filter_add_card_filter_not (s := univ)
    (fun x : Point d => 3 * d ≤ 4 * (large x).card)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at ht
  change (good d).card + bad.card = (16 * d) ^ d at ht
  have hh : 2 * bad.card ≤ (16 * d) ^ d := by
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [hlo, hhi]
  omega

/-- Two good words have at least half their positions large in both words. -/
theorem common_large {x y : Point d} (hx : x ∈ good d) (hy : y ∈ good d) :
    d ≤ 2 * (large x ∩ large y).card := by
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  have h3 := card_inter_add_card_union (large x) (large y)
  have h4 := card_le_univ (large x ∪ large y)
  rw [Fintype.card_fin] at h4
  omega

/-- The sum of squared coordinates of a good word is at least `3d³`. -/
theorem good_norm {x : Point d} (hx : x ∈ good d) :
    3 * (d : ℝ) ^ 3 ≤ ∑ i, coord x i ^ 2 := by
  have hg : (3 : ℝ) * d ≤ 4 * ((large x).card : ℝ) := by exact_mod_cast (mem_filter.mp hx).2
  calc
    _ ≤ ∑ _i ∈ large x, (2 * (d : ℝ)) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg (d : ℝ))]
    _ ≤ ∑ i ∈ large x, coord x i ^ 2 := sum_le_sum fun i hi => by
      rw [← sq_abs (coord x i)]
      exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hi).2 _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

end

end MathlibExt.GraphTheory.AntipodalGrid
