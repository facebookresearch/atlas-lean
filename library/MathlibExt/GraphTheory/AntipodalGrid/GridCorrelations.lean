/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.AntipodalGrid.LargeCoordinates
import MathlibExt.GraphTheory.AntipodalGrid.SignSlices
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive dot products between grid points

For each pair select common large positions using only the positions, not the signs.
Every fixed sign mask then acts by an involution of the good words. Double counting
lets us apply the sign estimate before we count the positive tail by reflection.
-/

open Finset

namespace MathlibExt.GraphTheory.AntipodalGrid

@[expose] public noncomputable section

variable {d t : ℕ}

/-- The dot product of the two vectors of signed letters. -/
def corr (x y : Point d) : ℝ := ∑ i, coord x i * coord y i

/-- The threshold `d²t` used for dot products and squared pair sums. -/
def radius (d t : ℕ) : ℝ := (d : ℝ) ^ 2 * t

private theorem corr_flip {h : ℕ} (x y : Point d) (e : Fin h ↪ Fin d) (s : Finset (Fin h)) :
    corr x (flip (s.map e) y) = corr x y - 2 * ∑ i ∈ s, coord x (e i) * coord y (e i) := by
  let f (i : Fin d) := coord x i * coord y i
  have he : (∑ i ∈ s, coord x (e i) * coord y (e i)) = ∑ i ∈ s.map e, f i := by
    rw [sum_map]
  rw [he, show (∑ i ∈ s.map e, f i) = ∑ i, if i ∈ s.map e then f i else 0 by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]]
  unfold corr
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [coord_flip]
  split <;> simp [f]
  ring

private theorem select_indices (hd : d = 4 * t ^ 4) :
    ∃ e : Finset (Fin d) → (Fin (2 * t ^ 4) ↪ Fin d),
      ∀ s, 2 * t ^ 4 ≤ s.card → ∀ i, e s i ∈ s := by
  classical
  have he : Nonempty (Fin (2 * t ^ 4) ↪ Fin d) := Function.Embedding.nonempty_of_card_le
    (by simp only [Fintype.card_fin]; omega)
  have h (s : Finset (Fin d)) (hs : 2 * t ^ 4 ≤ s.card) :
      ∃ e : Fin (2 * t ^ 4) ↪ Fin d, ∀ i, e i ∈ s := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (2 * t ^ 4)) (β := ↥s)
      (by simpa using hs)
    exact ⟨e.trans (Function.Embedding.subtype _), fun i => (e i).property⟩
  choose! e he' using h
  exact ⟨e, he'⟩

private theorem few_small_corr (ht : 0 < t) (hd : d = 4 * t ^ 4) {x : Point d}
    (hx : x ∈ good d) :
    t * ((good d).filter fun y => |corr x y| ≤ radius d t).card ≤ 3 * (good d).card := by
  classical
  have hd' : 0 < d := by rw [hd]; positivity
  obtain ⟨e, he⟩ := select_indices hd
  let I := Fin (2 * t ^ 4)
  -- The choice of positions is constant under all sign masks.
  let J (y : Point d) := large x ∩ large y
  let toggle (s : Finset I) (y : Point d) := flip (s.map (e (J y))) y
  let small (y : Point d) := |corr x y| ≤ radius d t
  have hc (s : Finset I) (y : Point d) : toggle s (toggle s y) = y := by
    have hJ : J (toggle s y) = J y := by unfold J toggle; rw [large_flip]
    change flip (s.map (e (J (toggle s y)))) (flip (s.map (e (J y))) y) = _
    rw [hJ, flip_flip]
  have hcard (s : Finset I) : ((good d).filter small).card =
      ((good d).filter fun y => small (toggle s y)).card := by
    apply card_bij' (fun y _ => toggle s y) (fun y _ => toggle s y)
    · intro y hy
      rw [mem_filter, hc]
      exact ⟨flip_mem _ (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
    · intro y hy
      exact mem_filter.mpr ⟨flip_mem _ (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
    · exact fun y _ => hc s y
    · exact fun y _ => hc s y
  have hb (y : Point d) (hy : y ∈ good d) :
      t * (univ.filter fun s : Finset I => small (toggle s y)).card ≤ 3 * 2 ^ (2 * t ^ 4) := by
    let a (i : I) := coord x (e (J y) i) * coord y (e (J y) i)
    have hJ : 2 * t ^ 4 ≤ (J y).card := by have := common_large hx hy; unfold J; omega
    have ha (i : I) : (d : ℝ) ^ 2 ≤ |a i| := by
      obtain ⟨hi, hj⟩ := mem_inter.mp (he (J y) hJ i)
      have h₁ := (mem_filter.mp hi).2
      have h₂ := (mem_filter.mp hj).2
      unfold a
      rw [abs_mul]
      nlinarith only [mul_le_mul h₁ h₂ (by positivity) (abs_nonneg _), sq_nonneg (d : ℝ)]
    have hh := few_signs ht (show t ^ 4 ≤ 2 * t ^ 4 by omega) a (corr x y) _ (by positivity) ha
    simpa only [small, toggle, corr_flip, radius, a, I] using hh
  -- Count the exceptional pairs of a word and a mask in both orders.
  have hsum : (∑ s : Finset I, ((good d).filter fun y => small (toggle s y)).card) =
      ∑ y ∈ good d, (univ.filter fun s : Finset I => small (toggle s y)).card := by
    simp only [card_filter]
    rw [sum_comm]
  have hl := sum_le_sum hb
  rw [← mul_sum, ← hsum, sum_const, smul_eq_mul] at hl
  simp_rw [← hcard, sum_const, smul_eq_mul, card_univ, Fintype.card_finset, I,
    Fintype.card_fin] at hl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ (2 * t ^ 4) by positivity)
  unfold small at hl
  linarith only [hl]

/-- For `t > 0` and `d = 4t⁴`, at least a fraction `(t - 3)/(2t)` of the good words
have dot product strictly greater than `d²t` with any fixed good word. The subtraction
in `t - 3` is natural subtraction. -/
theorem positive_corr (ht : 0 < t) (hd : d = 4 * t ^ 4) {x : Point d} (hx : x ∈ good d) :
    (t - 3) * (good d).card ≤
      2 * t * ((good d).filter fun y => radius d t < corr x y).card := by
  let u := (good d).filter fun y => radius d t < corr x y
  let v := (good d).filter fun y => corr x y < -radius d t
  have hr (y : Point d) : corr x (flip univ y) = -corr x y := by
    simp [corr, coord_flip]
  have he : v.card = u.card := by
    apply card_bij' (fun y _ => flip univ y) (fun y _ => flip univ y)
    · intro y hy
      obtain ⟨hy', h⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨flip_mem _ hy', by rw [hr]; linarith⟩
    · intro y hy
      obtain ⟨hy', h⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨flip_mem _ hy', by rw [hr]; linarith⟩
    · exact fun y _ => flip_flip _ y
    · exact fun y _ => flip_flip _ y
  let w := (good d).filter fun y => |corr x y| ≤ radius d t
  have hs : good d ⊆ w ∪ (u ∪ v) := by
    intro y hy
    by_cases h : |corr x y| ≤ radius d t
    · exact mem_union_left _ (mem_filter.mpr ⟨hy, h⟩)
    rw [abs_le] at h
    exact mem_union_right _ (mem_union.mpr ((not_and_or.mp h).elim
      (fun h => .inr (mem_filter.mpr ⟨hy, lt_of_not_ge h⟩))
      (fun h => .inl (mem_filter.mpr ⟨hy, lt_of_not_ge h⟩))))
  have hc : (good d).card ≤ w.card + (u.card + v.card) :=
    (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add le_rfl (card_union_le ..)))
  rw [he] at hc
  have hh : t * w.card ≤ 3 * (good d).card := few_small_corr ht hd hx
  rw [Nat.sub_mul]
  change t * (good d).card - _ ≤ 2 * t * u.card
  apply Nat.sub_le_iff_le_add.mpr
  linarith only [Nat.mul_le_mul_left t hc, hh]

end

end MathlibExt.GraphTheory.AntipodalGrid
