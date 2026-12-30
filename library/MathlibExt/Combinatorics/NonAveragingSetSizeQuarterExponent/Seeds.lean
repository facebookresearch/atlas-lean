/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# A subset sum that absorbs short translations

A word may repeat a letter, but both its initial and its translated representations are sums
of genuine subsets. We count exits from the first support, not preimages in its powerset.
-/

open Finset
open scoped Pointwise

namespace NonAveraging

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {A B H J : Finset ℕ} {f : ℕ → G} {T α : ℝ}

/-- A signed sum of `n` letters from `f` indexed by `B`, with repetitions allowed. -/
public inductive Word (f : ℕ → G) (B : Finset ℕ) : ℕ → G → Prop
  | zero : Word f B 0 0
  | letter {b : ℕ} : b ∈ B → Word f B 1 (f b)
  | neg {n : ℕ} {v : G} : Word f B n v → Word f B n (-v)
  | add {m n : ℕ} {v w : G} : Word f B m v → Word f B n w → Word f B (m + n) (v + w)

/-- A fixed nonempty subset of `A ∖ B` whose sum plus any word of length at most `T` on `B`
is again the sum of a nonempty subset of `A ∖ B`. -/
@[expose] public def Flexible (A B : Finset ℕ) (f : ℕ → G) (T : ℝ) : Prop :=
  ∃ I ⊆ A \ B, I.Nonempty ∧ ∀ (n : ℕ) (v : G), (n : ℝ) ≤ T → Word f B n v →
    ∃ U ⊆ A \ B, U.Nonempty ∧ ∑ b ∈ U, f b = ∑ b ∈ I, f b + v

/-- Applying an additive homomorphism to all letters preserves flexibility, with the same
index sets and length bound. -/
public lemma Flexible.map (h : Flexible A B f T) (L : G →+ F) {g : ℕ → F}
    (he : ∀ a, L (f a) = g a) : Flexible A B g T := by
  obtain ⟨I, hI, hn, hf⟩ := h
  refine ⟨I, hI, hn, ?_⟩
  intro n v hn' hv
  have hl : ∃ w, Word f B n w ∧ L w = v := by
    clear hn'
    induction hv with
    | zero => exact ⟨0, .zero, map_zero L⟩
    | @letter b hb => exact ⟨_, .letter hb, he b⟩
    | neg _ ih =>
      obtain ⟨w, hw, rfl⟩ := ih
      exact ⟨_, .neg hw, map_neg L w⟩
    | add _ _ ih ik =>
      obtain ⟨w, hw, rfl⟩ := ih
      obtain ⟨z, hz, rfl⟩ := ik
      exact ⟨_, .add hw hz, map_add L w z⟩
  obtain ⟨w, hw, rfl⟩ := hl
  obtain ⟨U, hU, hn'', e⟩ := hf n w hn' hw
  exact ⟨U, hU, hn'', by simpa only [map_sum, he, map_add] using congrArg L e⟩

variable [DecidableEq G]

/-- All subset sums of the indexed family restricted to `H`, including the empty sum.
Unlike `Finset.subsetSum`, equal values at distinct indices count as separate letters. -/
@[expose] public def sums (f : ℕ → G) (H : Finset ℕ) : Finset G :=
  H.powerset.image fun U ↦ U.sum f

/-- A sum belongs to `sums f H` exactly when a subset of `H` represents it. -/
public lemma mem_sums {v : G} : v ∈ sums f H ↔ ∃ U ⊆ H, U.sum f = v := by
  simp [sums]

/-- The support of indexed subset sums is nonempty, even for the empty family. -/
public lemma sums_nonempty (f : ℕ → G) (H : Finset ℕ) : (sums f H).Nonempty :=
  ⟨0, mem_sums.mpr ⟨∅, empty_subset _, sum_empty⟩⟩

/-- For disjoint index sets the sum of the two supports is contained in the support of the union. -/
public lemma add_sums (f : ℕ → G) (h : Disjoint H J) :
    sums f H + sums f J ⊆ sums f (H ∪ J) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  obtain ⟨U, hU, rfl⟩ := mem_sums.mp hx
  obtain ⟨V, hV, rfl⟩ := mem_sums.mp hy
  exact mem_sums.mpr ⟨U ∪ V, union_subset_union hU hV, sum_union (h.mono hU hV)⟩

private def exits (Z : Finset G) (v : G) : ℕ := #{z ∈ Z | z + v ∉ Z}

private lemma exits_neg (Z : Finset G) (v : G) : exits Z (-v) = exits Z v := by
  have he (w : G) : #{z ∈ Z | z + w ∈ Z} ≤ #{z ∈ Z | z + -w ∈ Z} := by
    refine card_le_card_of_injOn (fun z ↦ z + w) ?_ (add_left_injective w).injOn
    intro z hz
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h₂, by simpa using h₁⟩
  have hh := he (-v)
  rw [neg_neg] at hh
  have h₁ := Z.card_filter_add_card_filter_not (fun z ↦ z + v ∈ Z)
  have h₂ := Z.card_filter_add_card_filter_not (fun z ↦ z + -v ∈ Z)
  unfold exits
  have := he v
  omega

private lemma exits_add (Z : Finset G) (v w : G) :
    exits Z (v + w) ≤ exits Z v + exits Z w := by
  let D := Z.filter fun z ↦ z + (v + w) ∉ Z
  let E := Z.filter fun z ↦ z + v ∉ Z
  have hh : (D \ E).card ≤ exits Z w := by
    refine card_le_card_of_injOn (fun z ↦ z + v) ?_ (add_left_injective v).injOn
    intro z hz
    obtain ⟨hd, he⟩ := mem_sdiff.mp hz
    obtain ⟨hz, hn⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨by_contra fun h ↦ he (mem_filter.mpr ⟨hz, h⟩),
      by simpa only [add_assoc] using hn⟩
  rw [add_comm (exits Z v)]
  exact (card_le_card_sdiff_add_card (s := D) (t := E)).trans (Nat.add_le_add_right hh E.card)

private lemma exits_insert {b : ℕ} (hb : b ∉ H) (f : ℕ → G) :
    exits (sums f H) (f b) + (sums f H).card ≤ (sums f (insert b H)).card := by
  have hsub : sums f H ⊆ sums f (insert b H) := image_mono _ (powerset_mono.mpr (subset_insert _ _))
  rw [← card_sdiff_add_card_eq_card hsub]
  refine Nat.add_le_add_right (card_le_card_of_injOn (fun z ↦ z + f b) ?_
    (add_left_injective _).injOn) _
  intro z hz
  obtain ⟨hz, hnot⟩ := mem_filter.mp hz
  obtain ⟨U, hU, rfl⟩ := mem_sums.mp hz
  exact mem_sdiff.mpr ⟨mem_sums.mpr ⟨insert b U, insert_subset_insert b hU,
    by rw [sum_insert (fun h ↦ hb (hU h)), add_comm]⟩, hnot⟩

private lemma exits_word (h : ∀ b ∈ B,
    ((sums f (insert b H)).card : ℝ) ≤ (1 + α) * (sums f H).card)
    (hb : Disjoint B H) {n : ℕ} {v : G} (hw : Word f B n v) :
    (exits (sums f H) v : ℝ) ≤ n * α * (sums f H).card := by
  induction hw with
  | zero => simp [exits]
  | @letter b hb' =>
    have hi : (exits (sums f H) (f b) : ℝ) + (sums f H).card ≤ (sums f (insert b H)).card := by
      exact_mod_cast exits_insert (disjoint_left.mp hb hb') f
    push_cast
    linarith [h b hb']
  | neg _ ih => rwa [exits_neg]
  | @add m n v w _ _ ih ik =>
    have hi : (exits (sums f H) (v + w) : ℝ) ≤ (exits (sums f H) v : ℝ) + exits (sums f H) w := by
      exact_mod_cast exits_add (sums f H) v w
    push_cast
    linarith

private lemma many (Z Y : Finset G) (r : ℕ) (h : (Z + Y).card * r < Z.card * Y.card) :
    ∃ p ∈ Z + Y, r < #{z ∈ Z | p - z ∈ Y} := by
  obtain ⟨p, hp, hk⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Z ×ˢ Y)
    (t := Z + Y) (n := r) (f := fun w ↦ w.1 + w.2)
    (fun _ hw ↦ add_mem_add (mem_product.mp hw).1 (mem_product.mp hw).2)
    (by rw [card_product]; exact h)
  refine ⟨p, hp, hk.trans_le (card_le_card_of_injOn Prod.fst ?_ ?_)⟩
  · rintro ⟨z, y⟩ hm
    obtain ⟨hp', he⟩ := mem_filter.mp hm
    obtain ⟨hz, hy⟩ := mem_product.mp hp'
    change z + y = p at he
    exact mem_filter.mpr ⟨hz, by change p - z ∈ Y; rw [← he, add_sub_cancel_left]; exact hy⟩
  · rintro ⟨a, b⟩ hx ⟨c, d⟩ hy h
    have hx' : a + b = p := (mem_filter.mp hx).2
    have hy' : c + d = p := (mem_filter.mp hy).2
    change a = c at h
    subst c
    exact Prod.ext rfl (add_left_cancel (hx'.trans hy'.symm))

private lemma absorb (Z Y : Finset G) (p v : G) (h : exits Z v < #{z ∈ Z | p - z ∈ Y}) :
    p + v ∈ Z + Y := by
  by_contra hn
  apply h.not_ge
  apply card_le_card
  intro z hz
  obtain ⟨hz, hy⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hz, fun he ↦ hn ?_⟩
  exact mem_add.mpr ⟨z + v, he, p - z, hy, by abel⟩

/-- Suppose `H,J` are disjoint subsets of `A ∖ B` leaving a spare index there, and adjoining
any index of `B` multiplies the support size of `H` by at most `1 + α`. For nonnegative `T,α`,
if the size of the joint support times `T α` is less than the support size of `J`, a fixed
nonempty subset of `A ∖ B` absorbs all signed words of length at most `T` on `B`. -/
public theorem flexible_of_seeds (hH : H ⊆ A \ B) (hJ : J ⊆ A \ B) (hd : Disjoint H J)
    (ha : ∃ a ∈ A \ B, a ∉ H ∪ J) (hT : 0 ≤ T) (hα : 0 ≤ α)
    (h : ∀ b ∈ B, ((sums f (insert b H)).card : ℝ) ≤ (1 + α) * (sums f H).card)
    (hs : ((sums f H + sums f J).card : ℝ) * (T * α) < (sums f J).card) :
    Flexible A B f T := by
  obtain ⟨a, ha, hnot⟩ := ha
  let Z := sums f H
  let Y := sums f J
  let r := ⌊T * α * Z.card⌋₊
  have hr : (Z + Y).card * r < Z.card * Y.card := by
    have hz : (0 : ℝ) < Z.card := by exact_mod_cast card_pos.mpr (sums_nonempty f H)
    have hr' : (r : ℝ) ≤ T * α * Z.card := Nat.floor_le (by positivity)
    have hh := mul_lt_mul_of_pos_right hs hz
    change ((Z + Y).card : ℝ) * (T * α) * Z.card < Y.card * (Z.card : ℝ) at hh
    rw [mul_assoc, mul_comm (Y.card : ℝ)] at hh
    exact_mod_cast (mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (Z + Y).card)).trans_lt hh
  obtain ⟨p, hp, hm⟩ := many Z Y r hr
  have rep (v : G) (hv : v ∈ Z + Y) :
      ∃ U ⊆ A \ B, U.Nonempty ∧ ∑ b ∈ U, f b = f a + v := by
    obtain ⟨U, hU, he⟩ := mem_sums.mp (add_sums f hd hv)
    exact ⟨insert a U, insert_subset ha (hU.trans (union_subset hH hJ)), insert_nonempty _ _,
      by rw [sum_insert (fun h' ↦ hnot (hU h')), he]⟩
  obtain ⟨I, hI, hn, he⟩ := rep p hp
  refine ⟨I, hI, hn, ?_⟩
  intro n v hn' hw
  have hb : Disjoint B H := disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_sdiff.mp (hH h₂)).2 h₁
  have hh : exits Z v ≤ r := Nat.le_floor <| (exits_word h hb hw).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn' hα) (Nat.cast_nonneg _))
  rw [he, add_assoc]
  exact rep _ (absorb Z Y p v (hh.trans_lt hm))

end NonAveraging
