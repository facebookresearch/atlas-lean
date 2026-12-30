/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max

/-!
# From translations to minimum equidistance

Delete a point of minimum degree if it sees fewer than half the current average
number of neighbors. It contributes at most twice its degree to the ordered count.
-/

open Finset

namespace MathlibExt.Geometry.Equidistance

variable {E : Type*} [MetricSpace E]

open Classical in
private noncomputable def pairs (s : Finset E) (d : ℝ) :=
  (s ×ˢ s).filter fun xy ↦ dist xy.1 xy.2 = d

open Classical in
private theorem delete_bound (s : Finset E) (d : ℝ) (x : E) :
    (pairs s d).card ≤ (pairs (s.erase x) d).card + 2 * (s.filter fun y ↦ dist x y = d).card := by
  let N := s.filter fun y ↦ dist x y = d
  have hb : pairs s d ⊆ pairs (s.erase x) d ∪ (({x} ×ˢ N) ∪ (N ×ˢ {x})) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨hab, he⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    by_cases hax : a = x
    · subst a
      exact mem_union_right _ (mem_union_left _ (mem_product.mpr
        ⟨mem_singleton_self x, mem_filter.mpr ⟨hb, he⟩⟩))
    by_cases hbx : b = x
    · subst b
      exact mem_union_right _ (mem_union_right _ (mem_product.mpr
        ⟨mem_filter.mpr ⟨ha, (dist_comm _ _).trans he⟩, mem_singleton_self x⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_erase.mpr ⟨hax, ha⟩, mem_erase.mpr ⟨hbx, hb⟩⟩, he⟩)
  apply (card_le_card hb).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  simpa [card_product, N, two_mul] using card_union_le ({x} ×ˢ N) (N ×ˢ {x})

open Classical in
private theorem peel (s : Finset E) (hs : s.Nonempty) (d : ℝ) :
    ∃ (t : Finset E) (k : ℕ), t.Nonempty ∧ t ⊆ s ∧ (pairs s d).card ≤ 2 * k * s.card ∧
      ∀ x ∈ t, k ≤ (t.filter fun y ↦ dist x y = d).card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let deg := fun x ↦ (s.filter fun y ↦ dist x y = d).card
    obtain ⟨x, hx, hmin⟩ := s.exists_min_image deg hs
    by_cases h : (pairs s d).card ≤ 2 * deg x * s.card
    · exact ⟨s, deg x, hs, Subset.refl _, h, hmin⟩
    have hb : (pairs s d).card ≤ (pairs (s.erase x) d).card + 2 * deg x := delete_bound s d x
    have hcard : (s.erase x).card + 1 = s.card := card_erase_add_one hx
    have hne : (s.erase x).Nonempty := by
      by_contra hempty
      have he := not_nonempty_iff_eq_empty.mp hempty
      rw [he] at hb hcard
      simp only [pairs, empty_product, filter_empty, card_empty, zero_add] at hb
      simp only [card_empty, zero_add] at hcard
      exact h (by rw [← hcard, mul_one]; exact hb)
    obtain ⟨t, k, ht, hsub, hcount, hk⟩ := ih _ (erase_ssubset hx) hne
    refine ⟨t, k, ht, hsub.trans (erase_subset _ _), ?_, hk⟩
    by_cases hle : deg x ≤ k
    · rw [← hcard, mul_add, mul_one]
      exact hb.trans (Nat.add_le_add hcount (Nat.mul_le_mul_left _ hle))
    · exfalso
      apply h
      rw [← hcard, mul_add, mul_one]
      exact hb.trans (Nat.add_le_add_right (hcount.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_of_not_ge hle)))) _)

private theorem translations {α : Type*} [AddCommGroup α] (f : α → EuclideanSpace ℝ (Fin 2))
    (hf : Function.Injective f) (A C W : Finset α) (hA : A ⊆ C)
    (hadd : ∀ a ∈ A, ∀ w ∈ W, a + w ∈ C) (d : ℝ)
    (hd : ∀ a ∈ A, ∀ w ∈ W, dist (f a) (f (a + w)) = d) :
    A.card * W.card ≤ (pairs (C.image f) d).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun aw : α × α ↦ (f aw.1, f (aw.1 + aw.2)))
  · rintro ⟨a, w⟩ haw
    obtain ⟨ha, hw⟩ := mem_product.mp haw
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem f (hA ha),
      mem_image_of_mem f (hadd a ha w hw)⟩, hd a ha w hw⟩
  · rintro ⟨a, w⟩ _ ⟨a', w'⟩ _ h
    have he : a = a' := hf (congrArg Prod.fst h)
    subst a'
    have hw : w = w' := add_left_cancel (hf (show f (a + w) = f (a + w') from
      congrArg Prod.snd h))
    rw [hw]

open Classical in
/-- Suppose `A` is a nonempty subset of the finite set `C` in a ring embedded in `ℂ`.
For a finite set `W` of translations of common positive length `d` in that embedding,
assume `A+W ⊆ C`. There is a nonempty planar set with at most `#C` points and at least
`k` other points at distance `d` from each point, where `#A * #W ≤ 2k * #C`. -/
public theorem translation_minimum {α : Type*} [Ring α] (j : α →+* ℂ) (hj : Function.Injective j)
    (A C W : Finset α) (ha : A.Nonempty) (hA : A ⊆ C)
    (hadd : ∀ a ∈ A, ∀ w ∈ W, a + w ∈ C) {d : ℝ} (hd : 0 < d)
    (hw : ∀ w ∈ W, ‖j w‖ = d) :
    ∃ (t : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ), t.Nonempty ∧ t.card ≤ C.card ∧
      A.card * W.card ≤ 2 * k * C.card ∧
      ∀ x ∈ t, k ≤ ((t.erase x).filter fun y ↦ dist x y = d).card := by
  let f := Complex.orthonormalBasisOneI.repr ∘ j
  have hf : Function.Injective f := Complex.orthonormalBasisOneI.repr.injective.comp hj
  have hb := translations f hf A C W hA hadd d (by
    intro a _ w h
    unfold f
    rw [Function.comp_apply, Function.comp_apply,
      Complex.orthonormalBasisOneI.repr.isometry.dist_eq, map_add, dist_comm, dist_eq_norm,
      add_sub_cancel_left, hw w h])
  obtain ⟨t, k, ht, ht', hn, hk⟩ := peel (C.image f) ((ha.mono hA).image f) d
  rw [card_image_of_injective _ hf] at hn
  refine ⟨t, k, ht, (card_le_card ht').trans card_image_le, hb.trans hn, ?_⟩
  intro x hx
  apply (hk x hx).trans
  apply card_le_card
  intro y hy
  obtain ⟨hy', he⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, hy'⟩, he⟩
  intro h
  exact hd.ne (by simpa [h] using he)

end MathlibExt.Geometry.Equidistance
