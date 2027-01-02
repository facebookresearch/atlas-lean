/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SumProductPrimeCover
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Expansion by projecting a Cartesian square

For a subset `B` of the prime field of order `p` with at least two elements
and `2 |B|² ≤ p`, project `B × B` along a suitable slope. A slope outside the
ratios of differences separates the points. If the ratios fill the field,
average the number of collisions over all slopes. Clearing a denominator
puts a scaled copy of the chosen projection in a sum of three differences
of products.
-/

namespace MathlibExt.NumberTheory.DisjointUnitSums

open Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

private abbrev Point (p : ℕ) := ZMod p × ZMod p

private def project (t : ZMod p) (x : Point p) := x.1 + t * x.2

private def collisions (S : Finset (Point p)) (t : ZMod p) :=
  (S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ project t z.1 = project t z.2

private theorem slope_unique {x y : Point p} (hne : x ≠ y) {s t : ZMod p}
    (hs : project s x = project s y) (ht : project t x = project t y) : s = t := by
  unfold project at *
  have hy : x.2 ≠ y.2 := by
    intro h
    rw [h] at hs
    exact hne (Prod.ext (add_right_cancel hs) h)
  apply mul_right_cancel₀ (sub_ne_zero.mpr hy)
  linear_combination hs - ht

private theorem collision_bound (S : Finset (Point p)) :
    ∑ t : ZMod p, (collisions S t).card ≤ S.card ^ 2 := by
  have hd : (↑(univ : Finset (ZMod p)) : Set (ZMod p)).PairwiseDisjoint (collisions S) := by
    intro s _ t _ hst
    change Disjoint (collisions S s) (collisions S t)
    rw [disjoint_left]
    intro z hz hz'
    exact hst (slope_unique (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2
      (mem_filter.mp hz').2.2)
  rw [← card_biUnion hd, pow_two, ← card_product]
  refine card_le_card fun x hx => ?_
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp hi).1

private theorem large_projection (S : Finset (Point p)) (h : 2 * S.card ≤ p) :
    ∃ t : ZMod p, S.card ≤ 2 * (S.image (project t)).card := by
  obtain ⟨t, _, ht⟩ := exists_min_image (univ : Finset (ZMod p))
    (fun u => (collisions S u).card) univ_nonempty
  have h1 : p * (collisions S t).card ≤ S.card ^ 2 := by
    refine le_trans ?_ (collision_bound S)
    simpa [nsmul_eq_mul, ZMod.card] using
      (sum_le_sum ht : ∑ _u : ZMod p, (collisions S t).card ≤ ∑ u : ZMod p, (collisions S u).card)
  have h2 : 2 * (collisions S t).card ≤ S.card := by
    by_cases hs : S.card = 0
    · have hp := (Fact.out : p.Prime).ne_zero
      simp [hs, hp] at h1
      simp [h1]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hs)
    nlinarith [Nat.mul_le_mul_right (collisions S t).card h]
  let C := (collisions S t).image Prod.fst
  have he : Set.InjOn (project t) (↑(S \ C)) := by
    intro x hx y hy hxy
    by_contra hne
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨(x, y), mem_filter.mpr
      ⟨mem_product.mpr ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1⟩, hne, hxy⟩, rfl⟩)
  have h3 := card_le_card (image_subset_image (f := project t) (sdiff_subset (s := S) (t := C)))
  rw [card_image_of_injOn he] at h3
  refine ⟨t, ?_⟩
  have h4 : C.card ≤ (collisions S t).card := card_image_le
  have h5 := card_sdiff_add_card_inter S C
  have h6 : (S ∩ C).card ≤ C.card := card_le_card inter_subset_right
  omega

private def Ratio (B : Finset (ZMod p)) (t : ZMod p) : Prop :=
  ∃ d ∈ B - B, d ≠ 0 ∧ t * d ∈ B - B

private theorem injOn_of_not_ratio {B : Finset (ZMod p)} {t : ZMod p} (h : ¬Ratio B t) :
    Set.InjOn (project t) (↑(B ×ˢ B)) := by
  intro x hx y hy he
  unfold project at he
  by_cases eq : y.2 = x.2
  · rw [eq] at he
    exact Prod.ext (add_right_cancel he) eq.symm
  refine False.elim (h ⟨_, sub_mem_sub (mem_product.mp hy).2 (mem_product.mp hx).2,
    sub_ne_zero.mpr eq, ?_⟩)
  rw [show t * (y.2 - x.2) = x.1 - y.1 by linear_combination -he]
  exact sub_mem_sub (mem_product.mp hx).1 (mem_product.mp hy).1

private theorem useful_slope (B : Finset (ZMod p)) (hb : 1 < B.card)
    (hs : 2 * B.card ^ 2 ≤ p) :
    ∃ t u : ZMod p, Ratio B t ∧ (u = t ∨ u = t + 1) ∧
      B.card ^ 2 ≤ 2 * ((B ×ˢ B).image (project u)).card := by
  rw [pow_two, ← card_product] at hs ⊢
  by_cases h : ∃ t, Ratio B t ∧ ¬Ratio B (t + 1)
  · obtain ⟨t, ht, hu⟩ := h
    refine ⟨t, _, ht, Or.inr rfl, ?_⟩
    rw [card_image_of_injOn (injOn_of_not_ratio hu)]
    omega
  push Not at h
  have all (n : ℕ) : Ratio B n := by
    induction n with
    | zero =>
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hb
      refine ⟨_, sub_mem_sub hx hy, sub_ne_zero.mpr hxy, ?_⟩
      simpa using (sub_mem_sub hx hx : x - x ∈ B - B)
    | succ n ih => simpa using h _ ih
  obtain ⟨t, ht⟩ := large_projection _ hs
  exact ⟨t, t, by simpa using all t.val, Or.inl rfl, ht⟩

@[expose] public section

/-- The set of sums of three terms of the form `ab - cd` in `ZMod p`, where `a, b, c, d`
range independently over `B` in each term. -/
def tripleDifference (B : Finset (ZMod p)) :=
  let D := B * B - B * B
  D + D + D

/-- If `p` is prime, `B` has at least two elements, and `2 |B|² ≤ p`, the sums
of three differences of products of two elements of `B` number at least `|B|² / 2`. -/
theorem tripleDifference_bound (B : Finset (ZMod p)) (hb : 1 < B.card)
    (hs : 2 * B.card ^ 2 ≤ p) : B.card ^ 2 ≤ 2 * (tripleDifference B).card := by
  obtain ⟨t, u, ⟨d, hd, hd0, htd⟩, hu, hc⟩ := useful_slope B hb hs
  let S := (B ×ˢ B).image (project u)
  have diff {x a : ZMod p} (hx : x ∈ B) (ha : a ∈ B - B) : a * x ∈ B * B - B * B := by
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_sub.mp ha
    rw [sub_mul]
    exact sub_mem_sub (mul_mem_mul hb hx) (mul_mem_mul hc hx)
  have sub : S.image (d * ·) ⊆ tripleDifference B := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    obtain ⟨hx, hy⟩ := mem_product.mp hv
    have ht := add_mem_add (diff hx hd) (diff hy htd)
    rcases hu with rfl | rfl
    · have hz : (0 : ZMod p) ∈ B * B - B * B := by
        simpa using sub_mem_sub (mul_mem_mul hx hx) (mul_mem_mul hx hx)
      rw [show d * project u v = d * v.1 + u * d * v.2 + 0 by unfold project; ring]
      exact add_mem_add ht hz
    · rw [show d * project (t + 1) v = d * v.1 + t * d * v.2 + d * v.2 by unfold project; ring]
      exact add_mem_add ht (diff hy hd)
  have h := card_le_card sub
  rw [card_image_of_injective _ (mul_right_injective₀ hd0)] at h
  exact hc.trans (Nat.mul_le_mul_left _ h)

/-- For a prime `p` and `B ⊆ ℤ/pℤ` with at least two elements, `2 |B|² ≤ p`
and `16 p³ < |B|⁸`, let `C` be the sums of three differences of products
from `B`. Every residue is of the form `x y + z + w` with `x, y, z, w ∈ C`. -/
theorem tripleDifference_cover (B : Finset (ZMod p)) (hb : 1 < B.card)
    (hs : 2 * B.card ^ 2 ≤ p) (hl : 16 * p ^ 3 < B.card ^ 8) :
    let C := tripleDifference B
    C * C + C + C = univ := by
  apply MetaMathlibExt.product_add_add_eq_univ_of_card_mul_gt
  have h := Nat.pow_le_pow_left (tripleDifference_bound B hb hs) 4
  apply Nat.lt_of_mul_lt_mul_left (a := 16)
  refine (hl.trans_le ?_)
  convert h using 1 <;> ring

end

end MathlibExt.NumberTheory.DisjointUnitSums
