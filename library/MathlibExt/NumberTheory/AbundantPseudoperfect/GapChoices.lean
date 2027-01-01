/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbundantPseudoperfect.TailMerge
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-!
# Subset sums from pairs with bounded gaps

For `d > 0`, a bucket with more than `d` distinct integers contains two at least `d`
apart. Removing pairs in succession gives independent choices of a lower
or upper endpoint. Equal gaps give a progression, and gaps bounded by an
existing interval's width extend it.
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

variable {S A : Finset ℕ} {H D d k m l w : ℕ}

private lemma find_pair (hD : 0 < D) (hd : 0 < d)
    (hS : ∀ x ∈ S, x < H * D) (hc : H * d < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x < y ∧ d ≤ y - x ∧ y - x ≤ D := by
  have hm (x) (hx : x ∈ S) : x / D ∈ Finset.range H :=
    Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hD).mpr (hS x hx))
  obtain ⟨r, -, hr⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := (· / D)) (n := d) hm (by simpa)
  let T := S.filter (fun x ↦ x / D = r)
  have hn : T.Nonempty := Finset.card_pos.mp (hd.trans hr)
  let x := T.min' hn
  let y := T.max' hn
  obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp (T.min'_mem hn)
  obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp (T.max'_mem hn)
  have hsub : T ⊆ Finset.Icc x y :=
    fun z hz ↦ Finset.mem_Icc.mpr ⟨T.min'_le z hz, T.le_max' z hz⟩
  have hi := hr.trans_le (Finset.card_le_card hsub)
  rw [Nat.card_Icc] at hi
  have hxl : r * D ≤ x := (Nat.le_div_iff_mul_le hD).mp hx'.ge
  have hyu : y < (r + 1) * D := (Nat.div_lt_iff_lt_mul hD).mp (hy' ▸ Nat.lt_succ_self _)
  rw [add_mul, one_mul] at hyu
  exact ⟨x, hx, y, hy, by omega, by omega, by omega⟩

private lemma choices (hD : 0 < D) (hd : 0 < d)
    (hS : ∀ x ∈ S, x < H * D) (hc : H * d + 2 * k ≤ S.card) :
    ∃ l ≤ k * (H * D), ∃ g : ℕ → ℕ, (∀ i < k, d ≤ g i ∧ g i ≤ D) ∧
      ∀ F ⊆ Finset.range k, ∃ s ⊆ S, ∑ i ∈ s, i = l + ∑ i ∈ F, g i := by
  induction k generalizing S with
  | zero =>
    refine ⟨0, by simp, fun _ ↦ 0, by simp, fun F hF ↦ ⟨∅, Finset.empty_subset _, ?_⟩⟩
    simp
  | succ k ih =>
    obtain ⟨x, hx, y, hy, hxy, hlow, hupp⟩ := find_pair hD hd hS (by omega)
    let T := (S.erase x).erase y
    have hT : T ⊆ S := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
    have hcard : H * d + 2 * k ≤ T.card := by
      unfold T
      rw [Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨hxy.ne', hy⟩), Finset.card_erase_of_mem hx]
      omega
    obtain ⟨l, hl, g, hg, hs⟩ := ih (fun z hz ↦ hS z (hT hz)) hcard
    let f (i : ℕ) := if i = k then y - x else g i
    refine ⟨l + x, ?_, f, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add hl (hS x hx).le
    · intro i hi
      by_cases e : i = k
      · simpa [f, e] using And.intro hlow hupp
      · simpa [f, e] using hg i (by omega)
    · intro F hF
      have hsub : F.erase k ⊆ Finset.range k := by
        intro i hi
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
        have := Finset.mem_range.mp (hF hm)
        exact Finset.mem_range.mpr (by omega)
      obtain ⟨s, hst, hsum⟩ := hs _ hsub
      have he : ∑ i ∈ F.erase k, f i = ∑ i ∈ F.erase k, g i :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1
      by_cases hk : k ∈ F
      · refine ⟨insert y s, Finset.insert_subset hy (hst.trans hT), ?_⟩
        have hy' : y ∉ s := fun h ↦ Finset.notMem_erase y _ (hst h)
        rw [Finset.sum_insert hy', hsum, ← Finset.add_sum_erase _ f hk, he, show f k = y - x by
          simp [f]]
        omega
      · refine ⟨insert x s, Finset.insert_subset hx (hst.trans hT), ?_⟩
        have hx' : x ∉ s := fun h ↦ Finset.notMem_erase x _ (Finset.mem_of_mem_erase (hst h))
        rw [Finset.erase_eq_of_notMem hk] at he hsum
        rw [Finset.sum_insert hx', hsum, he]
        omega

/-- For `D > 0`, at least `H + 2 D m` distinct naturals below `H D` give
a progression of subset sums of `m` steps, each of the same size in `[1,D]`,
starting at most at `D m (H D)`. -/
public theorem progression (hD : 0 < D) (hS : ∀ x ∈ S, x < H * D)
    (hc : H + 2 * (D * m) ≤ S.card) :
    ∃ l ≤ D * m * (H * D), ∃ d, 0 < d ∧ d ≤ D ∧
      ∀ j ≤ m, ∃ s ⊆ S, ∑ i ∈ s, i = l + d * j := by
  obtain ⟨l, hl, g, hg, hs⟩ := choices hD one_pos hS (k := D * m) (by simpa)
  have hm (i) (hi : i ∈ Finset.range (D * m)) : g i ∈ Finset.Icc 1 D :=
    Finset.mem_Icc.mpr (hg i (Finset.mem_range.mp hi))
  obtain ⟨d, hd, hm'⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := g) (n := m) hm ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hD⟩⟩ (by simp)
  refine ⟨l, hl, d, (Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2, ?_⟩
  intro j hj
  obtain ⟨F, hF, hcard⟩ := Finset.exists_subset_card_eq (hj.trans hm')
  obtain ⟨s, hsub, hsum⟩ := hs F (hF.trans (Finset.filter_subset ..))
  refine ⟨s, hsub, ?_⟩
  have he : ∑ i ∈ F, g i = ∑ _i ∈ F, d :=
    Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp (hF hi)).2
  rw [hsum, he, Finset.sum_const, hcard, smul_eq_mul, mul_comm]

/-- Given a covered interval of width `w` and `0 < d`, `0 < D ≤ w + 1`,
a disjoint set of at least `H d + 2 k` naturals below `H D` increases
the width by `k d` at a cost of at most `k (H D)` in the starting point. -/
public theorem Cover.widen (hA : Cover A l w) (hne : Disjoint A S) (hd : 0 < d)
    (hD : 0 < D) (hw : D ≤ w + 1) (hS : ∀ x ∈ S, x < H * D)
    (hc : H * d + 2 * k ≤ S.card) :
    ∃ L ≤ l + k * (H * D), Cover (A ∪ S) L (w + k * d) := by
  obtain ⟨r, hr, g, hg, hs⟩ := choices hD hd hS hc
  refine ⟨l + r, Nat.add_le_add_left hr l, ?_⟩
  intro j hj
  have hle : k * d ≤ ∑ i ∈ Finset.range k, g i := by
    simpa using Finset.sum_le_sum (s := Finset.range k) (f := fun _ ↦ d) (g := g)
      (fun i hi ↦ (hg i (Finset.mem_range.mp hi)).1)
  -- The first prefix that reaches the missing part cannot overshoot the target.
  have hk : j ≤ w + ∑ x ∈ Finset.range k, g x := by omega
  have hex : ∃ i, j ≤ w + ∑ x ∈ Finset.range i, g x := ⟨k, hk⟩
  have hi := Nat.find_min' hex hk
  have hu := Nat.find_spec hex
  have hsum : ∑ x ∈ Finset.range (Nat.find hex), g x ≤ j := by
    cases h : Nat.find hex with
    | zero => simp
    | succ i =>
      have hlt : i < Nat.find hex := by omega
      have := Nat.find_min hex hlt
      have := (hg i (hlt.trans_le hi)).2
      rw [Finset.sum_range_succ]
      omega
  obtain ⟨a, ha, hsa⟩ := hA (j - ∑ x ∈ Finset.range (Nat.find hex), g x) (by omega)
  obtain ⟨b, hb, hsb⟩ := hs _ (Finset.range_mono hi)
  refine ⟨a ∪ b, Finset.union_subset_union ha hb, ?_⟩
  rw [Finset.sum_union (Disjoint.mono ha hb hne), hsa, hsb]
  omega

end MathlibExt.NumberTheory.AbundantPseudoperfect
