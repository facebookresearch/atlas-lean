/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Stages

/-!
# Finite prices and cheap complements for the limiting family

In any family containing the base marks, every clopen has finite cost. For each positive
level `k` there are `t > 0` rows of `2 * t` pairwise disjoint cells per row such that, for
every choice of one cell per row, the complement of their union costs at most `(1 / 2) ^ k`.
At every limiting layer the same conclusion holds with any prescribed positive cost bound.

## References

* [M. Talagrand, *Maharam's problem*
  (§3, (3.4) and Proposition 3.2; §4, Theorem 4.1)][talagrand2006maharam]
-/

@[expose] public section

open Finset TopologicalSpace
open scoped NNReal ENNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- An avoidance set has at most the price assigned to its base mark. -/
theorem cost_avoid_le {C : Set (Mark Event)} (hC : baseFamily ⊆ C) {k : ℕ} (hk : 0 < k)
    {I : Finset ℕ} (hne : I.Nonempty) (h0 : 0 ∉ I) (hc : I.card ≤ baseBudget k) (z : Point) :
    coverCost C (avoid I z) ≤ price k (baseBudget k) I.card :=
  coverCost_le_weight (m := ⟨avoid I z, I, price k (baseBudget k) I.card⟩)
    (hC ⟨k, hk, hne, h0, hc, rfl, z, rfl⟩)

/-- Two single-coordinate avoidance sets cover the whole space at finite cost. -/
theorem coverCost_ne_top {C : Set (Mark Event)} (hC : baseFamily ⊆ C) (a : Event) :
    coverCost C a ≠ ⊤ := by
  let z : Point := fun _ ↦ ⟨0, by positivity⟩
  let u : Point := fun n ↦ if h : n = 1 then h ▸ (1 : Fin (2 ^ 1)) else z n
  have hcover : (⊤ : Event) ≤ avoid {1} z ⊔ avoid {1} u := by
    intro x _
    change x ∈ avoid {1} z ∨ x ∈ avoid {1} u
    by_cases hx : x 1 = z 1
    · right
      rw [mem_avoid]
      simpa only [mem_singleton, forall_eq] using (show x 1 ≠ u 1 by rw [hx]; decide)
    · left
      simpa [mem_avoid] using hx
  have hc : ({1} : Finset ℕ).card ≤ baseBudget 1 := by
    rw [card_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (by unfold baseBudget; positivity)
  have hfin (v : Point) : coverCost C (avoid {1} v) < ⊤ :=
    (cost_avoid_le hC (k := 1) (by decide) (singleton_nonempty _) (by decide) hc v).trans_lt
      ENNReal.coe_lt_top
  exact ((coverCost_mono C (le_top.trans hcover)).trans_lt ((coverCost_sup_le C _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hfin z, hfin u⟩))).ne

/-- At level `k`, use `baseBudget k` sufficiently late coordinates so each has room for twice
that many disjoint cells. All complements obtained by selecting one cell per row are cheap. -/
theorem cheap_blocks {C : Set (Mark Event)} (hC : baseFamily ⊆ C) {k : ℕ} (hk : 0 < k) :
    ∃ (t : ℕ) (_ : 0 < t) (p : Fin t → Fin (2 * t) → Event),
      (∀ i, Pairwise (fun j l ↦ Disjoint (p i j) (p i l))) ∧
      ∀ f : Fin t → Fin (2 * t), coverCost C (univ.sup (fun i ↦ p i (f i)))ᶜ ≤
        ((1 / 2 : ℝ≥0) ^ k : ℝ≥0) := by
  classical
  let t := baseBudget k
  have ht : 0 < t := by dsimp [t, baseBudget]; positivity
  let c (i : Fin t) := 2 * t + i.val
  have hinj : Function.Injective c := fun i j h ↦ Fin.ext (Nat.add_left_cancel h)
  have hc (i : Fin t) : 2 * t ≤ 2 ^ c i := (Nat.le_add_right _ _).trans (c i).lt_two_pow_self.le
  let p (i : Fin t) (j : Fin (2 * t)) := cell (c i) (Fin.castLE (hc i) j)
  refine ⟨t, ht, p, fun i _ _ h ↦ disjoint_cell _ (fun he ↦
    h (Fin.ext (congrArg (@Fin.val (2 ^ c i)) he))), ?_⟩
  intro f
  let I := univ.image c
  have hcard : I.card = t := by simp [I, card_image_of_injective _ hinj]
  have hzero : 0 ∉ I := by
    rintro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    dsimp [c] at hi
    omega
  have hpos : I.Nonempty := card_pos.mp (hcard ▸ ht)
  let z (n : ℕ) : Fin (2 ^ n) := if h : ∃ i, c i = n then
    ⟨(f h.choose).val, (f h.choose).isLt.trans_le (h.choose_spec ▸ hc h.choose)⟩
    else ⟨0, by positivity⟩
  have hz (i : Fin t) : z (c i) = Fin.castLE (hc i) (f i) := by
    have he : ∃ j, c j = c i := ⟨i, rfl⟩
    apply Fin.ext
    simp [z, he, hinj he.choose_spec]
  have hle : (univ.sup fun i ↦ p i (f i))ᶜ ≤ avoid I z := by
    apply compl_le_compl
    apply Finset.sup_le
    intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    rw [hz]
    exact le_sup (f := fun i ↦ p i (f i)) (mem_univ i)
  refine (coverCost_mono C hle).trans ?_
  have h := cost_avoid_le hC hk hpos hzero hcard.le z
  simpa only [hcard, t, price_full _ _ ht] using h

/-- The limiting family has the cheap-complement property at every positive real tolerance. -/
theorem limit_cheap_complements (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t : ℕ) (_ : 0 < t) (p : Fin t → Fin (2 * t) → Event),
      (∀ i, Pairwise (fun j l ↦ Disjoint (p i j) (p i l))) ∧
      ∀ f : Fin t → Fin (2 * t), (limitCost r (univ.sup (fun i ↦ p i (f i)))ᶜ).toReal ≤ δ := by
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨k, hk, hsmall⟩ := ((Filter.eventually_gt_atTop 0).and
    (hlim.eventually_lt_const hδ)).exists
  obtain ⟨t, ht, p, hp, h⟩ := cheap_blocks (C := limitFamily r) Set.subset_union_left hk
  refine ⟨t, ht, p, hp, fun f ↦ ?_⟩
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top (h f)).trans (by exact_mod_cast hsmall.le)

end MathlibExt.MeasureTheory.Talagrand
