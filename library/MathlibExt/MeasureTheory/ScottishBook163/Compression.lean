/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Projection
public import MathlibExt.MeasureTheory.ScottishBook163.CompactMarks

/-!
# Compressing cheap finite covers

At a finite stage where the whole space costs at least `2`, any event of rank at most `n` and
cost less than `1` has a finite cover of total weight at most `2` at that stage. Every mark in
the cover has carrier of rank at most `n` and all its indices at most `n`.

## References

* [M. Talagrand, *Maharam's problem* (§6, Lemma 6.3)][talagrand2006maharam]
-/

@[expose] public section

open Finset Filter TopologicalSpace
open scoped ENNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- Project every mark in a finite subfamily. Coincident projections are charged only once. -/
theorem project_family {k p : ℕ} (F : Finset (Mark Event)) (hF : ↑F ⊆ stage k p)
    (m n : ℕ) (z : Point) (hkeep : ∀ x ∈ F,
      x.indices.card ≤ 4 * (x.indices.filter (fun i ↦ m < i ∧ i ≤ n)).card) :
    ∃ G : Finset (Mark Event), (↑G : Set (Mark Event)) ⊆ stage k p ∧
      (∀ x ∈ F, pinPreimage m z x.carrier ≤ G.sup Mark.carrier) ∧
      (∀ y ∈ G, AtRank n y.carrier ∧ y.indices ⊆ range (n + 1)) ∧
      ∑ y ∈ G, (y.weight : ℝ≥0∞) ≤ 2 * ∑ x ∈ F, (x.weight : ℝ≥0∞) := by
  classical
  choose g hg hsub hr hI hw using fun x : F ↦
    project_mark (hF x.property) m n z (hkeep _ x.property)
  let G := univ.image g
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact hg i
  · intro x hx
    exact (hsub ⟨x, hx⟩).trans (le_sup (f := Mark.carrier) (mem_image_of_mem g (mem_univ _)))
  · intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact ⟨hr i, hI i⟩
  · calc ∑ y ∈ G, (y.weight : ℝ≥0∞) ≤ ∑ x : F, ((g x).weight : ℝ≥0∞) :=
           sum_image_le_of_nonneg (fun _ _ ↦ zero_le)
         _ ≤ ∑ x : F, 2 * (x.val.weight : ℝ≥0∞) := sum_le_sum (fun x _ ↦ by exact_mod_cast hw x)
         _ = _ := by rw [← mul_sum, sum_coe_sort (f := fun x : Mark Event ↦ (x.weight : ℝ≥0∞))]

/-- Zero is not used as a marked coordinate at any finite stage. -/
theorem zero_notMem_indices {k p : ℕ} {x : Mark Event} (hx : x ∈ stage k p) : 0 ∉ x.indices := by
  by_cases hb : x ∈ baseFamily
  · exact hb.choose_spec.2.2.1
  · obtain ⟨_, _, _, h⟩ := exists_layer_of_mem_stage hb k p hx
    exact h.2.1

private theorem rank_sup {n : ℕ} {F : Finset (Mark Event)}
    (h : ∀ m ∈ F, AtRank n m.carrier) : AtRank n (F.sup Mark.carrier) := by
  intro x y hxy
  change x ∈ (↑(F.sup Mark.carrier) : Set Point) ↔ y ∈ (↑(F.sup Mark.carrier) : Set Point)
  simp only [Clopens.coe_finset_sup, Set.mem_iUnion]
  exact exists_congr fun m ↦ exists_congr fun hm ↦ h m hm x y hxy

/-- Under a lower bound on the whole space, a cover costing less than one can be replaced by
a bounded-rank cover costing at most two. -/
theorem compress_low_cover {k p n : ℕ} {X : Event} (hrank : AtRank n X)
    (hfloor : 2 ≤ coverCost (stage k p) ⊤) (hlow : coverCost (stage k p) X < 1) :
    ∃ G : Finset (Mark Event), Covers (stage k p) X G ∧ (∑ y ∈ G, (y.weight : ℝ≥0∞)) ≤ 2 ∧
      ∀ y ∈ G, y.weight < 32 ∧ AtRank n y.carrier ∧ y.indices ⊆ range (n + 1) := by
  classical
  obtain ⟨F, hF, hsum⟩ := coverCost_lt_iff.mp hlow
  let E := F.filter fun x ↦ x.indices.card ≤ 2 * (x.indices.filter (· ≤ n)).card
  let D := F \ E
  let N := F.sup fun x ↦ x.indices.sup id
  have hsub : E ⊆ F := filter_subset _ _
  have hsub' : D ⊆ F := sdiff_subset
  have early (x : Mark Event) (hx : x ∈ E) :
      x.indices.card ≤ 4 * (x.indices.filter (fun i ↦ 0 < i ∧ i ≤ n)).card := by
    have he : x.indices.filter (fun i ↦ 0 < i ∧ i ≤ n) = x.indices.filter (· ≤ n) := by
      apply filter_congr
      intro i hi
      have h0 : i ≠ 0 := fun e ↦ zero_notMem_indices (hF.1 (hsub hx)) (e ▸ hi)
      simp [Nat.pos_of_ne_zero h0]
    rw [he]
    have h := (mem_filter.mp hx).2
    omega
  have late (x : Mark Event) (hx : x ∈ D) :
      x.indices.card ≤ 4 * (x.indices.filter (fun i ↦ n < i ∧ i ≤ N)).card := by
    obtain ⟨hxF, hxE⟩ := mem_sdiff.mp hx
    have hn : ¬ x.indices.card ≤ 2 * (x.indices.filter (· ≤ n)).card :=
      fun h ↦ hxE (mem_filter.mpr ⟨hxF, h⟩)
    have he : x.indices.filter (fun i ↦ n < i ∧ i ≤ N) = x.indices.filter (fun i ↦ ¬i ≤ n) := by
      apply filter_congr
      intro i hi
      have hiN : i ≤ N := (le_sup (f := id) hi).trans (le_sup (f := fun y ↦ y.indices.sup id) hxF)
      simp [hiN, not_le]
    rw [he]
    have heq := x.indices.card_filter_add_card_filter_not (fun i ↦ i ≤ n)
    omega
  let z₀ : Point := fun _ ↦ ⟨0, by positivity⟩
  obtain ⟨G, hG, hGE, hGr, hwG⟩ := project_family E (fun _ h ↦ hF.1 (hsub h)) 0 n z₀ early
  have hcost {H : Finset (Mark Event)} (hs : H ⊆ F) : 2 * ∑ x ∈ H, (x.weight : ℝ≥0∞) < 2 := by
    have hl := (sum_le_sum_of_subset_of_nonneg (f := fun x : Mark Event ↦ (x.weight : ℝ≥0∞)) hs
      (fun _ _ _ ↦ zero_le)).trans_lt hsum
    simpa only [mul_one] using ENNReal.mul_lt_mul_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hl
  have hGcheap := hwG.trans_lt (hcost hsub)
  refine ⟨G, ⟨hG, ?_⟩, hGcheap.le, fun y hy ↦ ⟨?_, hGr y hy⟩⟩
  · by_contra h
    obtain ⟨z, hzX, hzG⟩ := Set.not_subset_iff_exists_mem_notMem.mp h
    obtain ⟨H, hH, hHD, _, hwH⟩ := project_family D (fun _ hd ↦ hF.1 (hsub' hd)) n N z late
    have hcov : Covers (stage k p) ⊤ H := by
      refine ⟨hH, fun y _ ↦ ?_⟩
      let b := pin n z y
      have hzg : Agree n b z := fun i hi ↦ by simp [b, pin, hi]
      have hbX := (hrank _ _ hzg).mpr hzX
      have hbF : b ∈ (↑(F.sup Mark.carrier) : Set Point) := hF.2 hbX
      simp only [Clopens.coe_finset_sup, Set.mem_iUnion] at hbF
      obtain ⟨x, hxF, hbx⟩ := hbF
      by_cases hxE : x ∈ E
      · have hbE : b ∈ pinPreimage 0 z₀ x.carrier := by
          change pin 0 z₀ b ∈ x.carrier
          rw [pin_zero_eq]
          exact hbx
        exact (hzG ((rank_sup (fun m hm ↦ (hGr m hm).1) _ _ hzg).mp (hGE x hxE hbE))).elim
      · exact hHD x (mem_sdiff.mpr ⟨hxF, hxE⟩) (show y ∈ pinPreimage n z x.carrier from hbx)
    exact hfloor.not_gt ((coverCost_le hcov).trans_lt (hwH.trans_lt (hcost hsub')))
  · have hle := (single_le_sum (f := fun x : Mark Event ↦ (x.weight : ℝ≥0∞))
      (fun _ _ ↦ zero_le) hy).trans_lt hGcheap
    exact_mod_cast hle.trans (by norm_num : (2 : ℝ≥0∞) < 32)

/-- The converse finite-stage comparison: if the limit costs at least four, almost all
truncations cost at least one, provided their whole space costs at least two. -/
theorem eventually_one_le_of_four_le {k : ℕ} {X : Event} (h : 4 ≤ limitCost k X)
    (hfloor : ∀ᶠ p in levels.toFilter, 2 ≤ coverCost (stage k p) ⊤) :
    ∀ᶠ p in levels.toFilter, 1 ≤ coverCost (stage k p) X := by
  by_contra hnot
  have hsmall : ∀ᶠ p in levels.toFilter, coverCost (stage k p) X < 1 := by
    exact (Ultrafilter.eventually_not.mpr hnot).mono fun _ hp ↦ lt_of_not_ge hp
  obtain ⟨n, hn⟩ := exists_rank X
  have hlim := limitCost_le_of_bounded_covers ((hfloor.and hsmall).mono fun _ hh ↦
    compress_low_cover hn hh.1 hh.2)
  exact (by norm_num : ¬ (4 : ℝ≥0∞) ≤ 2) (h.trans hlim)

end MathlibExt.MeasureTheory.Talagrand
