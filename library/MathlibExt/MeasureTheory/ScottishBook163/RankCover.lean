/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.MedianRank

/-!
# A rank-resolved cover of a cheap finite union

A finite family of layer-`k` marks of total weight less than `4` admits clopen blocks independent
of the prefix through `m`. Block `r` has rank at most `r`, and every finite sum of block costs is
at most `8`. For `j ≥ m`, the blocks through `j` cover every prefix-independent event of rank at
most `j` covered by the original family.

## References

* [M. Talagrand, *Maharam's problem* (§6, proof of Lemma 6.5, (6.2))][talagrand2006maharam]
-/

@[expose] public section

open Finset TopologicalSpace
open scoped NNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- An event determined by a prefix is also determined by every longer prefix. -/
theorem AtRank.mono {X : Event} {a b : ℕ} (h : AtRank a X) (hab : a ≤ b) : AtRank b X :=
  fun x y hxy ↦ h x y (fun i hi ↦ hxy i (hi.trans hab))

private theorem small_sum {ι : Type*} {F : Finset ι} {w : ι → ℝ≥0}
    (hw : ∑ i ∈ F, w i < 4) {S : Finset ι} (hS : S ⊆ F) : 2 * ∑ i ∈ S, w i < 8 := calc
  _ < 2 * 4 := mul_lt_mul_of_pos_left
    ((sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ ↦ zero_le)).trans_lt hw) (by norm_num)
  _ = _ := by norm_num

/-- Finite-cover decomposition at the limiting layer, with a bound on every finite sum of
projection costs. The original cover can be used simultaneously by all the covered events. -/
theorem blocks_of_cover {k : ℕ} (m : ℕ) (F : Finset (Mark Event)) (hF : ↑F ⊆ limitFamily k)
    (hw : ∑ x ∈ F, x.weight < 4) : ∃ blocks : ℕ → Event,
    (∀ r, Free m (blocks r) ∧ AtRank r (blocks r)) ∧
    (∀ S : Finset ℕ, ∑ r ∈ S, cost k (blocks r) ≤ 8) ∧
    ∀ (X : Event) (j : ℕ), m ≤ j → Free m X → AtRank j X → X ≤ F.sup Mark.carrier →
      X ≤ (range (j + 1)).sup blocks := by
  classical
  let E := F.filter fun x ↦ x.indices.card ≤ 4 * earlyCount x.indices m
  let D := F \ E
  have hEF : E ⊆ F := filter_subset _ _
  have hDF : D ⊆ F := sdiff_subset
  have hwt (x : Mark Event) (hx : x ∈ F) : x.weight < 16 :=
    ((single_le_sum (fun _ _ ↦ zero_le) hx).trans_lt hw).trans (by norm_num)
  let z₀ : Point := fun _ ↦ ⟨0, by positivity⟩
  have hearly (x : E) : x.val.indices.card ≤ 4 * middleCount x.val.indices 0 m := by
    have he : x.val.indices.filter (fun i ↦ 0 < i ∧ i ≤ m) = x.val.indices.filter (· ≤ m) := by
      apply filter_congr
      intro i hi
      have hz := (indices_valid (hF (hEF x.property))).2
      have hn : i ≠ 0 := fun h ↦ hz (h ▸ hi)
      simp [Nat.pos_of_ne_zero hn]
    simpa only [middleCount, earlyCount, he] using (mem_filter.mp x.property).2
  choose C hC _ hcov hCost using fun x : E ↦ project_limit (hF (hEF x.property))
    (hwt _ (hEF x.property)) 0 m z₀ (hearly x)
  let C₀ := univ.sup C
  have hR : AtRank m C₀ := AtRank.finset_sup _ _ (fun i _ ↦ hC i)
  have hec : cost k C₀ < 8 := calc
    _ ≤ _ := cost_sup_finset _ _ _
    _ ≤ ∑ i : E, 2 * i.val.weight := sum_le_sum (fun i _ ↦ hCost i)
    _ = 2 * ∑ x ∈ E, x.weight := by rw [← mul_sum, sum_coe_sort]
    _ < _ := small_sum hw hEF
  have hnot : ¬ (⊤ : Event) ≤ C₀ := fun h ↦ (by norm_num : ¬ (16 : ℝ≥0) < 8)
    ((sixteen_le_cost k).trans_lt ((cost_mono _ h).trans_lt hec))
  obtain ⟨z, _, hz⟩ := Set.not_subset_iff_exists_mem_notMem.mp hnot
  have hlate (x : D) : 4 * earlyCount x.val.indices m < x.val.indices.card := by
    obtain ⟨hx, he⟩ := mem_sdiff.mp x.property
    exact lt_of_not_ge (fun h ↦ he (mem_filter.mpr ⟨hx, h⟩))
  choose r half tail using fun x : D ↦ exists_middle_rank _ m (hlate x)
  choose P hPr hPf hPc hPw using fun x : D ↦ project_limit (hF (hDF x.property))
    (hwt _ (hDF x.property)) m (r x) z (half x)
  let fiber (b : ℕ) := univ.filter fun x : D ↦ r x = b
  let B (b : ℕ) := (fiber b).sup P
  have free (b : ℕ) : Free m (B b) := Free.finset_sup _ _ (fun i _ ↦ hPf i)
  have rank (b : ℕ) : AtRank b (B b) :=
    AtRank.finset_sup _ _ fun i hi ↦ (mem_filter.mp hi).2 ▸ hPr i
  refine ⟨B, fun b ↦ ⟨free b, rank b⟩, ?_, ?_⟩
  · intro S
    calc ∑ b ∈ S, cost k (B b) ≤ ∑ b ∈ S, ∑ i ∈ fiber b, cost k (P i) :=
           sum_le_sum (fun _ _ ↦ cost_sup_finset _ _ _)
         _ = ∑ i ∈ univ.filter (fun i ↦ r i ∈ S), cost k (P i) :=
             sum_fiberwise_eq_sum_filter _ _ _ _
         _ ≤ ∑ i : D, cost k (P i) :=
             sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ zero_le)
         _ ≤ ∑ i : D, 2 * i.val.weight := sum_le_sum (fun i _ ↦ hPw i)
         _ = 2 * ∑ x ∈ D, x.weight := by rw [← mul_sum, sum_coe_sort]
         _ ≤ 8 := (small_sum hw hDF).le
  · intro X j hmj hfree hrank hcovered
    by_contra hsub
    obtain ⟨a, ha, hn⟩ := Set.not_subset_iff_exists_mem_notMem.mp hsub
    let b := pin m z a
    let V := (range (j + 1)).sup B
    have hVf : Free m V := Free.finset_sup _ _ (fun i _ ↦ free i)
    have hVr : AtRank j V := AtRank.finset_sup _ _ fun i hi ↦
      (rank i).mono (Nat.lt_succ_iff.mp (mem_range.mp hi))
    have hbX : b ∈ X := (hfree.mem_pin z (y := a)).mpr ha
    have hbV : b ∉ V := fun h ↦ hn ((hVf.mem_pin z (y := a)).mp h)
    let L := univ.filter fun i : D ↦ j < r i
    let A (i : D) := pinPreimage j b i.val.carrier
    have htop : (⊤ : Event) ≤ L.sup A := by
      intro y _
      let b' := pin j b y
      have hag : Agree j b' b := fun i hi ↦ by simp [b', pin, hi]
      have hzm : Agree m b' z := fun i hi ↦ (hag i (hi.trans hmj)).trans (by simp [b, pin, hi])
      have hb' : b' ∈ (↑(F.sup Mark.carrier) : Set Point) := hcovered ((hrank _ _ hag).mpr hbX)
      simp only [Clopens.coe_finset_sup, Set.mem_iUnion] at hb'
      obtain ⟨x, hx, hb'x⟩ := hb'
      by_cases hxE : x ∈ E
      · have he' : b' ∈ pinPreimage 0 z₀ x.carrier := by
          change pin 0 z₀ b' ∈ x.carrier
          rw [pin_zero_eq]
          exact hb'x
        have hh : b' ∈ C₀ := (le_sup (f := C) (mem_univ ⟨x,hxE⟩)) (hcov ⟨x,hxE⟩ he')
        exact (hz ((hR _ _ hzm).mp hh)).elim
      · let i : D := ⟨x, mem_sdiff.mpr ⟨hx, hxE⟩⟩
        by_cases hj : r i ≤ j
        · have heq : pin m z b' = b' := by
            funext l; by_cases hl : l ≤ m
            · simpa [pin, hl] using (hzm l hl).symm
            · simp [pin, hl]
          have hpin : b' ∈ pinPreimage m z i.val.carrier := by
            change pin m z b' ∈ i.val.carrier; rw [heq]; exact hb'x
          have hip : b' ∈ P i := hPc i hpin
          have hfi : i ∈ fiber (r i) := mem_filter.mpr ⟨mem_univ _, rfl⟩
          have hir : b' ∈ B (r i) := (le_sup (f := P) hfi) hip
          have hib : b' ∈ V := (le_sup (f := B) (mem_range.mpr (Nat.lt_succ_of_le hj))) hir
          exact (hbV ((hVr _ _ hag).mp hib)).elim
        · exact (le_sup (f := A) (mem_filter.mpr ⟨mem_univ i, Nat.lt_of_not_ge hj⟩))
            (show y ∈ A i from hb'x)
    have hlt : cost k ⊤ < 8 := calc
      _ ≤ _ := cost_mono _ htop
      _ ≤ _ := cost_sup_finset _ _ _
      _ ≤ ∑ i ∈ L, 2 * i.val.weight := sum_le_sum fun i hi ↦ cost_pin_le (hF (hDF i.property))
        (hwt _ (hDF i.property)) j b (tail i j hmj (mem_filter.mp hi).2)
      _ ≤ ∑ i : D, 2 * i.val.weight :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ zero_le)
      _ = 2 * ∑ x ∈ D, x.weight := by rw [← mul_sum, sum_coe_sort]
      _ < _ := small_sum hw hDF
    exact (by norm_num : ¬ (16 : ℝ≥0) < 8) ((sixteen_le_cost k).trans_lt hlt)

end MathlibExt.MeasureTheory.Talagrand
