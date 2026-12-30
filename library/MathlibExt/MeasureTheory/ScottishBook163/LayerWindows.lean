/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Holes
public import MathlibExt.MeasureTheory.ScottishBook163.WindowBounds

/-!
# Ordered windows for one downward induction step

At truncation `p`, suppose the new level-`q` thin marks have total weight less than `32`, and
the old marks, each classified by `OldAt`, also have total weight less than `32`. There are
ordered windows, one with marked endpoints per new mark, avoiding every index of every old
mark classified below `q`. The old marks with at least half their indices in the union of the
windows have total weight less than `1 / 2`.

## References

* [M. Talagrand, *Maharam's problem* (§5, (5.4)–(5.9))][talagrand2006maharam]
-/

@[expose] public section

open Finset
open scoped NNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- Coordinate union of the selected windows. -/
def windowUnion {s : ℕ} (m n : Fin s → ℕ) : Finset ℕ := univ.biUnion fun i ↦ Ioc (m i) (n i)

/-- The heavily intersected old marks. -/
noncomputable def heavy {η : Type*} [Fintype η] (Y : η → Mark Event) (U : Finset ℕ) : Finset η :=
  univ.filter fun j ↦ (Y j).indices.card ≤ 2 * ((Y j).indices ∩ U).card

/-- Cardinality bound on the set of new marks in a cheap family. -/
theorem new_card_le {s q : ℕ} {ν : Event → ENNReal} (X : Fin s → Mark Event)
    (hx : ∀ i, X i ∈ thinFamily q ν) (hw : (∑ i, (X i).weight) ≤ 32) : s ≤ 2 ^ (q + 5) := by
  have low (i : Fin s) : (1 / 2 : ℝ≥0) ^ q ≤ (X i).weight := by
    obtain ⟨hne, _, hc, he, _⟩ := hx i
    rw [he]; exact dyadic_le_price (card_pos.mpr hne) hc
  simpa using card_le_cap univ (fun i ↦ (X i).weight) q hw (fun i _ ↦ low i)

/-- Ordered, protected windows with a uniformly cheap heavy part. -/
theorem choose_layer_windows {η : Type*} [Fintype η] {s q p : ℕ}
    (X : Fin s → Mark Event) (Y : η → Mark Event) (r : η → ℕ)
    (hx : ∀ i, X i ∈ thinFamily q (coverCost (stage (q + 1) p)))
    (hy : ∀ j, OldAt q p (r j) (Y j)) (hxc : (∑ i, (X i).weight) < 32)
    (hyc : (∑ j, (Y j).weight) < 32) :
    ∃ (σ : Equiv.Perm (Fin s)) (m n : Fin s → ℕ),
      (∀ i, m i ∈ (X (σ i)).indices ∧ n i ∈ (X (σ i)).indices ∧ m i < n i) ∧
      (∀ i j, i < j → n i ≤ m j) ∧
      (∀ j, r j < q → Disjoint (Y j).indices (windowUnion m n)) ∧
      2 * ∑ j ∈ heavy Y (windowUnion m n), (Y j).weight < 1 := by
  classical
  let T := univ.filter fun j ↦ r j < q
  let K := T.biUnion fun j ↦ (Y j).indices
  have hsc := new_card_le X hx hxc.le
  have htc : T.card ≤ 2 ^ (q + 5) := by
    apply card_le_cap T (fun j ↦ (Y j).weight)
    · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ zero_le)).trans hyc.le
    · intro j hj
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hj).2.le).trans
        (hy j).dyadic_le
  have hK : K.card ≤ 2 ^ (q + 5) * baseBudget (q - 1) := calc
    _ ≤ ∑ j ∈ T, (Y j).indices.card := card_biUnion_le
    _ ≤ ∑ _j ∈ T, baseBudget (q - 1) := by
      apply sum_le_sum
      intro j hj
      have hlt : r j < q := (mem_filter.mp hj).2
      obtain hb | ⟨hqr, _⟩ := hy j
      · exact hb.2.2.2.1.trans (baseBudget_mono (by omega))
      · omega
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (baseBudget (q - 1)) htc
  let L := 2 ^ (q + 7)
  have hsize (i : Fin s) : s * (L + K.card + 1) ≤ (X i).indices.card :=
    (enough_endpoints hsc hK).trans (cheap_thin_card (hx i)
      ((single_le_sum (fun _ _ ↦ zero_le) (mem_univ i)).trans_lt hxc)).le
  obtain ⟨σ, lo, hi, hmem, hord, hd, hpr⟩ := candidate_windows K _ hsize
  let W (b : Fin s × Fin L) := Ioc (lo b) (hi b)
  have hne (j : η) : (Y j).indices.Nonempty := (hy j).elim (fun h ↦ h.2.1) (fun h ↦ h.2.2.1)
  obtain ⟨f, hf⟩ := choose_sparse_windows (show 0 < L by dsimp [L]; positivity) W hd
    (fun j ↦ (Y j).indices) hne (fun j ↦ (Y j).weight)
  let m i := lo (i, f i)
  let n i := hi (i, f i)
  refine ⟨σ, m, n, fun i ↦ hmem (i, f i), fun i j h ↦ hord (i,f i) (j,f j) h, ?_, ?_⟩
  · intro j hj
    refine disjoint_left.mpr fun a ha hau ↦ ?_
    obtain ⟨i, _, hai⟩ := mem_biUnion.mp hau
    exact disjoint_left.mp (hpr (i, f i)) hai
      (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, ha⟩)
  · let w := ∑ j ∈ heavy Y (windowUnion m n), (Y j).weight
    change (L : ℝ≥0) * w ≤ 2 * ∑ j, (Y j).weight at hf
    have hL : (128 : ℝ≥0) ≤ L := by
      exact_mod_cast (show 2 ^ 7 ≤ L from Nat.pow_le_pow_right (by decide) (by omega))
    have hlt : 128 * w < 64 := calc
      _ ≤ L * w := by gcongr
      _ ≤ _ := hf
      _ < 2 * 32 := mul_lt_mul_of_pos_left hyc (by norm_num)
      _ = 64 := by norm_num
    change 2 * w < 1
    apply NNReal.coe_lt_coe.mp
    have h' := NNReal.coe_lt_coe.mpr hlt
    push_cast at h' ⊢
    linarith

end MathlibExt.MeasureTheory.Talagrand
