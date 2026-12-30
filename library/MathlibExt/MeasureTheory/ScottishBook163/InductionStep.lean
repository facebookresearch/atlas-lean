/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.LayerWindows
public import Mathlib.Data.List.OfFn

/-!
# The downward induction step

Suppose the whole space costs at least `threshold (q + 1)` at `stage (q + 1) p`. A finite
family of new level-`q` marks thin for that stage's cost and a finite family of marks from that
stage cannot together cover the product if their combined weight is less than `threshold q`.

## References

* [M. Talagrand, *Maharam's problem* (§5, proof of Theorem 5.1)][talagrand2006maharam]
-/

@[expose] public section

open Finset TopologicalSpace
open scoped ENNReal NNReal

namespace MathlibExt.MeasureTheory.Talagrand

private theorem filter_window (I : Finset ℕ) (m n : ℕ) :
    I.filter (fun i ↦ m < i ∧ i ≤ n) = I ∩ Ioc m n := by ext; simp

/-- A new family and an old family that together cost less than the current threshold
cannot cover the product, if the old stage obeys the next lower threshold. -/
theorem no_split_cover {η : Type*} [Fintype η] {s q p : ℕ}
    (X : Fin s → Mark Event) (Y : η → Mark Event)
    (hx : ∀ i, X i ∈ thinFamily q (coverCost (stage (q + 1) p)))
    (hy : ∀ j, Y j ∈ stage (q + 1) p)
    (hc : (∑ i, (X i).weight) + (∑ j, (Y j).weight) < threshold q)
    (hfloor : ↑(threshold (q + 1)) ≤ coverCost (stage (q + 1) p) ⊤) :
    ¬ ∀ a : Point, (∃ i, a ∈ (X i).carrier) ∨ ∃ j, a ∈ (Y j).carrier := by
  classical
  intro hcover
  choose r hOld using fun j ↦ exists_oldAt (hy j)
  have hxc : (∑ i, (X i).weight) < 32 := (le_self_add.trans_lt hc).trans_le (threshold_le q)
  have hyt : (∑ j, (Y j).weight) < threshold q := le_add_self.trans_lt hc
  have hyc := hyt.trans_le (threshold_le q)
  obtain ⟨σ, m, n, hend, hord, hprotected, hsmall⟩ := choose_layer_windows X Y r hx hOld hxc hyc
  let U := windowUnion m n
  let H := heavy Y U
  let B (i : Fin s) := H.filter fun j ↦ (Y j).indices.card ≤
    2 ^ (q + 6) * ((Y j).indices ∩ Ioc (m i) (n i)).card
  let w (i : Fin s) : Window := ⟨m i, n i, (↑(X (σ i)).carrier : Set Point) ∪
    ⋃ j ∈ B i, ((Y j).carrier : Set Point)⟩
  have hne (j : η) : (Y j).indices.Nonempty := (hOld j).elim (fun h ↦ h.2.1) (fun h ↦ h.2.2.1)
  have hs := new_card_le X hx hxc.le
  have hhole (i : Fin s) : (w i).hasHole := by
    have ht := (hx (σ i)).2.2.2.2 _ (hend i).1 _ (hend i).2.1 (hend i).2.2
    apply simultaneous_hole (B i) Y (hend i).2.2.le ht
    · intro j hj
      refine ⟨r j, hOld j, ?_⟩
      by_contra! h
      have he := (mem_filter.mp (mem_filter.mp hj).1).2
      change (Y j).indices.card ≤ 2 * ((Y j).indices ∩ U).card at he
      rw [disjoint_iff_inter_eq_empty.mp (hprotected j h)] at he
      exact (hne j).ne_empty (by simpa using he)
    · intro j hj
      rw [filter_window]
      exact (mem_filter.mp hj).2
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ zero_le)) zero_le) hsmall
  have horder : (List.ofFn w).Pairwise (fun a b ↦ a.right ≤ b.left) :=
    List.pairwise_ofFn.mpr (fun i j hij ↦ hord i j hij)
  obtain ⟨f, hp, _, hfix, hsafe⟩ := avoid_windows (List.ofFn w) horder
    ((List.forall_mem_ofFn_iff).mpr hhole)
  have hwmem (i : Fin s) : w i ∈ List.ofFn w := List.mem_ofFn.mpr ⟨i, rfl⟩
  have hsave (a : Point) (i : Fin s) : f a ∉ (w i).forbidden :=
    hsafe _ (hwmem i) a (f a) (fun _ _ ↦ rfl)
  have hfixed (a : Point) (b : ℕ) (hb : b ∉ U) : f a b = a b := by
    apply hfix
    intro win hwin
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hwin
    have hout : b ∉ Ioc (m i) (n i) := fun h ↦ hb (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)
    change b ≤ m i ∨ n i < b
    simp only [mem_Ioc] at hout
    omega
  let light := univ \ H
  let a' (j : η) := pull f hp.continuous (Y j).carrier
  have htop : (⊤ : Event) ≤ light.sup a' := by
    intro a _
    rcases hcover (f a) with ⟨i, hi⟩ | ⟨j, hj⟩
    · obtain ⟨i, rfl⟩ := σ.surjective i
      exact (hsave a i (Or.inl hi)).elim
    · by_cases hH : j ∈ H
      · obtain ⟨i, hi⟩ := exists_heavy_row (fun i ↦ Ioc (m i) (n i)) _ (hne j) hs
          ((mem_filter.mp hH).2)
        exact (hsave a i (Or.inr (Set.mem_iUnion₂.mpr ⟨j, mem_filter.mpr ⟨hH, hi⟩, hj⟩))).elim
      · exact (le_sup (f := a') (mem_sdiff.mpr ⟨mem_univ _, hH⟩)) (show a ∈ a' j from hj)
  let c := (4 : ℝ≥0) ^ exponent q
  have hcpos : 0 < c := NNReal.rpow_pos (by norm_num : (0 : ℝ≥0) < 4)
  have hprice (j : η) (hj : j ∈ light) :
      coverCost (stage (q + 1) p) (a' j) ≤ ↑((Y j).weight * c) := by
    have hnot : ¬ (Y j).indices.card ≤ 2 * ((Y j).indices ∩ U).card := fun h ↦
      (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hdiff := card_sdiff_add_card_inter (Y j).indices U
    exact (hOld j).cost_pull_le w hs ((single_le_sum (fun _ _ ↦ zero_le) (mem_univ j)).trans_lt hyc)
      hp hfixed (hprotected j) (by change _ ≤ 2 * ((Y j).indices \ U).card; omega)
  have hle := hfloor.trans ((coverCost_mono _ htop).trans
    ((cost_finset_sup _ light a').trans (sum_le_sum hprice)))
  have hle' : threshold (q + 1) ≤ (∑ j ∈ light, (Y j).weight) * c := by
    rw [sum_mul]
    exact_mod_cast hle
  have hlight : (∑ j ∈ light, (Y j).weight) < threshold q :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ zero_le)).trans_lt hyt
  exact ((mul_lt_mul_of_pos_right hlight hcpos).trans_le (threshold_step q)).not_ge hle'

end MathlibExt.MeasureTheory.Talagrand
