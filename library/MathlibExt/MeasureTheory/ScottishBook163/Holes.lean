/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.OldMarks

/-!
# Avoiding the expensive intersections in one window

Let `m ≤ n` and suppose `X` is thin at `(m,n)` for the cost at stage `(q + 1,p)`. Consider a
finite family of old marks classified at levels at least `q`. If each has at least a fraction
`1 / 2 ^ (q + 6)` of its indices in `(m,n]` and their total weight is less than `1 / 2`, every
rank-`m` atom contains a rank-`n` atom disjoint from both `X` and all those carriers.

## References

* [M. Talagrand, *Maharam's problem* (§5, Lemma 5.3 and Corollary 5.4)][talagrand2006maharam]
-/

@[expose] public section

open Finset TopologicalSpace
open scoped NNReal ENNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- Finite joins cost at most the sum of the individual cover prices. -/
theorem cost_finset_sup {ι B : Type*} [SemilatticeSup B] [OrderBot B] (C : Set (Mark B))
    (S : Finset ι) (a : ι → B) : coverCost C (S.sup a) ≤ ∑ i ∈ S, coverCost C (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sup_insert, sum_insert hi]
    exact (coverCost_sup_le _ _ _).trans (add_le_add le_rfl ih)

/-- Sufficiently cheap old marks can be excluded without losing the hole for a new mark. -/
theorem simultaneous_hole {η : Type*} (H : Finset η) (Y : η → Mark Event)
    {q p m n : ℕ} (hmn : m ≤ n) {X : Event} (hX : ThinAt (coverCost (stage (q + 1) p)) m n X)
    (hr : ∀ j ∈ H, ∃ r, OldAt q p r (Y j) ∧ q ≤ r)
    (hfrac : ∀ j ∈ H, (Y j).indices.card ≤ 2 ^ (q + 6) *
      ((Y j).indices.filter (fun i ↦ m < i ∧ i ≤ n)).card)
    (hsmall : 2 * ∑ j ∈ H, (Y j).weight < 1) :
    (Window.mk m n ((X : Set Point) ∪ ⋃ j ∈ H, ((Y j).carrier : Set Point))).hasHole := by
  classical
  intro u
  obtain ⟨D, hd, ha, hdis, hmass⟩ := hX u
  choose r hOld hqr using fun i : H ↦ hr _ i.property
  choose g hg hcov hRank hWeight using fun i : H ↦
    (hOld i).project (hqr i) m n u (hfrac i i.property)
  let G := univ.sup (fun i : H ↦ (g i).carrier)
  have hG : AtRank n G := by
    intro a b hag
    change a ∈ (↑G : Set Point) ↔ b ∈ (↑G : Set Point)
    simp only [G, Clopens.coe_finset_sup, Set.mem_iUnion, mem_univ, exists_prop, true_and]
    exact exists_congr fun i ↦ hRank i a b hag
  have hgcost : coverCost (stage (q + 1) p) G < 1 := calc
    _ ≤ ∑ j : H, coverCost _ (g j).carrier := cost_finset_sup _ _ _
    _ ≤ ∑ j : H, ↑(2 * (Y j).weight : ℝ≥0) := sum_le_sum fun j _ ↦
      (coverCost_le_weight (hg j)).trans (ENNReal.coe_le_coe.mpr (hWeight j))
    _ = ↑(2 * ∑ j ∈ H, (Y j).weight : ℝ≥0) := by
      exact_mod_cast (show (∑ j : H, 2 * (Y j).weight) = 2 * ∑ j ∈ H, (Y j).weight by
        rw [← mul_sum, sum_coe_sort (f := fun j ↦ (Y j).weight)])
    _ < _ := by exact_mod_cast hsmall
  have hmiss : ¬ pinPreimage m u D ≤ G := fun h ↦ hgcost.not_ge (hmass.trans (coverCost_mono _ h))
  obtain ⟨v, hv, hvG⟩ := Set.not_subset_iff_exists_mem_notMem.mp hmiss
  let z := pin m u v
  have hz : z ∈ D := hv
  refine ⟨z, ha z hz, fun a hag ↦ ?_⟩
  change ¬ (_ ∨ _)
  apply not_or.mpr
  refine ⟨Set.disjoint_left.mp (Clopens.coe_disjoint.mpr hdis) ((hd a z hag).mpr hz), ?_⟩
  intro hat
  obtain ⟨j, hj, haj⟩ := Set.mem_iUnion₂.mp hat
  let v' := pin m v a
  have hv' : Agree n v' v := by
    intro i hi
    by_cases him : i ≤ m
    · simp [v', pin, him]
    · simpa [v', z, pin, him] using hag i hi
  have hpin : pin m u v' = a := by
    rw [show pin m u v' = pin m u a from pin_pin m u v a]
    funext i
    by_cases hi : i ≤ m
    · simpa [pin, hi] using ((hag i (hi.trans hmn)).trans (ha z hz i hi)).symm
    · simp [pin, hi]
  have hmem : v' ∈ pinPreimage m u (Y j).carrier := by
    change pin m u v' ∈ (Y j).carrier
    rw [hpin]; exact haj
  have hvg : v' ∈ G :=
    (le_sup (f := fun i : H ↦ (g i).carrier) (mem_univ ⟨j, hj⟩)) (hcov ⟨j,hj⟩ hmem)
  exact hvG ((hG v' v hv').mp hvg)

end MathlibExt.MeasureTheory.Talagrand
