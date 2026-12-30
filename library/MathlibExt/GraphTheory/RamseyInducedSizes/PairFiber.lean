/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.PairCube
public import Mathlib.Data.Finset.Powerset

/-!
# Partitioning fixed-size samples by their split pairs

A cell records the pairs split by a sample and the selected vertices outside these pairs. The
only free choices in a cell are which endpoints to take in the split pairs.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- The pairs meeting `x` once, together with the selected elements outside their union. -/
@[expose] public def pairCell {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (x : Finset V) :
    Finset (Finset V) × Finset V :=
  let J := F.filter fun D => (x ∩ D).card = 1
  (J, x \ J.biUnion id)

private theorem split_iff {V : Type*} [DecidableEq V] {x : Finset V} {a b : V} (hab : a ≠ b) :
    (x ∩ {a, b}).card = 1 ↔ (a ∈ x ↔ b ∉ x) := by
  rw [inter_comm]
  by_cases ha : a ∈ x <;> by_cases hb : b ∈ x <;>
    simp [ha, hb, hab, insert_inter_of_mem, insert_inter_of_notMem, singleton_inter_of_notMem]

private theorem mem_blocks {V : Type*} [DecidableEq V] {J : Finset (Finset V)}
    (e : (↥J × Bool) ↪ V) (he : ∀ i : J, i.val = {e (i, false), e (i, true)}) {v : V} :
    v ∈ J.biUnion id ↔ ∃ i : J, ∃ b, e (i, b) = v := by
  constructor
  · intro h
    obtain ⟨D, hD, hv⟩ := mem_biUnion.mp h
    let i : J := ⟨D, hD⟩
    change v ∈ i.val at hv
    rw [he, mem_insert, mem_singleton] at hv
    exact hv.elim (fun hp => ⟨i, false, hp.symm⟩) (fun hp => ⟨i, true, hp.symm⟩)
  · rintro ⟨i, b, rfl⟩
    refine mem_biUnion.mpr ⟨i.val, i.property, ?_⟩
    change e (i, b) ∈ i.val
    rw [he]
    cases b <;> simp

private theorem sep {ι V : Type*} (e : (ι × Bool) ↪ V) (i : ι) : e (i, false) ≠ e (i, true) :=
  fun h => Bool.false_ne_true (congrArg Prod.snd (e.injective h))

private theorem decode {V : Type*} [DecidableEq V] (J : Finset (Finset V)) (x : Finset V)
    (e : (↥J × Bool) ↪ V) (he : ∀ i : J, i.val = {e (i, false), e (i, true)})
    (hs : ∀ D ∈ J, (x ∩ D).card = 1) :
    pairChoice e (x \ J.biUnion id) (univ.filter (fun i : J => e (i, true) ∈ x)) = x := by
  have hR (i : J) (b : Bool) : e (i, b) ∉ x \ J.biUnion id := fun h =>
    (mem_sdiff.mp h).2 ((mem_blocks e he).mpr ⟨i, b, rfl⟩)
  ext v
  by_cases h : v ∈ J.biUnion id
  · obtain ⟨i, b, rfl⟩ := (mem_blocks e he).mp h
    have hi := hs i.val i.property
    rw [he, split_iff (sep e i)] at hi
    rw [endpoint_mem_pairChoice e _ hR]
    cases b <;> simp [hi]
  · have hnot (i : J) (b : Bool) : e (i, b) ≠ v := fun heq => h ((mem_blocks e he).mpr ⟨i,b,heq⟩)
    simp [pairChoice, h, hnot]

private theorem choice_cell {V : Type*} [DecidableEq V] (F J : Finset (Finset V)) (x : Finset V)
    (hd : (F : Set (Finset V)).Pairwise Disjoint)
    (hj : (F.filter fun D => (x ∩ D).card = 1) = J)
    (e : (↥J × Bool) ↪ V) (he : ∀ i : J, i.val = {e (i, false), e (i, true)}) (A : Finset J) :
    pairCell F (pairChoice e (x \ J.biUnion id) A) = (J, x \ J.biUnion id) := by
  let W := J.biUnion id
  let R := x \ W
  let y := pairChoice e R A
  have hR (i : J) (b : Bool) : e (i, b) ∉ R := fun h =>
    (mem_sdiff.mp h).2 ((mem_blocks e he).mpr ⟨i, b, rfl⟩)
  have hjF : J ⊆ F := hj ▸ filter_subset _ _
  have hsame {v : V} (hv : v ∉ W) : v ∈ y ↔ v ∈ x := by
    have hnot (i : J) (b : Bool) : e (i, b) ≠ v :=
      fun h => hv ((mem_blocks e he).mpr ⟨i, b, h⟩)
    simp [y, R, pairChoice, hv, hnot]
  have hJ' : (F.filter fun D => (y ∩ D).card = 1) = J := by
    ext D
    by_cases hD : D ∈ J
    · let i : J := ⟨D, hD⟩
      have ht : (y ∩ i.val).card = 1 := by
        rw [he, split_iff (sep e i)]
        simp only [y, endpoint_mem_pairChoice e R hR]
        cases decide (i ∈ A) <;> decide
      exact ⟨fun _ => hD, fun _ => mem_filter.mpr ⟨hjF hD, ht⟩⟩
    · apply iff_of_false _ hD
      intro h
      obtain ⟨hDF, hs⟩ := mem_filter.mp h
      have heq : y ∩ D = x ∩ D := by
        ext v
        by_cases hv : v ∈ D
        · have hout : v ∉ W := by
            intro hw
            obtain ⟨E, hE, hvE⟩ := mem_biUnion.mp hw
            have hne : D ≠ E := fun heq => hD (heq ▸ hE)
            exact disjoint_left.mp (hd hDF (hjF hE) hne) hv hvE
          simp only [mem_inter, hv, and_true, hsame hout]
        · simp [hv]
      rw [heq] at hs
      exact hD (hj ▸ mem_filter.mpr ⟨hDF, hs⟩)
  refine Prod.ext hJ' ?_
  change y \ (F.filter fun D => (y ∩ D).card = 1).biUnion id = x \ W
  rw [hJ']
  change y \ W = x \ W
  ext v
  by_cases hw : v ∈ W
  · simp [hw]
  · simp [hw, hsame hw]

private theorem cell_parts {V : Type*} [DecidableEq V] {F J : Finset (Finset V)}
    {x R : Finset V} (hk : pairCell F x = (J, R)) :
    (F.filter fun D => (x ∩ D).card = 1) = J ∧ x \ J.biUnion id = R := by
  have hj : (F.filter fun D => (x ∩ D).card = 1) = J := congrArg Prod.fst hk
  exact ⟨hj, by simpa only [pairCell, hj] using congrArg Prod.snd hk⟩

/-- Let `F` be disjoint blocks contained in `U`, and suppose the cell `(J, R)` is realized by an
`m`-subset. If `e` lists the two different endpoints of each block of `J` without repetitions,
then every member of this cell is obtained by independently choosing one endpoint per block of
`J`, and all such choices are members of the cell. -/
public theorem pairCell_fiber {V : Type*} [DecidableEq V] (U : Finset V) (F J : Finset (Finset V))
    (x R : Finset V) {m : ℕ} (hx : x ∈ U.powersetCard m)
    (hU : ∀ D ∈ F, D ⊆ U) (hd : (F : Set (Finset V)).Pairwise Disjoint)
    (hk : pairCell F x = (J, R)) (e : (↥J × Bool) ↪ V)
    (he : ∀ i : J, i.val = {e (i, false), e (i, true)}) :
    ((U.powersetCard m).filter fun y => pairCell F y = (J, R)) = univ.image (pairChoice e R) := by
  obtain ⟨hj, hr⟩ := cell_parts hk
  have hR (i : J) (b : Bool) : e (i, b) ∉ R := by
    rw [← hr]
    exact fun h => (mem_sdiff.mp h).2 ((mem_blocks e he).mpr ⟨i, b, rfl⟩)
  have hdecode (z : Finset V) (hz : pairCell F z = (J, R)) :
      pairChoice e R (univ.filter fun i : J => e (i, true) ∈ z) = z := by
    obtain ⟨hj', hr'⟩ := cell_parts hz
    rw [← hr']
    apply decode J z e he
    intro D hD
    exact (mem_filter.mp (hj' ▸ hD : D ∈ F.filter fun E => (z ∩ E).card = 1)).2
  have hsize : R.card + Fintype.card ↥J = m := by
    rw [← card_pairChoice e R hR (univ.filter fun i : J => e (i, true) ∈ x), hdecode x hk]
    exact (mem_powersetCard.mp hx).2
  ext y
  constructor
  · intro hy
    exact mem_image.mpr ⟨_, mem_univ _, hdecode y (mem_filter.mp hy).2⟩
  · intro hy
    obtain ⟨A, _, rfl⟩ := mem_image.mp hy
    apply mem_filter.mpr
    constructor
    · apply mem_powersetCard.mpr
      refine ⟨union_subset ?_ ?_, (card_pairChoice e R hR A).trans hsize⟩
      · exact hr ▸ sdiff_subset.trans (mem_powersetCard.mp hx).1
      · intro v hv
        obtain ⟨i, _, rfl⟩ := mem_image.mp hv
        have hjF : J ⊆ F := hj ▸ filter_subset _ _
        have hiF : i.val ∈ F := hjF i.property
        apply hU i.val hiF
        rw [he]
        cases decide (i ∈ A) <;> simp
    · simpa only [hr] using choice_cell F J x hd hj e he A

end MathlibExt.GraphTheory.RamseyInducedSizes
