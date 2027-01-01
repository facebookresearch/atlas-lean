/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.WordCylinders

/-! # Clopen partitions by centered cylinders

A compact clopen subset of the Thue–Morse space is a finite disjoint union of cylinders
of one centered shape. Its radius may be chosen at least four.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set

private abbrev X := thueMorseSubshift.carrier

private theorem in_open (U : Set X) (ho : IsOpen U) (y : X) (hy : y ∈ U) :
    ∃ r : ℕ, wordCylinder y (-(r : ℤ)) r ⊆ U := by
  obtain ⟨A, hA, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨I, v, hv, hsub⟩ := isOpen_pi_iff.mp hA y.val hy
  refine ⟨I.sup Int.natAbs, fun x hx => hsub ?_⟩
  intro i hi
  have hb : i.natAbs ≤ I.sup Int.natAbs := Finset.le_sup hi
  change x.val i ∈ v i
  rw [hx i (by omega) (by omega)]
  exact (hv i hi).2

/-- A clopen set in the Thue–Morse space has a finite disjoint cover by centered
cylinders of a common radius `k + 4`. -/
theorem exists_centered_partition (U : Set thueMorseSubshift.carrier) (hu : IsClopen U) :
    ∃ (k : ℕ) (F : Finset (Set thueMorseSubshift.carrier)), (⋃ V ∈ F, V) = U ∧
      (∀ V ∈ F, ∃ y, V = wordCylinder y (-(k + 4 : ℤ)) (k + 4)) ∧
      ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B := by
  classical
  choose r hr using fun y : U => in_open U hu.isOpen y.val y.property
  let Q (i : U) := wordCylinder i.val (-(r i : ℤ)) (r i)
  obtain ⟨S, hS⟩ := hu.isClosed.isCompact.elim_finite_subcover Q
    (fun i => (wordCylinder_clopen ..).isOpen) (fun x h =>
      mem_iUnion.mpr ⟨⟨x,h⟩, fun _ _ _ => rfl⟩)
  let k := S.sup r
  let R := (k : ℤ) + 4
  let C (y : X) := wordCylinder y (-R) R
  have contained (x : X) (hx : x ∈ U) : C x ⊆ U := by
    obtain ⟨i, hi, hxQ⟩ := mem_iUnion₂.mp (hS hx)
    have hle : r i ≤ k := Finset.le_sup hi
    intro y hy
    apply hr i
    intro j hl hu'
    exact (hy j (by dsimp [R]; omega) (by dsimp [R]; omega)).trans (hxQ j hl hu')
  have fin : (C '' U).Finite := (finite_wordCylinders (-R) R).subset (image_subset_range ..)
  refine ⟨k, fin.toFinset, Subset.antisymm ?_ ?_, ?_, ?_⟩
  · rintro x hx
    obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.mp hx
    obtain ⟨y, hy, rfl⟩ := fin.mem_toFinset.mp hA
    exact contained y hy hxA
  · intro x hx
    exact mem_iUnion₂.mpr ⟨C x, fin.mem_toFinset.mpr ⟨x, hx, rfl⟩, fun _ _ _ => rfl⟩
  · intro V hV
    obtain ⟨y, _, rfl⟩ := fin.mem_toFinset.mp hV
    exact ⟨y, rfl⟩
  · intro A hA B hB hab
    obtain ⟨a, _, rfl⟩ := fin.mem_toFinset.mp hA
    obtain ⟨b, _, rfl⟩ := fin.mem_toFinset.mp hB
    apply disjoint_left.mpr
    intro x hxa hxb
    apply hab
    ext z
    constructor
    · exact fun h j hl hr => (h j hl hr).trans ((hxa j hl hr).symm.trans (hxb j hl hr))
    · exact fun h j hl hr => (h j hl hr).trans ((hxb j hl hr).symm.trans (hxa j hl hr))

end MathlibExt.GroupTheory.JuschenkoMonod
