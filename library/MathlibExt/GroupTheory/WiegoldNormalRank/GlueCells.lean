/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Gluing actions on disjoint convex subsets

The global action uses the prescribed action inside each cell and fixes the complement of their
union, including shared boundary points of adjacent open intervals.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Set

variable {ι X S : Type*} [LinearOrder X] [Monoid S] {cells : ι → Set X}

private noncomputable def cellMap (e : ∀ i, cells i ≃o cells i) (x : X) : X := by
  classical
  exact if h : ∃ i, x ∈ cells i then (e h.choose ⟨x, h.choose_spec⟩ : X) else x

private theorem cellMap_inside (hd : Pairwise fun i j ↦ Disjoint (cells i) (cells j))
    (e : ∀ i, cells i ≃o cells i) {i : ι} {x : X} (h : x ∈ cells i) :
    cellMap e x = (e i ⟨x, h⟩ : X) := by
  have hex : ∃ j, x ∈ cells j := ⟨i, h⟩
  have eq : hex.choose = i := by
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) hex.choose_spec h
  rw [cellMap, dite_eq_left hex]
  cases eq
  rfl

private theorem cellMap_outside (e : ∀ i, cells i ≃o cells i) {x : X} (h : ¬∃ i, x ∈ cells i) :
    cellMap e x = x := by simp [cellMap, h]

private theorem before_image (hd : Pairwise fun i j ↦ Disjoint (cells i) (cells j))
    (hc : ∀ i, (cells i).OrdConnected) (e : ∀ i, cells i ≃o cells i) {x y : X} (hlt : x < y)
    (hout : ∀ i, y ∈ cells i → x ∉ cells i) : x < cellMap e y := by
  by_cases hy : ∃ i, y ∈ cells i
  · obtain ⟨i, hi⟩ := hy
    rw [cellMap_inside hd e hi]
    exact lt_of_not_ge fun hn ↦ hout i hi ((hc i).out (e i ⟨y, hi⟩).property hi ⟨hn, hlt.le⟩)
  · rwa [cellMap_outside e hy]

private theorem cellMap_strictMono (hd : Pairwise fun i j ↦ Disjoint (cells i) (cells j))
    (hc : ∀ i, (cells i).OrdConnected) (e : ∀ i, cells i ≃o cells i) : StrictMono (cellMap e) := by
  intro x y hlt
  by_cases hx : ∃ i, x ∈ cells i
  · obtain ⟨i, hi⟩ := hx
    rw [cellMap_inside hd e hi]
    by_cases hy : y ∈ cells i
    · rw [cellMap_inside hd e hy]
      exact (e i).strictMono (show (⟨x, hi⟩ : cells i) < ⟨y, hy⟩ from hlt)
    · apply before_image hd hc
      · exact lt_of_not_ge fun hn ↦ hy ((hc i).out hi (e i ⟨x, hi⟩).property ⟨hlt.le, hn⟩)
      · intro j hj
        have hne : i ≠ j := fun he ↦ hy (he ▸ hj)
        exact Set.disjoint_left.mp (hd hne) (e i ⟨x, hi⟩).property
  · rw [cellMap_outside e hx]
    exact before_image hd hc e hlt fun i _ hi ↦ hx ⟨i, hi⟩

private noncomputable def cellIso (hd : Pairwise fun i j ↦ Disjoint (cells i) (cells j))
    (hc : ∀ i, (cells i).OrdConnected) (e : ∀ i, cells i ≃o cells i) : X ≃o X := by
  have hm := cellMap_strictMono hd hc e
  refine OrderIso.ofBijective (cellMap e) ⟨hm.injective, ?_⟩ (fun _ _ ↦ hm.le_iff_le)
  intro y
  by_cases hy : ∃ i, y ∈ cells i
  · obtain ⟨i, h⟩ := hy
    let x := (e i).symm ⟨y, h⟩
    exact ⟨x.val, (cellMap_inside hd e x.property).trans (congrArg Subtype.val
      ((e i).apply_symm_apply ⟨y, h⟩))⟩
  · exact ⟨y, cellMap_outside e hy⟩

/-- Glue actions by order automorphisms on pairwise disjoint convex cells. -/
public noncomputable def glueActions (hd : Pairwise fun i j ↦ Disjoint (cells i) (cells j))
    (hc : ∀ i, (cells i).OrdConnected) (σ : ∀ i, S →* cells i ≃o cells i) : S →* X ≃o X where
  toFun g := cellIso hd hc fun i ↦ σ i g
  map_one' := by
    ext x
    change cellMap (fun i ↦ σ i 1) x = x
    by_cases hx : ∃ i, x ∈ cells i
    · obtain ⟨i, hi⟩ := hx
      rw [cellMap_inside hd _ hi, map_one, RelIso.one_apply]
    · exact cellMap_outside _ hx
  map_mul' g h := by
    ext x
    change cellMap (fun i ↦ σ i (g * h)) x = cellMap (fun i ↦ σ i g) (cellMap (fun i ↦ σ i h) x)
    by_cases hx : ∃ i, x ∈ cells i
    · obtain ⟨i, hi⟩ := hx
      simp only [cellMap_inside hd _ hi, cellMap_inside hd _ ((σ i h) ⟨x, hi⟩).property, map_mul,
        RelIso.mul_apply]
    · simp only [cellMap_outside _ hx]

/-- A point in a prescribed cell follows that cell's action. -/
public theorem glueActions_inside (hd : Pairwise fun i j ↦ Disjoint (cells i) (cells j))
    (hc : ∀ i, (cells i).OrdConnected) (σ : ∀ i, S →* cells i ≃o cells i)
    (g : S) {i : ι} {x : X} (hx : x ∈ cells i) :
    glueActions hd hc σ g x = (σ i g ⟨x, hx⟩ : X) := cellMap_inside hd (fun j ↦ σ j g) hx

/-- The glued action fixes all points outside the union, even when the cells accumulate there. -/
public theorem glueActions_outside (hd : Pairwise fun i j ↦ Disjoint (cells i) (cells j))
    (hc : ∀ i, (cells i).OrdConnected) (σ : ∀ i, S →* cells i ≃o cells i)
    (g : S) {x : X} (hx : ¬∃ i, x ∈ cells i) : glueActions hd hc σ g x = x :=
  cellMap_outside (fun j ↦ σ j g) hx

end MathlibExt.GroupTheory.WiegoldNormalRank
