/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.RegularClosedFrame

/-!
# The Boolean algebra of regular closed sets

For any topological space `T`, the subtype `{X : Set T // IsRegularClosed X}` of regular closed
subsets carries a Boolean algebra structure whose order is inclusion, with join `X ∪ Y`, meet
`rcInf X Y = closure (interior (X ∩ Y))`, complement `rcCompl X = closure Xᶜ`, bottom `∅`,
and top `Set.univ`.
-/

@[expose] public section

namespace Topology.RegularClosedWanted

open Topology.RegularClosed

private theorem rcInf_subset_left {T : Type*} [TopologicalSpace T] {X Y : Set T}
    (hX : IsRegularClosed X) : rcInf X Y ⊆ X :=
  closure_minimal (interior_subset.trans Set.inter_subset_left) hX.isClosed

private theorem rcInf_subset_right {T : Type*} [TopologicalSpace T] {X Y : Set T}
    (hY : IsRegularClosed Y) : rcInf X Y ⊆ Y :=
  closure_minimal (interior_subset.trans Set.inter_subset_right) hY.isClosed

private theorem subset_rcInf {T : Type*} [TopologicalSpace T] {X Y Z : Set T}
    (hZ : IsRegularClosed Z) (hZX : Z ⊆ X) (hZY : Z ⊆ Y) : Z ⊆ rcInf X Y := by
  have h : Z ⊆ X ∩ Y := Set.subset_inter hZX hZY
  calc Z = closure (interior Z) := hZ.symm
    _ ⊆ closure (interior (X ∩ Y)) := closure_mono (interior_mono h)

private theorem rcInf_rcCompl_eq_empty {T : Type*} [TopologicalSpace T] {X : Set T} :
    rcInf X (rcCompl X) = ∅ := by
  unfold rcInf rcCompl
  have hint : interior (X ∩ closure Xᶜ) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have hsub : interior (X ∩ closure Xᶜ) ⊆ X :=
      interior_subset.trans Set.inter_subset_left
    have hcl : x ∈ closure Xᶜ := (interior_subset hx).2
    obtain ⟨y, hyU, hyC⟩ := mem_closure_iff.mp hcl _ isOpen_interior hx
    exact hyC (hsub hyU)
  rw [hint, closure_empty]

private theorem union_rcCompl_eq_univ {T : Type*} [TopologicalSpace T] (X : Set T) :
    X ∪ rcCompl X = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true, rcCompl]
  by_cases hx : x ∈ X
  · exact Or.inl hx
  · exact Or.inr (subset_closure hx)

private theorem rcInf_union_subset {T : Type*} [TopologicalSpace T] {X Y Z : Set T}
    (hX : IsRegularClosed X) :
    rcInf (X ∪ Y) (X ∪ Z) ⊆ X ∪ rcInf Y Z := by
  unfold rcInf
  refine closure_minimal ?_ (hX.isClosed.union isClosed_closure)
  intro x hx
  by_cases hxX : x ∈ X
  · exact Or.inl hxX
  · right
    have hW_open : IsOpen (interior ((X ∪ Y) ∩ (X ∪ Z)) ∩ Xᶜ) :=
      isOpen_interior.inter hX.isClosed.isOpen_compl
    have hW_sub : interior ((X ∪ Y) ∩ (X ∪ Z)) ∩ Xᶜ ⊆ Y ∩ Z := by
      rintro y ⟨hyI, hyC⟩
      have hyU := interior_subset hyI
      exact ⟨hyU.1.resolve_left hyC, hyU.2.resolve_left hyC⟩
    exact subset_closure (interior_maximal hW_sub hW_open ⟨hx, hxX⟩)

/-- **The regular closed sets form a Boolean algebra.** For a topological space `T`, the type of
regular closed subsets of `T` carries a Boolean algebra whose order is inclusion and whose
operations are `X ⊔ Y = X ∪ Y`, `X ⊓ Y = closure (interior (X ∩ Y))`, `Xᶜ = closure Xᶜ`,
`⊥ = ∅` and `⊤ = T`.

Source: [R. Kontchakov, Y. Nenov, I. Pratt-Hartmann and M. Zakharyaschev, *Topological logics
with connectedness over Euclidean spaces* (Section 2.1, p. A:7)][kontchakov2013topological]. -/
public theorem exists_booleanAlgebra_regularClosed (T : Type*) [TopologicalSpace T] :
    ∃ _ : BooleanAlgebra {X : Set T // IsRegularClosed X},
      (∀ X Y : {X : Set T // IsRegularClosed X}, X ≤ Y ↔ X.1 ⊆ Y.1) ∧
      (∀ X Y : {X : Set T // IsRegularClosed X}, (X ⊔ Y).1 = X.1 ∪ Y.1) ∧
      (∀ X Y : {X : Set T // IsRegularClosed X}, (X ⊓ Y).1 = rcInf X.1 Y.1) ∧
      (∀ X : {X : Set T // IsRegularClosed X}, Xᶜ.1 = rcCompl X.1) ∧
      (⊥ : {X : Set T // IsRegularClosed X}).1 = ∅ ∧
      (⊤ : {X : Set T // IsRegularClosed X}).1 = Set.univ := by
  let RC := {X : Set T // IsRegularClosed X}
  let ba : BooleanAlgebra RC :=
    { le := fun X Y => X.1 ⊆ Y.1
      lt := fun X Y => X.1 ⊆ Y.1 ∧ ¬ Y.1 ⊆ X.1
      le_refl := fun _ => Set.Subset.rfl
      le_trans := fun _ _ _ => Set.Subset.trans
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := fun _ _ hXY hYX => Subtype.ext (Set.Subset.antisymm hXY hYX)
      sup := fun X Y => ⟨X.1 ∪ Y.1, X.2.union Y.2⟩
      le_sup_left := fun _ _ => Set.subset_union_left
      le_sup_right := fun _ _ => Set.subset_union_right
      sup_le := fun _ _ _ => Set.union_subset
      inf := fun X Y => ⟨rcInf X.1 Y.1, isRegularClosed_rcInf X.1 Y.1⟩
      inf_le_left := fun X _ => rcInf_subset_left X.2
      inf_le_right := fun _ Y => rcInf_subset_right Y.2
      le_inf := fun Z _ _ hZX hZY => subset_rcInf Z.2 hZX hZY
      le_sup_inf := fun X Y Z => rcInf_union_subset X.2
      top := ⟨Set.univ, isRegularClosed_univ⟩
      le_top := fun _ => Set.subset_univ _
      bot := ⟨∅, isRegularClosed_empty⟩
      bot_le := fun _ => Set.empty_subset _
      compl := fun X => ⟨rcCompl X.1, X.2.rcCompl⟩
      sdiff := fun X Y => ⟨rcInf X.1 (rcCompl Y.1), isRegularClosed_rcInf _ _⟩
      himp := fun X Y => ⟨Y.1 ∪ rcCompl X.1, Y.2.union X.2.rcCompl⟩
      inf_compl_le_bot := fun X => by
        change rcInf X.1 (rcCompl X.1) ⊆ ∅
        rw [rcInf_rcCompl_eq_empty]
      top_le_sup_compl := fun X => by
        change Set.univ ⊆ X.1 ∪ rcCompl X.1
        rw [union_rcCompl_eq_univ]
      sdiff_eq := fun _ _ => rfl
      himp_eq := fun _ _ => rfl }
  exact ⟨ba, fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩

end Topology.RegularClosedWanted
