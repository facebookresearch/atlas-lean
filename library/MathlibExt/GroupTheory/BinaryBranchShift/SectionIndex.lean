/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.BranchKernel
public import MathlibExt.GroupTheory.BinaryBranchShift.LoopSections
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Index calculations at the first level

The root stabilizer embeds by sections as a finite-index subgroup of
the direct square. Its images on the two factors are onto. For any
finite-index subgroup, the commutator subgroup has finite index too,
by finite generation and torsion of its abelianization.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Subgroup Letter

/-- A finite-index subgroup of a finite-index subgroup has finite-index
image in the ambient group, by `Subgroup.index_map_subtype`. -/
theorem nested_index {G : Type} [Group G] {H : Subgroup G} [H.FiniteIndex]
    (K : Subgroup H) [K.FiniteIndex] : (K.map H.subtype).FiniteIndex :=
  finiteIndex_iff.mpr (by rw [index_map_subtype]; exact mul_ne_zero index_ne_zero index_ne_zero)

/-- The derived subgroup of a finite-index subgroup has finite index in
the binary group. The abelianization is finite by
`CommGroup.finite_of_fg_isMulTorsion`. -/
theorem derived_index (H : Subgroup Γ) [H.FiniteIndex] : (⁅H, H⁆).FiniteIndex := by
  have hs := Group.Abelianization.surjective_of H
  let := Group.fg_of_surjective hs
  have ht := (torsion.to_subgroup H).of_surjective _ hs
  let : Finite (Group.Abelianization H) :=
    CommGroup.finite_of_fg_isMulTorsion _ (ht.isOfFinOrder (by decide))
  let : (_root_.commutator H).FiniteIndex := by
    rw [← Group.Abelianization.ker_of]
    infer_instance
  have h := nested_index (_root_.commutator H)
  rw [_root_.commutator, map_commutator, Subgroup.map_top, range_subtype] at h
  exact h

/-- The group fixing the two first letters. -/
def fixers : Subgroup Γ where
  carrier := {g | root g false = false}
  one_mem' := root_one _
  mul_mem' := fun {g h} hg hh => (root_mul g h false).trans ((congrArg (root h) hg).trans hh)
  inv_mem' := fun {g} hg => (root_inv g false).trans hg

instance : fixers.FiniteIndex := by
  let f (i : Bool) := (QuotientGroup.mk (if i then gen a else (1 : Γ)) : Γ ⧸ fixers)
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨root g false, QuotientGroup.eq.mpr ?_⟩
    change root ((if root g false then gen a else 1)⁻¹ * g) false = false
    cases h : root g false <;> simp [pass, root_bit g true, h]
  exact finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective f hs)

/-- The section projection from the root stabilizer. -/
noncomputable def projection (i : Bool) : fixers →* Γ where
  toFun g := sec g.val i
  map_one' := sec_one i
  map_mul' g h := (sec_mul _ _ _).trans (by rw [root_fix g.property])

/-- The section projection maps the root stabilizer onto the binary group. -/
theorem projection_onto (i : Bool) : Function.Surjective (projection i) := by
  intro x
  obtain ⟨g, hg, he⟩ := sec_surjective i x
  exact ⟨⟨g, hg⟩, he⟩

/-- Computing a child's subgroup by first restricting the domain. -/
theorem child_eq (H : Subgroup Γ) (i : Bool) :
    child H i = (H.subgroupOf fixers).map (projection i) := by
  ext x
  constructor
  · rintro ⟨g, hg, hr, rfl⟩
    exact ⟨⟨g, hr⟩, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, hg, g.property, rfl⟩

instance (H : Subgroup Γ) (i : Bool) [H.FiniteIndex] : (child H i).FiniteIndex := by
  rw [child_eq]
  exact FiniteIndex.map_of_surjective _ (projection_onto i)

instance (H : Subgroup Γ) (i : Bool) [H.Normal] : (child H i).Normal := by
  rw [child_eq]
  exact Subgroup.Normal.map inferInstance _ (projection_onto i)

/-- The two sections of a root fixer as a single homomorphism. -/
noncomputable def pair : fixers →* Γ × Γ := (projection false).prod (projection true)

/-- The two sections together determine a root fixer. -/
theorem pair_injective : Function.Injective pair := by
  intro g h he
  apply Subtype.ext
  apply split_ext ((show root g.val false = false from g.property).trans
    (show root h.val false = false from h.property).symm)
  rintro (_ | _)
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

/-- Two independent sections from the same subgroup combine there. -/
theorem combine {H : Subgroup Γ} {x y : Γ} (hx : x ∈ onSide H false) (hy : y ∈ onSide H true) :
    ∃ g : fixers, g.val ∈ H ∧ pair g = (x, y) := by
  obtain ⟨u, hu, hr, rfl, he⟩ := hx
  obtain ⟨v, hv, hs, rfl, hf⟩ := hy
  refine ⟨⟨u * v, (root_mul _ _ _).trans (by rw [hr, hs])⟩, H.mul_mem hu hv, ?_⟩
  change (sec (u * v) false, sec (u * v) true) = _
  rw [sec_mul, sec_mul, root_fix hr, root_fix hr]
  change sec u true = 1 at he
  change sec v false = 1 at hf
  rw [he, hf, one_mul, mul_one]

instance : pair.range.FiniteIndex := by
  apply finiteIndex_of_le (H := branch.prod branch)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨g, _, he⟩ := combine (H := branch) (x := x) (y := y)
    (branch_copy hx false) (branch_copy hy true)
  exact ⟨g, he⟩

/-- If both independent section subgroups have finite index, then so
does the original subgroup. -/
theorem index_of_sides {H : Subgroup Γ} (h : ∀ i, (onSide H i).FiniteIndex) :
    H.FiniteIndex := by
  let K := ((onSide H false).prod (onSide H true)).comap pair
  let := h false
  let := h true
  have hk := nested_index K
  apply finiteIndex_of_le (H := K.map fixers.subtype)
  rintro _ ⟨g, hg, rfl⟩
  have he : pair g ∈ (onSide H false).prod (onSide H true) := hg
  obtain ⟨v, hv, he'⟩ := combine he.1 he.2
  exact (pair_injective he') ▸ hv

end MathlibExt.GroupTheory.BinaryBranchShift
