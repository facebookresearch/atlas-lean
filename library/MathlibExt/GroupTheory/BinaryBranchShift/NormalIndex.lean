/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.SectionIndex

/-!
# Nontrivial normal subgroups have finite index

Induct on the length of a vertex that is moved. A flip produces the
branching subgroup in both child projections by a commutator. If the
root is fixed, the motion occurs in one section and a swap transports it
to the other. A further commutator isolates one sheet at a time.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Subgroup Letter
open scoped commutatorElement

variable {N : Subgroup Γ} [N.Normal]

private theorem sides_large (h : ∀ i, (child N i).FiniteIndex) : N.FiniteIndex := by
  apply index_of_sides
  intro i
  let := h i
  let L := child N i ⊓ branch
  have hL := derived_index L
  apply finiteIndex_of_le (H := ⁅L, L⁆)
  apply commutator_le.mpr
  rintro _ ⟨⟨g, hg, hr, rfl⟩, _⟩ y ⟨_, hy⟩
  obtain ⟨u, _, hu, rfl, ho⟩ := branch_copy hy i
  refine ⟨⁅g, u⁆, commutator_le_left N ⊤ (commutator_mem_commutator hg (mem_top u)), ?_, ?_, ?_⟩
  · simp [commutatorElement_def, hr, hu]
  · simp only [commutatorElement_def, sec_mul, root_mul, root_inv, sec_inv,
      root_fix hr, root_fix hu]
  · simp [commutatorElement_def, sec_inv, root_fix hr, root_fix hu, ho]

private theorem flip_large {g : Γ} (hg : g ∈ N) (h : root g false = true) :
    N.FiniteIndex := by
  apply sides_large
  intro i
  apply finiteIndex_of_le (H := branch)
  intro x hx
  obtain ⟨u, _, hu, rfl, ho⟩ := branch_copy hx i
  have hm : u * g * u⁻¹ * g⁻¹ ∈ N :=
    N.mul_mem (Normal.conj_mem _ hg u) (N.inv_mem hg)
  refine ⟨_, hm, ?_, ?_⟩
  · simp [root_fix hu, root_flip h]
  · rw [sec_mul, sec_mul, sec_mul, root_mul, root_mul, root_inv, root_fix hu,
      root_fix hu, root_mul, root_fix hu, sec_cancel, sec_inv, root_fix hu, root_flip h, ho]
    simp

private theorem moved_index (v : List Bool) {g : Γ} (hg : g ∈ N) (hm : act g v ≠ v) :
    N.FiniteIndex := by
  induction v generalizing N g with
  | nil => exact (hm (act_nil g)).elim
  | cons i v ih =>
    cases hr : root g false with
    | true => exact flip_large hg hr
    | false =>
      have hm' : act (sec g i) v ≠ v := fun he => hm (by rw [act_cons, root_fix hr, he])
      apply sides_large
      intro j
      apply ih (g := sec g i) _ hm'
      by_cases he : i = j
      · subst j
        exact ⟨_, hg, hr, rfl⟩
      have hn : (!j) = i := by cases i <;> cases j <;> simp_all
      refine ⟨_, Normal.conj_mem _ hg (gen a), ?_, ?_⟩
      · simp [pass, root_fix hr]
      · simp [pass, part, root_fix hr, hn]

/-- Every normal subgroup containing a nonidentity element has finite index. -/
theorem normal_index {g : Γ} (hg : g ∈ N) (hn : g ≠ 1) : N.FiniteIndex := by
  obtain ⟨v, hv⟩ := not_forall.mp (show ¬ ∀ v, act g v = v from fun h => hn (act_ext h))
  exact moved_index v hg hv

private theorem seed_nontrivial : seed ≠ 1 := by
  intro he
  have ht := seed_sections.2.1
  rw [he, sec_one] at ht
  have hh := congrArg (fun g => root g false) ht
  simp [Letter.pass] at hh

instance : Infinite Γ := by
  constructor
  intro hf
  let := Fintype.ofFinite branch
  let f (g : branch) : Γ × Γ := (sec g.val false, sec g.val true)
  have hp (p : branch × branch) : ∃ g : branch, f g = (p.1.val, p.2.val) := by
    obtain ⟨v, hv, he⟩ := combine (H := branch) (x := p.1.val) (y := p.2.val)
      (branch_copy p.1.property false) (branch_copy p.2.property true)
    exact ⟨⟨v, hv⟩, he⟩
  choose j hj using hp
  have hi : Function.Injective j := by
    intro p q h
    have he := (hj p).symm.trans ((congrArg f h).trans (hj q))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  have hh := Fintype.card_le_of_injective j hi
  rw [Fintype.card_prod] at hh
  have hx : (⟨seed, seed_mem⟩ : branch) ≠ 1 := fun h => seed_nontrivial (congrArg Subtype.val h)
  let : Nontrivial branch := ⟨_, _, hx⟩
  exact (lt_mul_of_one_lt_left Fintype.card_pos Fintype.one_lt_card).not_ge hh

end MathlibExt.GroupTheory.BinaryBranchShift
