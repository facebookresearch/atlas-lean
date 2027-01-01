/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Zorn

/-!
# Countable joins suffice under the countable chain condition

In a Boolean algebra with all countable joins and the countable chain condition, every set
has a least upper bound equal to that of a countable subset. The resulting complete Boolean
algebra has the original Boolean operations.
-/

@[expose] public section

open Set

namespace MathlibExt.MeasureTheory.BooleanSubmeasure

/-- In a Boolean algebra having countable joins and the countable chain condition, every set has
a least upper bound which is also the least upper bound of a countable subset. -/
theorem exists_countable_isLUB {B : Type*} [BooleanAlgebra B]
    (hc : ∀ T : Set B, T.Pairwise Disjoint → T.Countable)
    (hσ : ∀ T : Set B, T.Countable → ∃ b, IsLUB T b) (S : Set B) :
    ∃ b, IsLUB S b ∧ ∃ T ⊆ S, T.Countable ∧ IsLUB T b := by
  let D := {x : B | ∃ y ∈ S, x ≤ y}
  let P := {T : Set B | T ⊆ D ∧ T.Pairwise Disjoint}
  obtain ⟨M, hM⟩ := zorn_subset P (fun c hc hchain ↦
    ⟨⋃₀ c, ⟨(by rintro x ⟨T, hT, hx⟩; exact (hc hT).1 hx),
      (pairwise_sUnion hchain.directedOn).mpr (fun _ ht ↦ (hc ht).2)⟩,
        fun _ ↦ subset_sUnion_of_mem⟩)
  obtain ⟨b, hb⟩ := hσ M (hc M hM.prop.2)
  have hupper : b ∈ upperBounds S := by
    intro x hx
    let d := x \ b
    have hd : d ∈ D := ⟨x, hx, sdiff_le⟩
    have hdisj : Disjoint d b := disjoint_sdiff_self_left
    have hinsert : insert d M ∈ P := ⟨insert_subset hd hM.prop.1,
      pairwise_insert_of_symm.mpr ⟨hM.prop.2, fun _ hy _ ↦ hdisj.mono_right (hb.1 hy)⟩⟩
    have hm : d ∈ M := hM.le_of_ge hinsert (subset_insert d M) (mem_insert d M)
    exact sdiff_eq_bot_iff.mp (hdisj.eq_bot_of_le (hb.1 hm))
  choose f hf hle using fun x : M ↦ hM.prop.1 x.property
  let T := Set.range f
  have hTS : T ⊆ S := by rintro _ ⟨x, rfl⟩; exact hf x
  have hTb : IsLUB T b := ⟨fun _ hx ↦ hupper (hTS hx), fun _ hu ↦ hb.2
    (fun x hx ↦ (hle ⟨x, hx⟩).trans (hu (show f ⟨x, hx⟩ ∈ T from ⟨⟨x, hx⟩, rfl⟩)))⟩
  let instCountableM : Countable M := (hc M hM.prop.2).to_subtype
  exact ⟨b, ⟨hupper, fun _ hu ↦ hTb.2 (fun _ hx ↦ hu (hTS hx))⟩, T, hTS, countable_range f, hTb⟩

/-- Upgrade a Boolean algebra with countable joins and the countable chain condition to a
complete Boolean algebra without changing its Boolean operations. -/
@[instance_reducible]
noncomputable def completeOfCountableJoins {B : Type*} [ba : BooleanAlgebra B]
    (hc : ∀ T : Set B, T.Pairwise Disjoint → T.Countable)
    (hσ : ∀ T : Set B, T.Countable → ∃ b, IsLUB T b) : CompleteBooleanAlgebra B := by
  let lub (S : Set B) := (exists_countable_isLUB hc hσ S).choose
  have hlub (S : Set B) : IsLUB S (lub S) := (exists_countable_isLUB hc hσ S).choose_spec.1
  exact { ba with
    sSup := lub
    sInf := fun S ↦ lub (lowerBounds S)
    isLUB_sSup := hlub
    isGLB_sInf := fun S ↦ isLUB_lowerBounds.mp (hlub (lowerBounds S)) }

end MathlibExt.MeasureTheory.BooleanSubmeasure
