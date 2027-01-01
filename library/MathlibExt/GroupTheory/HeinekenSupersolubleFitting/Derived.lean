/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Soluble
public import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The derived group of the semidirect product
-/

@[expose] public section

namespace HeinekenWitness

open scoped commutatorElement

/-- The image in `H` of the standard generator of `Q`. -/
def outer : H := SemidirectProduct.inr (Multiplicative.ofAdd 1 : Q)

/-- Pairs whose commutators detect the five successive flag layers inside `P`. -/
def pair : ℕ → H × H
  | 0 => (embedP d₂, embedP c)
  | 1 => (embedP d₁, embedP c)
  | 2 => (embedP b, embedP c)
  | 3 => (embedP b, outer)
  | _ => (embedP c, outer)

/-- The flag-layer witness obtained by taking the commutator of the inverses in `pair i`. -/
def witness (i : ℕ) : H := ⁅(pair i).1⁻¹, (pair i).2⁻¹⁆

private theorem witness_grade (i : ℕ) (hi : i < 5) :
    witness i ∈ flag (i + 1) ∧ witness i ∉ flag i := by
  interval_cases i <;> decide

/-- Containing the witnesses in the first `j ≤ 5` layers suffices to contain the `j`th flag
subgroup. -/
theorem flag_le_of_witnesses (j : ℕ) (hj : j ≤ 5) (S : Subgroup H)
    (hw : ∀ i < j, witness i ∈ S) : flag j ≤ S := by
  induction j with
  | zero => simp [flag_zero]
  | succ i ih =>
    have hg := witness_grade i (by omega)
    have hstr : flag i < flag (i + 1) ⊓ S := lt_of_le_not_ge
      (le_inf (flag_le i) (ih (by omega) (fun n hn => hw n (by omega))))
      fun h => hg.2 (h ⟨hg.1, hw i (by omega)⟩)
    by_contra hbad
    have hlt : flag (i + 1) ⊓ S < flag (i + 1) := lt_of_le_not_ge inf_le_left
      (fun h => hbad (h.trans inf_le_right))
    have h₁ := depth_lt hstr
    have h₂ := depth_lt hlt
    have h₃ := depth_gap i (by omega)
    omega

/-- The derived subgroup of `H` is the embedded copy of `P`. -/
theorem derived_H : commutator H = (SemidirectProduct.inl : P →* H).range := by
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  refine le_antisymm (Group.Abelianization.commutator_le_ker _) ?_
  rw [← flag_five]
  exact flag_le_of_witnesses 5 le_rfl _ fun _ _ =>
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The first three flag layers belong to the embedded derived subgroup of `P`. -/
theorem flag_three_le_derived : flag 3 ≤ (commutator P).map embedP := by
  apply flag_le_of_witnesses 3 (by decide)
  intro i hi
  have lift_mem (a g : P) : ⁅(embedP a)⁻¹, (embedP g)⁻¹⁆ ∈ (commutator P).map embedP := by
    exact ⟨⁅a⁻¹, g⁻¹⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
      by simp [map_commutatorElement]⟩
  interval_cases i <;> apply lift_mem

end HeinekenWitness
