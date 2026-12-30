/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALCISCCProductConstraints

/-!
# Tests for the multiplication constraints of ALCISCC++

The concept names are `A = 0`, `B = 1` and `C = 2` in `Fin 3`, and the role names are
`r = false` and `s = true`.

1. In the interpretation with two elements `a = false` and `b = true`, one `r`-edge and one
   `s`-edge from `a` to `b`, `A = {a}` and `B = C = {b}`, the seven constraints hold.
2. In the same interpretation with `A` empty, the constraint $A \equiv \exists r.\top$ fails.
3. In the interpretation with edges from both elements to `b` for both roles, the element `b` has
   two `s`-predecessors, so the constraint $\top \sqsubseteq \mathrm{sat}(|s^-| \leq 1)$ fails.
-/

open Cslib.Logic.Modal Cslib.Logic.Modal.ALC Cslib.Logic.Modal.ALCSCCPlusPlusWanted

namespace ALCISCCProductConstraintsTest

-- The semantics over the concept names `Fin 3` and the role names `Bool`, with inverse roles.
private noncomputable abbrev S : Semantics (Fin 3) Bool true := semantics (Fin 3) Bool true

-- Two elements, one edge from `false` to `true` for each role, and the given concept names.
private abbrev model (val : Bool → Fin 3 → Prop) : FiniteInterpretation (Fin 3) Bool Empty where
  base :=
    { Domain := Bool
      nonempty_domain := ⟨false⟩
      modal := ⟨⟨fun _ x ys => x = false ∧ ys PUnit.unit = true⟩, val⟩
      individual := fun a => a.elim }
  finite_domain := inferInstanceAs (Finite Bool)

-- `A = {false}` and `B = C = {true}`.
private abbrev val : Bool → Fin 3 → Prop := fun x c => if c = 0 then x = false else x = true

private theorem extension_name (v : Bool → Fin 3 → Prop) (c : Fin 3) :
    S.extension (model v) (.alc (.atom c)) = {d | v d c} := by
  rw [S.alc_extension]
  ext d
  simp [Satisfies]

private theorem extension_top (I : FiniteInterpretation (Fin 3) Bool Empty) (c : Fin 3) :
    S.extension I (.top c) = Set.univ := by
  rw [ExtendedConcept.top, S.or_extension, S.not_extension]
  exact Set.union_compl_self _

-- 1. The seven constraints hold.
example : S.ProductConstraints (model val) 0 1 2 false true where
  domain_r := by
    rw [extension_name, ExtendedConcept.existsTop, S.sat_extension]
    ext d
    cases d <;> simp [Formula.Holds, Constraint.Holds, IntegerTerm.eval, SetTerm.eval,
      RoleTerm.successors, RoleTerm.Holds, Cslib.Frame.diagonal, val]
  range_r := by
    rw [extension_name, ExtendedConcept.existsTop, S.sat_extension]
    ext d
    cases d <;> simp [Formula.Holds, Constraint.Holds, IntegerTerm.eval, SetTerm.eval,
      RoleTerm.successors, RoleTerm.Holds, Cslib.Frame.diagonal, val]
  successors_r := by
    rw [extension_name, S.sat_extension]
    intro d hd
    simp only [val, Set.mem_ofPred_eq] at hd
    subst hd
    simp only [Set.mem_ofPred_eq, Formula.Holds, Constraint.Holds, SetTerm.eval, extension_name,
      RoleTerm.successors, RoleTerm.Holds, Cslib.Frame.diagonal]
    ext e
    cases e <;> simp [val]
  predecessors_r := by
    rw [extension_name, S.sat_extension]
    intro d hd
    simp only [val, Set.mem_ofPred_eq] at hd
    subst hd
    simp only [Set.mem_ofPred_eq, Formula.Holds, Constraint.Holds, SetTerm.eval, extension_name,
      RoleTerm.successors, RoleTerm.Holds, Cslib.Frame.diagonal]
    ext e
    cases e <;> simp [val]
  card_r_eq_card_s := by
    rw [extension_top, S.sat_extension]
    intro d _
    simp [Formula.Holds, Constraint.Holds, IntegerTerm.eval, SetTerm.eval, RoleTerm.successors,
      RoleTerm.Holds, Cslib.Frame.diagonal]
  range_s := by
    rw [extension_name, ExtendedConcept.existsTop, S.sat_extension]
    ext d
    cases d <;> simp [Formula.Holds, Constraint.Holds, IntegerTerm.eval, SetTerm.eval,
      RoleTerm.successors, RoleTerm.Holds, Cslib.Frame.diagonal, val]
  predecessors_s := by
    rw [extension_top, S.sat_extension]
    intro d _
    cases d <;> simp [Formula.Holds, Constraint.Holds, IntegerTerm.eval, SetTerm.eval,
      RoleTerm.successors, RoleTerm.Holds, Cslib.Frame.diagonal]

-- 2. With `A` empty, `A ≡ ∃r.⊤` fails at `false`, which has an `r`-successor.
example : ¬ S.ProductConstraints (model fun x c => c ≠ 0 ∧ x = true) 0 1 2 false true := by
  intro h
  have h₁ := h.domain_r
  rw [extension_name, ExtendedConcept.existsTop, S.sat_extension] at h₁
  have h₂ := congrArg (false ∈ ·) h₁
  simp [Formula.Holds, Constraint.Holds, IntegerTerm.eval, SetTerm.eval, RoleTerm.successors,
    RoleTerm.Holds, Cslib.Frame.diagonal] at h₂

-- Both elements have an edge to `true`, for each role.
private abbrev model₂ : FiniteInterpretation (Fin 3) Bool Empty where
  base :=
    { Domain := Bool
      nonempty_domain := ⟨false⟩
      modal := ⟨⟨fun _ _ ys => ys PUnit.unit = true⟩, val⟩
      individual := fun a => a.elim }
  finite_domain := inferInstanceAs (Finite Bool)

-- 3. `true` has two `s`-predecessors, so `⊤ ⊑ sat(|s⁻| ≤ 1)` fails at `true`.
example : ¬ S.ProductConstraints model₂ 0 1 2 false true := by
  intro h
  have h₁ := h.predecessors_s
  have h₂ := h₁ (by rw [extension_top]; exact Set.mem_univ true)
  rw [S.sat_extension] at h₂
  simp [Formula.Holds, Constraint.Holds, IntegerTerm.eval, SetTerm.eval, RoleTerm.successors,
    RoleTerm.Holds, Cslib.Frame.diagonal] at h₂
  exact Bool.false_ne_true (h₂ (by simp) (by simp))

end ALCISCCProductConstraintsTest
