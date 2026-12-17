/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Hybrid

/-!
# Unification of modal formulas

The unification problem for a logic asks which formulas have a substitution instance among
its theorems. In the two-box language, substitution acts on variables and fixes nominals;
taking the nominal type to be `Empty` gives the nominal-free language.

Source: F. Wolter and M. Zakharyaschev, *Undecidability of the unification and admissibility
problems for modal and description logics*, Definition 2.2 and §4, DOI: 10.1145/1380572.1380574.
-/

@[expose] public section

namespace Cslib.Modal.Hybrid

universe u v

variable {Atom : Type u} {Nominal : Type v}

/-- The yes-instances of the unification problem for a set `L` of theorems. An assignment
replaces ordinary variables by formulas of the same language, leaving every nominal fixed. -/
def Unifiable (L : Set (Formula Atom Nominal)) (p : Formula Atom Nominal) : Prop :=
  ∃ σ : Atom → Formula Atom Nominal, p.subst σ ∈ L

/-- Substitution for a variable can produce any formula, so a variable is unifiable precisely
when the logic contains at least one formula. -/
@[simp] theorem unifiable_atom_iff (L : Set (Formula Atom Nominal)) (a : Atom) :
    Unifiable L (.atom a) ↔ L.Nonempty := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ a, hσ⟩
  · rintro ⟨q, hq⟩
    exact ⟨fun _ ↦ q, hq⟩

/-- Nominals cannot be replaced, so a nominal has a unifier exactly when it is a theorem. -/
@[simp] theorem unifiable_nominal_iff (L : Set (Formula Atom Nominal)) (i : Nominal) :
    Unifiable L (.nominal i) ↔ Formula.nominal i ∈ L :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Formula.atom, h⟩⟩

/-- A unifier for a substitution instance gives a unifier for the original formula by
composition of substitutions. No closure assumption on the set of theorems is needed. -/
theorem unifiable_of_subst {L : Set (Formula Atom Nominal)} {p : Formula Atom Nominal}
    (τ : Atom → Formula Atom Nominal) (h : Unifiable L (p.subst τ)) : Unifiable L p := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨fun a ↦ (τ a).subst σ, ?_⟩
  have comp (q : Formula Atom Nominal) :
      (q.subst τ).subst σ = q.subst (fun a ↦ (τ a).subst σ) := by
    induction q <;> simp [Formula.subst, *]
  exact comp p ▸ hσ

end Cslib.Modal.Hybrid
