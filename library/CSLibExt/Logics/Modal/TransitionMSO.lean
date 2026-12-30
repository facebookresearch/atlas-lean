/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.GraphMSO
public import CSLibExt.Logics.Modal.StepwiseRemoval

/-!
# Monadic second-order logic over transition systems

The two scopes of a graph formula index state variables and set variables. In a transition
model the node-label atom tests a proposition. A state can satisfy any set of propositions,
including the empty set. The derived connectives and existential quantifiers below are
written in the primitive syntax of implication, falsity and universal quantification.
-/

@[expose] public section

namespace Cslib.Logic.GraphMSO.Formula

open Cslib.Modal.StepwiseRemoval (RelModel)

variable {S A P : Type*} {n m : ℕ}

/-- Satisfaction of a finite monadic second-order formula on a transition model with
nonempty state type `S`, actions `A` and propositions `P`. Equality compares states, `edge`
tests the indicated action relation, `lab` tests the proposition at a state and `mem` tests
membership in the assigned set. Falsity and implication have their classical meanings.
The quantifiers bind index zero in their own scope and range over all states and all
subsets of states, including infinite subsets.

Source: [J. Bradfield and C. Stirling, *Modal mu-calculi* (authors’ preprint, §8.1,
pp. 23–24)][bradfield2005modalmucalculi] (not read; unverified). -/
def RealizeTransition (M : RelModel S A P) :
    {n m : ℕ} → Formula P A n m → (Fin n → S) → (Fin m → Set S) → Prop
  | _, _, .bot, _, _ => False
  | _, _, .eq x y, ν, _ => ν x = ν y
  | _, _, .lab p x, ν, _ => M.valuation (ν x) p
  | _, _, .edge a x y, ν, _ => M.rel a (ν x) (ν y)
  | _, _, .mem x X, ν, μ => ν x ∈ μ X
  | _, _, .imp φ ψ, ν, μ => φ.RealizeTransition M ν μ → ψ.RealizeTransition M ν μ
  | _, _, .all φ, ν, μ => ∀ s : S, φ.RealizeTransition M (Fin.cons s ν) μ
  | _, _, .allSet φ, ν, μ => ∀ U : Set S, φ.RealizeTransition M ν (Fin.cons U μ)

/-- On a nonempty labelled graph viewed as a transition model, where a proposition
holds exactly at the states bearing that label, both interpretations agree under
every assignment of the two sorts of variables. -/
theorem realizeTransition_iff_realize [Nonempty S] (g : LabelledGraph S P A)
    (φ : Formula P A n m) (ν : Fin n → S) (μ : Fin m → Set S) :
    φ.RealizeTransition
      ⟨inferInstance, fun a s t => g.edge s a t, fun s p => g.label s = p⟩ ν μ ↔
      φ.Realize g ν μ := by
  induction φ with
  | bot | eq | lab | edge | mem => simp [RealizeTransition]
  | imp φ ψ ih jh => rw [RealizeTransition, realize_imp, ih, jh]
  | all φ ih =>
    rw [RealizeTransition, realize_all]
    exact forall_congr' fun s => ih (Fin.cons s ν) μ
  | allSet φ ih =>
    rw [RealizeTransition, realize_allSet]
    exact forall_congr' fun U => ih ν (Fin.cons U μ)

variable {M : RelModel S A P} {ν : Fin n → S} {μ : Fin m → Set S}

/-- Negation, encoded as implication to falsity, reverses satisfaction. -/
theorem realizeTransition_neg (φ : Formula P A n m) :
    (φ.imp .bot).RealizeTransition M ν μ ↔ ¬ φ.RealizeTransition M ν μ := by
  simp only [RealizeTransition, imp_false]

/-- The encoding of conjunction as $¬(φ → ¬ψ)$ requires both formulas to hold. -/
theorem realizeTransition_and (φ ψ : Formula P A n m) :
    ((φ.imp (ψ.imp .bot)).imp .bot).RealizeTransition M ν μ ↔
      φ.RealizeTransition M ν μ ∧ ψ.RealizeTransition M ν μ := by
  rw [realizeTransition_neg, RealizeTransition, realizeTransition_neg, Classical.not_imp, not_not]

/-- The encoding of disjunction as $¬φ → ψ$ requires at least one formula to hold. -/
theorem realizeTransition_or (φ ψ : Formula P A n m) :
    ((φ.imp .bot).imp ψ).RealizeTransition M ν μ ↔
      φ.RealizeTransition M ν μ ∨ ψ.RealizeTransition M ν μ := by
  rw [RealizeTransition, realizeTransition_neg]
  exact or_iff_not_imp_left.symm

/-- The dual of universal state quantification has a state as its witness. -/
theorem realizeTransition_ex (φ : Formula P A (n + 1) m) :
    ((all (φ.imp .bot)).imp .bot).RealizeTransition M ν μ ↔
      ∃ s : S, φ.RealizeTransition M (Fin.cons s ν) μ := by
  rw [realizeTransition_neg, RealizeTransition]
  simp only [realizeTransition_neg, not_forall_not]

/-- The dual of universal set quantification allows any subset of states as a witness. -/
theorem realizeTransition_exSet (φ : Formula P A n (m + 1)) :
    ((allSet (φ.imp .bot)).imp .bot).RealizeTransition M ν μ ↔
      ∃ U : Set S, φ.RealizeTransition M ν (Fin.cons U μ) := by
  rw [realizeTransition_neg, RealizeTransition]
  simp only [realizeTransition_neg, not_forall_not]

end Cslib.Logic.GraphMSO.Formula
