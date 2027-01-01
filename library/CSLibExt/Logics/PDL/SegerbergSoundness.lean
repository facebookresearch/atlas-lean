/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.Hoare
public import CSLibExt.Logics.PDL.Segerberg

/-!
# Soundness of Segerberg's calculus for PDL

Every formula derivable in Segerberg's calculus for propositional dynamic logic holds at every
world of every PDL model.

## Main results

* `Cslib.PDL.SegerbergDerivable.sound`: soundness of the calculus.
-/

public section

namespace Cslib.PDL

variable {World Atom Label : Type*} (M : Model World Atom Label)

-- The encoded conjunction holds exactly when both conjuncts hold.
private theorem sat_conj {φ ψ : Formula Atom Label} {w : World} :
    Sat M (.conj φ ψ) w ↔ Sat M φ w ∧ Sat M ψ w := by
  simp only [Formula.conj, Sat]
  tauto

-- The encoded biconditional holds exactly when both sides have the same truth value.
private theorem sat_biimp {φ ψ : Formula Atom Label} {w : World} :
    Sat M (.biimp φ ψ) w ↔ (Sat M φ w ↔ Sat M ψ w) := by
  rw [Formula.biimp, sat_conj]
  simp only [Sat]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

-- A substitution instance holds exactly when the propositional formula is true under the truth
-- values of the substituted formulas.
private theorem sat_ofPropositional {Var : Type*} (σ : Var → Formula Atom Label) (w : World)
    (A : Logic.PL.Proposition Var) :
    Sat M (.ofPropositional σ A) w ↔ A.heytingEval (fun x ↦ Sat M (σ x) w) := by
  induction A with
  | atom x => rfl
  | falsum => simp [Formula.ofPropositional, Sat, Logic.PL.Proposition.heytingEval]
  | and A B ihA ihB =>
    rw [Formula.ofPropositional, sat_conj, ihA, ihB]
    rfl
  | or A B ihA ihB =>
    simp only [Formula.ofPropositional, Sat, Logic.PL.Proposition.heytingEval, ihA, ihB]
    change (_ → False) → _ ↔ _ ∨ _
    tauto
  | imp A B ihA ihB =>
    simp only [Formula.ofPropositional, Sat, Logic.PL.Proposition.heytingEval, ihA, ihB]
    rfl

/-- **Soundness of the Segerberg system for PDL.** Let $\varphi$ be a formula of propositional
dynamic logic that is derivable in Segerberg's calculus (`Cslib.PDL.SegerbergDerivable`), the
least set of formulas that contains every substitution instance of a classical propositional
tautology and the axiom schemas for boxes, choice, sequential composition, tests and iteration,
and that is closed under modus ponens and generalization. Then $\varphi$ holds at every world $w$
of every PDL model $M$ (`Cslib.PDL.Sat`). In a PDL model each atomic action denotes an
accessibility relation on worlds, program iteration denotes the reflexive-transitive closure of
the relation of the iterated program, and a test $\psi?$ relates a world to itself exactly when
$\psi$ holds at that world.

Source: as stated on the repository page
`graph/roadmap/Logic/modal-logic/propositional-dynamic-logic/segerberg-soundness.md`, which
credits, without naming an author, Cornell CS 6861, Handout B, *Propositional Dynamic Logic*,
April 6, 2024 (§1.2, pp. 2–3, and §2, p. 5) (not read; unverified), and [D. Harel, D. Kozen and
J. Tiuryn, *Dynamic Logic* (§5.6 and the soundness references alongside the axiom and rule list,
p. 203)][harel2000dynamic] (not read; unverified). -/
theorem SegerbergDerivable.sound {φ : Formula Atom Label} (h : SegerbergDerivable φ)
    (M : Model World Atom Label) (w : World) : Sat M φ w := by
  induction h generalizing w with
  | tautology A σ hA => exact (sat_ofPropositional M σ w A).mpr (hA _)
  | boxImp α φ ψ =>
    intro himp hφ v hv
    exact himp v hv (hφ v hv)
  | boxConj α φ ψ =>
    rw [sat_biimp, sat_conj]
    constructor
    · intro hc
      exact ⟨fun v hv ↦ ((sat_conj M).mp (hc v hv)).1,
        fun v hv ↦ ((sat_conj M).mp (hc v hv)).2⟩
    · rintro ⟨h1, h2⟩ v hv
      exact (sat_conj M).mpr ⟨h1 v hv, h2 v hv⟩
  | boxChoice α β φ =>
    rw [sat_biimp, sat_conj]
    exact sat_box_choice M
  | boxSeq α β φ =>
    rw [sat_biimp]
    exact sat_box_seq M
  | boxTest ψ φ =>
    rw [sat_biimp]
    exact sat_box_test M
  | starUnfold α φ =>
    rw [sat_biimp, sat_conj]
    exact sat_box_star_unfold M
  | starInduction α φ =>
    intro hc
    obtain ⟨h0, hstep⟩ := (sat_conj M).mp hc
    exact sat_box_star_induction hstep h0
  | mp _ _ ihφ ihimp => exact ihimp w (ihφ w)
  | gen α _ ih =>
    intro v _
    exact ih v

end Cslib.PDL
