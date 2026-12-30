/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.Intuitionistic.BoxHilbert

/-!
# Tests for the box-only Hilbert system

Diamond-free substitution instances of the propositional theorem $p \to p$ are theorems of
$\mathrm{CK}_\Box$, and necessitation boxes them; the schema $K_\Box$ with modus ponens and
necessitation gives $\Box p \to \Box p$; and $\Diamond p \to \Diamond p$, a theorem of
$\mathrm{CK}$, is not a theorem of $\mathrm{CK}_\Box$ because it is not diamond-free.
-/

namespace Cslib.Modal.Intuitionistic

open Formula Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

/-- The propositional formula $A \to A$ is a theorem of natural deduction. -/
theorem derivableIn_prop_imp_self (A : Proposition ℕ) :
    DerivableIn (ND₁ (∅ : Set (Proposition ℕ))) (Proposition.imp A A) :=
  ⟨Derivation.impI ∅ Derivation.ass⟩

/-- Every instance $\varphi \to \varphi$ with $\varphi$ diamond-free is a theorem of
$\mathrm{CK}_\Box$. -/
theorem boxTheorem_imp_self (φ : Formula ℕ) (hφ : φ.IsDiamondFree) :
    BoxTheorem (imp φ φ) := by
  simpa using BoxTheorem.ipl (fun _ ↦ φ) (fun _ ↦ hφ) (derivableIn_prop_imp_self (.atom 0))

/-- Necessitation boxes the theorem $p_0 \to p_0$. -/
example : BoxTheorem (box (imp (atom 0) (atom 0)) : Formula ℕ) :=
  .nec (boxTheorem_imp_self _ trivial)

/-- The schema $K_\Box$, necessitation and modus ponens give $\Box p_0 \to \Box p_0$. -/
example : BoxTheorem (imp (box (atom 0)) (box (atom 0)) : Formula ℕ) :=
  .mp (.nec (boxTheorem_imp_self (atom 0) trivial)) (.kBox (atom 0) (atom 0) trivial trivial)

/-- A substitution may use boxed letters: $\Box p_1 \to \Box p_1$ is an instance of $p \to p$. -/
example : BoxTheorem (imp (box (atom 1)) (box (atom 1)) : Formula ℕ) :=
  boxTheorem_imp_self _ trivial

/-- In contrast, $\Diamond p_0 \to \Diamond p_0$ is a theorem of $\mathrm{CK}$. -/
example : Derivable ∅ ∅ (imp (dia (atom 0)) (dia (atom 0)) : Formula ℕ) := by
  simpa using Derivable.ipl (E := ∅) (Γ := ∅) (fun _ ↦ dia (atom 0))
    (derivableIn_prop_imp_self (.atom 0))

/-- $\Diamond p_0 \to \Diamond p_0$ is not a theorem of $\mathrm{CK}_\Box$, since it is not
diamond-free. -/
example : ¬BoxTheorem (imp (dia (atom 0)) (dia (atom 0)) : Formula ℕ) :=
  fun h ↦ h.isDiamondFree.1

end Cslib.Modal.Intuitionistic
