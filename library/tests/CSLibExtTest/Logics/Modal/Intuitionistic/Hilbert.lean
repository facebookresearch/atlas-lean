/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.Intuitionistic.Hilbert

/-!
# Tests for Hilbert derivability in CK and its axiom extensions

Substitution instances of the propositional theorems $p \to p$ and $\bot \to p$ are derivable,
and necessitation boxes them in any context; modus ponens uses the context; the schemata
$K_\Box$ and $K_\Diamond$ give $\Box\psi$ and $\Diamond\psi$ from $\Box(\varphi \to \psi)$ and
$\Box\varphi$ or $\Diamond\varphi$; and a member of the extra axioms yields its substitution
instances.
-/

namespace Cslib.Modal.Intuitionistic

open Formula Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

/-- The propositional formula $A \to A$ is a theorem of natural deduction. -/
theorem derivableIn_imp_self (A : Proposition ℕ) :
    DerivableIn (ND₁ (∅ : Set (Proposition ℕ))) (Proposition.imp A A) :=
  ⟨Derivation.impI ∅ Derivation.ass⟩

/-- The propositional formula $\bot \to A$ is a theorem of natural deduction. -/
theorem derivableIn_falsum_imp (A : Proposition ℕ) :
    DerivableIn (ND₁ (∅ : Set (Proposition ℕ))) (Proposition.imp .falsum A) :=
  ⟨Derivation.impI ∅ (Derivation.efq A (Derivation.ass (Finset.mem_insert_self _ _)))⟩

/-- Every instance $\varphi \to \varphi$ of the propositional theorem $p \to p$ is derivable. -/
theorem derivable_imp_self (E Γ : Set (Formula ℕ)) (φ : Formula ℕ) :
    Derivable E Γ (imp φ φ) := by
  simpa using Derivable.ipl (E := E) (Γ := Γ) (fun _ ↦ φ) (derivableIn_imp_self (.atom 0))

/-- Every instance $\bot \to \varphi$ of the propositional theorem $\bot \to p$ is derivable. -/
example (E Γ : Set (Formula ℕ)) (φ : Formula ℕ) : Derivable E Γ (imp bot φ) := by
  simpa using Derivable.ipl (E := E) (Γ := Γ) (fun _ ↦ φ) (derivableIn_falsum_imp (.atom 0))

/-- Necessitation boxes the theorem $\varphi \to \varphi$ in any context. -/
example (E Γ : Set (Formula ℕ)) (φ : Formula ℕ) : Derivable E Γ (box (imp φ φ)) :=
  .nec (derivable_imp_self E ∅ φ)

/-- Modus ponens uses the context: $\{\varphi, \varphi \to \psi\} \vdash_E \psi$. -/
example (E : Set (Formula ℕ)) (φ ψ : Formula ℕ) : Derivable E {φ, imp φ ψ} ψ :=
  .mp (φ := φ) (.hyp (by simp)) (.hyp (by simp))

/-- The schema $K_\Box$ gives $\{\Box(\varphi \to \psi), \Box\varphi\} \vdash_E \Box\psi$. -/
example (E : Set (Formula ℕ)) (φ ψ : Formula ℕ) :
    Derivable E {box (imp φ ψ), box φ} (box ψ) :=
  .mp (.hyp (by simp)) (.mp (.hyp (by simp)) (.kBox φ ψ))

/-- The schema $K_\Diamond$ gives $\{\Box(\varphi \to \psi), \Diamond\varphi\} \vdash_E
\Diamond\psi$. -/
example (E : Set (Formula ℕ)) (φ ψ : Formula ℕ) :
    Derivable E {box (imp φ ψ), dia φ} (dia ψ) :=
  .mp (.hyp (by simp)) (.mp (.hyp (by simp)) (.kDia φ ψ))

/-- With the extra axiom $p_0 \to \Box p_0$, every instance $\psi \to \Box\psi$ is derivable. -/
example (Γ : Set (Formula ℕ)) (ψ : Formula ℕ) :
    Derivable {imp (atom 0) (box (atom 0))} Γ (imp ψ (box ψ)) := by
  simpa using Derivable.extra (Γ := Γ) (fun _ ↦ ψ) (Set.mem_singleton (imp (atom 0) (box (atom 0))))

end Cslib.Modal.Intuitionistic
