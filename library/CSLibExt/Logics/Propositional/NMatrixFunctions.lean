/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.NMatrix

/-!
# Logical matrices given by truth functions

A family of functions on the truth values, one for each connective, gives a deterministic
`NMatrix`. Its valuations are the evaluations of formulas at assignments of values to the
variables, so consequence can be checked on assignments. Renaming connectives without changing
the functions they denote preserves consequence in both directions; this is the usual reason why
a matrix with additional connectives is a conservative extension.
-/

@[expose] public section

namespace Cslib.Logic

open FirstOrder

namespace NMatrix

universe u v w

variable {S T : ℕ → Type u} {V : Type v} {α : Type w}

/-- The deterministic matrix with designated values `D` whose connectives are the functions `op`:
the only possible output of a connective `s` on a tuple `xs` is `op s xs`. -/
def ofFunctions [hV : Nonempty V] (D : Set V) (op : ∀ {n : ℕ}, S n → (Fin n → V) → V) :
    NMatrix S V where
  values_nonempty := hV
  designated := D
  outputs s xs := {op s xs}
  outputs_nonempty _ _ := Set.singleton_nonempty _

/-- The value of a formula when each connective `s` is the function `op s` and the variables have
the values `x`. -/
def eval (op : ∀ {n : ℕ}, S n → (Fin n → V) → V) (x : α → V) : Formula S α → V
  | .var i => x i
  | .func s xs => op s fun i => eval op x (xs i)

/-- The matrix of a family of functions is deterministic. -/
theorem ofFunctions_deterministic [Nonempty V] (D : Set V)
    (op : ∀ {n : ℕ}, S n → (Fin n → V) → V) : (ofFunctions D op).Deterministic :=
  fun s xs => ⟨op s xs, rfl⟩

theorem ofFunctions_isValuation_eval [Nonempty V] (D : Set V)
    (op : ∀ {n : ℕ}, S n → (Fin n → V) → V) (x : α → V) :
    (ofFunctions D op).IsValuation (eval op x) := fun _ _ => rfl

/-- In the matrix of a family of functions, `q` follows from `Γ` exactly when every assignment of
values to the variables that designates all members of `Γ` designates `q`. -/
theorem ofFunctions_entails_iff [Nonempty V] {D : Set V}
    {op : ∀ {n : ℕ}, S n → (Fin n → V) → V} {Γ : Set (Formula S α)} {q : Formula S α} :
    (ofFunctions D op).Entails Γ q ↔
      ∀ x : α → V, (∀ p ∈ Γ, eval op x p ∈ D) → eval op x q ∈ D := by
  constructor
  · exact fun h x => h _ (ofFunctions_isValuation_eval D op x)
  · intro h f hf
    have he : f = eval op fun i => f (.var i) :=
      Deterministic.valuation_eq (ofFunctions_deterministic D op) hf
        (ofFunctions_isValuation_eval D op _) fun _ => rfl
    rw [he]
    exact h _

/-- The translation of formulas that renames each connective `s` to `g s`, with the same
arguments and variables. -/
abbrev rename (g : ∀ {n : ℕ}, S n → T n) : Formula S α → Formula T α :=
  Language.LHom.onTerm (L := language S) (L' := language T) ⟨fun {_} s => g s, fun {_} r => r⟩

theorem eval_rename (g : ∀ {n : ℕ}, S n → T n) (op : ∀ {n : ℕ}, T n → (Fin n → V) → V)
    (x : α → V) (t : Formula S α) :
    eval op x (rename g t) = eval (fun {_} s => op (g s)) x t := by
  induction t with
  | var => rfl
  | func s xs ih => exact congrArg (op (g s)) (funext ih)

/-- Renaming connectives neither adds nor loses consequences, when each connective of the smaller
signature denotes the same function as its new name. -/
theorem ofFunctions_entails_rename_iff [Nonempty V] {D : Set V} (g : ∀ {n : ℕ}, S n → T n)
    (op : ∀ {n : ℕ}, T n → (Fin n → V) → V) {Γ : Set (Formula S α)} {q : Formula S α} :
    (ofFunctions D op).Entails (rename g '' Γ) (rename g q) ↔
      (ofFunctions D fun {_} s => op (g s)).Entails Γ q := by
  simp [ofFunctions_entails_iff, eval_rename]

end NMatrix

end Cslib.Logic
