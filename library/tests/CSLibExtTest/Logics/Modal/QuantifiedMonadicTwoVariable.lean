/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.Undecidable
import CSLibExt.Logics.Modal.QuantifiedMonadicTwoVariable

/-! Tests for the two-variable language with a single monadic predicate letter: its translation
into the quantified modal language, its coding, and undecidability in it. -/

namespace Cslib.Modal.Quantified

open Cslib.Decidability Internal Internal.MonadicTwoVariableFormula
open Nat.Partrec (Code)

/-! ### Translation -/

-- The atomic formula `P(x_i)` of the quantified modal language.
private abbrev P {n : ℕ} (i : Fin n) : Formula n := .atom (arity := 1) 0 fun _ => i

-- The two open atomic formulas are `P(x_0)` and `P(x_1)`.
example : (atom 0).toFormula id = P 0 := rfl
example : (atom 1).toFormula id = P 1 := rfl

-- `∀ x, ∀ y, (P(x) ∧ P(y))`: the newest bound variable is `0`.
example : (all 0 (all 1 (conj (atom 0) (atom 1)))).toFormula id =
    .all (.all (.conj (P 1) (P 0))) := rfl

-- `∀ x, (P(x) ∧ ∀ x, P(x))`: the inner quantifier binds `x` again.
example : (all 0 (conj (atom 0) (all 0 (atom 0)))).toFormula id =
    .all (.conj (P 0) (.all (P 0))) := rfl

-- `∀ x, ∀ y, ∀ x, (P(x) ∧ P(y))`: the outer `x` is hidden and `y` keeps its meaning.
example : (all 0 (all 1 (all 0 (conj (atom 0) (atom 1))))).toFormula id =
    .all (.all (.all (.conj (P 0) (P 1)))) := rfl

-- `∀ x, P(y)`: the variable that is not bound stays free.
example : (all 0 (atom 1)).toFormula id = .all (P 2) := rfl

-- `→`, `∨`, `◇` and `∃` are abbreviations of the quantified modal language.
example (φ ψ : MonadicTwoVariableFormula) :
    (neg (conj φ (neg ψ))).toFormula id = (φ.toFormula id).imp (ψ.toFormula id) := rfl
example (φ ψ : MonadicTwoVariableFormula) :
    (neg (conj (neg φ) (neg ψ))).toFormula id = (φ.toFormula id).disj (ψ.toFormula id) := rfl
example (φ : MonadicTwoVariableFormula) :
    (neg (box (neg φ))).toFormula id = (φ.toFormula id).dia := rfl
example (v : Fin 2) (φ : MonadicTwoVariableFormula) :
    (neg (all v (neg φ))).toFormula id =
      Formula.ex (φ.toFormula (Function.update Fin.succ v 0)) := rfl

-- Giving the new variable the value `a` changes the value of `v` to `a` and no other value.
private theorem cases_comp_update {D : Type*} {n : ℕ} (g : Fin n → D) (ρ : Fin 2 → Fin n)
    (v : Fin 2) (a : D) :
    (Fin.cases a g : Fin (n + 1) → D) ∘ Function.update (Fin.succ ∘ ρ) v 0 =
      Function.update (g ∘ ρ) v a :=
  Function.comp_update _ _ _ _

-- The truth of a translated formula depends only on the values of `x` and `y`.
private theorem satisfies_toFormula {World Individual : Type*}
    (M : PredicateModel World Individual) (φ : MonadicTwoVariableFormula) (w : World) {n : ℕ}
    (ρ : Fin 2 → Fin n) (g : Fin n → M.frame.At w) :
    M.Satisfies w (φ.toFormula ρ) g ↔ M.Satisfies w (φ.toFormula id) (g ∘ ρ) := by
  induction φ generalizing w n with
  | atom v => rfl
  | conj φ ψ hφ hψ => exact and_congr (hφ w ρ g) (hψ w ρ g)
  | neg φ hφ => exact not_congr (hφ w ρ g)
  | box φ hφ => exact forall_congr' fun z => forall_congr' fun h => hφ z ρ (M.frame.transport h ∘ g)
  | all v φ hφ =>
    refine forall_congr' fun a => ?_
    rw [hφ, cases_comp_update, hφ w (Function.update (Fin.succ ∘ id) v 0), cases_comp_update]
    rfl

-- `∀ v` ranges over the domain of the world and changes only the value of `v`, also when `v` was
-- bound before.
example {World Individual : Type*} (M : PredicateModel World Individual) (w : World) (v : Fin 2)
    (φ : MonadicTwoVariableFormula) (g : Fin 2 → M.frame.At w) :
    M.Satisfies w ((all v φ).toFormula id) g ↔
      ∀ a, M.Satisfies w (φ.toFormula id) (Function.update g v a) := by
  refine forall_congr' fun a => ?_
  rw [satisfies_toFormula, cases_comp_update]
  rfl

/-! ### Coding -/

example (φ : MonadicTwoVariableFormula) : Encodable.encode φ = φ.code := rfl
example (n : ℕ) : Encodable.decode n = some (ofCode n) := rfl

-- `P(x) ∧ P(y)` has code `7`, and `7` gives it back.
example : (conj (atom 0) (atom 1)).code = 7 := by decide
example : ofCode 7 = conj (atom 0) (atom 1) :=
  Denumerable.ofNat_encode (conj (atom 0) (atom 1))

-- Every natural number is the code of a formula.
example : Function.Surjective fun φ : MonadicTwoVariableFormula => φ.code :=
  fun n => ⟨ofCode n, Denumerable.encode_ofNat (α := MonadicTwoVariableFormula) n⟩

-- `∀ x, P(x)` and `∀ y, P(y)` are two formulas with the same translation.
example : (all 0 (atom 0)).code ≠ (all 1 (atom 1)).code := by decide
example : (all 0 (atom 0)).toFormula id = (all 1 (atom 1)).toFormula id := rfl

/-! ### Undecidability -/

-- The definition for the logics of the library.
example (Λ : Set (Cslib.Modal.Formula ℕ)) :
    MonadicTwoVariableUndecidable (Derivable.{0} Λ) ↔
      ¬ TM2Decidable fun φ : MonadicTwoVariableFormula => Derivable.{0} Λ (φ.toFormula id) :=
  Iff.rfl

-- The set of all formulas and the empty set are not undecidable in the language.
example : ¬ MonadicTwoVariableUndecidable fun _ => True :=
  not_not.2 (tm2Decidable_iff_computablePred.2
    ⟨fun _ => .isTrue trivial, (Computable.const true).of_eq fun _ => rfl⟩)
example : ¬ MonadicTwoVariableUndecidable fun _ => False :=
  not_not.2 (tm2Decidable_iff_computablePred.2
    ⟨fun _ => .isFalse id, (Computable.const false).of_eq fun _ => rfl⟩)

-- The formula `P(x)` with `n` negations before it.
private def negations : ℕ → MonadicTwoVariableFormula
  | 0 => atom 0
  | n + 1 => neg (negations n)

private theorem primrec_negations : Primrec negations :=
  (Primrec.nat_rec₁ (atom 0) (primrec_constructors.2.2.1.comp₂ Primrec₂.right)).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg neg ih

-- The number of negations before a formula.
private def depth : {n : ℕ} → Formula n → ℕ
  | _, .neg p => depth p + 1
  | _, _ => 0

private theorem depth_negations (n : ℕ) : depth ((negations n).toFormula id) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

-- Some set of formulas is undecidable in the language: the negations before a formula count up to
-- the code of a program, and the formula belongs to the set when that program halts on `0`.
example : MonadicTwoVariableUndecidable fun p =>
    ((Denumerable.ofNat Code (depth p)).eval 0).Dom := by
  intro h
  refine not_tm2Decidable_halting 0 (tm2Decidable_of_manyOneReducible
    ⟨fun c => negations (Encodable.encode c), primrec_negations.to_comp.comp Computable.encode,
      fun c => ?_⟩ h)
  change (c.eval 0).Dom ↔ ((Denumerable.ofNat Code
    (depth ((negations (Encodable.encode c)).toFormula id))).eval 0).Dom
  rw [depth_negations, Denumerable.ofNat_encode]

end Cslib.Modal.Quantified
