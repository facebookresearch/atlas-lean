/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.ThreeValuedParaconsistentProperties

/-! # Tests for the three-valued paraconsistent logics Pac, LP, J3 and LFI1 -/

namespace Cslib.Logic.ThreeValuedParaconsistent

open NMatrix

private abbrev F := Formula PacSymbol ℕ

private abbrev neg (a : F) : F := .func .neg ![a]
private abbrev disj (a b : F) : F := .func .disj ![a, b]
private abbrev imp (a b : F) : F := .func .imp ![a, b]

-- The three rows of negation and of the added connectives, at `0`, `½`, `1`.
example : (fun a => pacTable .neg ![a]) = ![2, 1, 0] := by decide
example : (fun a => j3Table .strongNeg ![a]) = ![2, 0, 0] := by decide
example : (fun a => lfi1Table .circ ![a]) = ![2, 0, 2] := by decide

-- Implication: rows are the values of the antecedent, columns those of the consequent.
example : (fun a b => pacTable .imp ![a, b]) = ![![2, 2, 2], ![0, 1, 2], ![0, 1, 2]] := by decide

-- Excluded middle and modus ponens hold in Pac.
example (a : F) : pac.Entails ∅ (disj a (neg a)) := by
  refine ofFunctions_entails_iff.mpr fun x _ => ?_
  change max (eval pacTable x a) (eval pacTable x a).rev ∈ ({1, 2} : Set (Fin 3))
  generalize eval pacTable x a = v
  revert v
  decide

example (a b : F) : pac.Entails {a, imp a b} b := by
  refine ofFunctions_entails_iff.mpr fun x h => ?_
  have h₁ := h a (.inl rfl)
  have h₂ : (if eval pacTable x a = 0 then 2 else eval pacTable x b) ∈ ({1, 2} : Set (Fin 3)) :=
    h _ (.inr rfl)
  revert h₁ h₂
  generalize eval pacTable x a = v
  generalize eval pacTable x b = w
  revert v w
  decide

-- The formula `p → (¬p → q)` is a classical tautology but is not valid in Pac.
example : classical.Entails ∅ (imp (.var 0) (imp (neg (.var 0)) (.var 1) : F)) := by
  refine ofFunctions_entails_iff.mpr fun x _ => ?_
  change (!x 0 || (!(!x 0) || x 1)) = true
  cases x 0 <;> rfl

example : ¬ pac.Entails ∅ (imp (.var 0) (imp (neg (.var 0)) (.var 1) : F)) := fun h =>
  absurd (ofFunctions_entails_iff.mp h (fun n => if n = 0 then 1 else 0) (by simp)) (by decide)

-- Peirce's law, a classical tautology without negation, is valid in Pac.
example (a b : F) : pac.Entails ∅ (imp (imp (imp a b) a) a) := by
  refine ofFunctions_entails_iff.mpr fun x _ => ?_
  change (if (if (if eval pacTable x a = 0 then 2 else eval pacTable x b) = 0 then 2 else
    eval pacTable x a) = 0 then 2 else eval pacTable x a) ∈ ({1, 2} : Set (Fin 3))
  generalize eval pacTable x a = v
  generalize eval pacTable x b = w
  revert v w
  decide

-- Disjunctive syllogism fails for distinct letters, but not when the two letters coincide.
example : ¬ pac.Entails {.var 0, disj (neg (.var 0)) (.var 1)} (.var 1 : F) :=
  pac_not_disjunctiveSyllogism (by decide)

example : pac.Entails {.var 0, disj (neg (.var 0)) (.var 0)} (.var 0 : F) :=
  fun _ _ h => h _ (.inl rfl)

-- The strong negation of J3 is explosive, unlike `¬`.
example (a b : Formula J3Symbol ℕ) : j3.Entails {a, .func .strongNeg ![a]} b := by
  refine ofFunctions_entails_iff.mpr fun x h => ?_
  have h₁ := h a (.inl rfl)
  have h₂ : (if eval j3Table x a = 0 then 2 else 0) ∈ ({1, 2} : Set (Fin 3)) := h _ (.inr rfl)
  refine absurd h₂ ?_
  revert h₁
  generalize eval j3Table x a = v
  revert v
  decide

end Cslib.Logic.ThreeValuedParaconsistent
