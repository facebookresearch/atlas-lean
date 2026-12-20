/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.Synchronous.ConstructiveCircuits

/-!
# Tests for constructive circuits

The latch `X = I or X`: with `I = 1` it is constructive, by a derivation, by rewriting and by
least fixed points, and `X` rewrites to `1` and gets `1` in the least fixed point; with `I = 0`
it is not deterministic, not constructive and not constructive by least fixed points. The acyclic
circuit `X = not I`, `Y = X or I` is constructive and logically correct for both input values,
with `Y = 1` in its solution; with `I = 0` its derived values `X = Y = 1` form a solution, and `Y`
rewrites to `1`. The abbreviation `and` evaluates to the conjunction. The parallel or and the
negation of Scott Booleans on `⊥`.
-/

namespace Cslib.Languages.Synchronous.Tests

open Cslib.Languages.Synchronous Circuit OmegaCompletePartialOrder

/-! ### The latch `X = I or X` -/

/-- The latch `X = I or X`, with one input and one variable. -/
private def latch : Circuit Unit Unit := fun _ => .or (.input ()) (.var ())

/-- With `I = 1` the latch is constructive. -/
private theorem latch_isConstructive_true : latch.IsConstructive fun _ => true :=
  (isConstructive_iff _ _).mpr fun _ => ⟨true, .var (.or_left (.input ()))⟩

example : latch.IsConstructiveByRewriting fun _ => true :=
  (isConstructive_iff_isConstructiveByRewriting _ _).mp latch_isConstructive_true

example : latch.IsConstructiveByLfp fun _ => true :=
  (isConstructive_iff_isConstructiveByLfp _ _).mp latch_isConstructive_true

example : latch.IsLogicallyCorrect fun _ => true :=
  isLogicallyCorrect_of_isConstructive latch_isConstructive_true

/-- With `I = 1`, `X` rewrites to the constant `1`. -/
example : Relation.ReflTransGen (latch.RewriteStep fun _ => true) (.var ()) (.const true) :=
  derives_var_iff_reflTransGen.mp (.var (.or_left (.input ())))

/-- With `I = 1`, the least fixed point gives `X` the value `1`. -/
example : true ∈ ContinuousHom.lfp (latch.scottStep fun _ => true) () :=
  derives_var_iff_mem_lfp.mp (.var (.or_left (.input ())))

/-- With `I = 0` the latch is not deterministic. -/
private theorem latch_not_isDeterministic_false : ¬latch.IsDeterministic fun _ => false := by
  intro h
  have h' := congrFun ((isDeterministic_iff _ _).mp h (fun _ => false) (fun _ => true)
    ((isSolution_iff _ _ _).mpr fun _ => by simp [latch])
    ((isSolution_iff _ _ _).mpr fun _ => by simp [latch])) ()
  exact absurd h' (by decide)

example : ¬latch.IsConstructive fun _ => false := fun h =>
  latch_not_isDeterministic_false
    ((isLogicallyCorrect_iff _ _).mp (isLogicallyCorrect_of_isConstructive h)).2

example : ¬latch.IsConstructiveByLfp fun _ => false := fun h =>
  latch_not_isDeterministic_false ((isLogicallyCorrect_iff _ _).mp
    (isLogicallyCorrect_of_isConstructive ((isConstructive_iff_isConstructiveByLfp _ _).mpr h))).2

/-! ### An acyclic circuit -/

/-- The acyclic circuit `X = not I`, `Y = X or I`, with variables `X` (`0`) and `Y` (`1`). -/
private def chain : Circuit Unit (Fin 2) := ![.not (.input ()), .or (.var 0) (.input ())]

/-- The acyclic circuit is constructive for both values of its input. -/
private theorem chain_isConstructive (b : Bool) : chain.IsConstructive fun _ => b := by
  have hX : chain.Derives (fun _ => b) (.var 0) (!b) := .var (.not (.input ()))
  refine (isConstructive_iff _ _).mpr fun x => ?_
  match x with
  | 0 => exact ⟨!b, hX⟩
  | 1 =>
    cases b
    · exact ⟨true, .var (.or_left hX)⟩
    · exact ⟨true, .var (.or_right (.input ()))⟩

example (b : Bool) : chain.IsLogicallyCorrect fun _ => b :=
  isLogicallyCorrect_of_isConstructive (chain_isConstructive b)

/-- In the solution of the acyclic circuit, `Y = 1` whatever the input. -/
example (b : Bool) (σ : Fin 2 → Bool) (hσ : chain.IsSolution (fun _ => b) σ) : σ 1 = true := by
  have h₀ : σ 0 = !b := by simpa [chain] using (isSolution_iff _ _ _).mp hσ 0
  have h₁ : σ 1 = (σ 0 || b) := by simpa [chain] using (isSolution_iff _ _ _).mp hσ 1
  rw [h₁, h₀]
  cases b <;> rfl

/-- With `I = 0` the derived values `X = 1` and `Y = 1` form a solution. -/
example : chain.IsSolution (fun _ => false) ![true, true] :=
  (isSolution_iff_of_isConstructive (chain_isConstructive false) _).mpr fun x =>
    match x with
    | 0 => .var (.not (.input ()))
    | 1 => .var (.or_left (.var (.not (.input ()))))

/-- With `I = 0`, `Y` rewrites to `1`. -/
example : Relation.ReflTransGen (chain.RewriteStep fun _ => false) (.var 1) (.const true) := by
  refine .head (.var 1) ?_
  rw [show (chain 1).toTerm = .or (.var 0) (.input ()) by simp [chain]]
  refine .head (.or_congr_left (.var 0)) ?_
  rw [show (chain 0).toTerm = .not (.input ()) by simp [chain]]
  exact .head (.or_congr_left (.not_congr (.input ()))) <| .head (.or_congr_left .not_false) <|
    .single (.or_true_left _)

/-! ### The abbreviation `and` -/

/-- `e and e'` evaluates to the conjunction of the values of `e` and `e'`. -/
example {ι ν : Type*} (e e' : CircuitExpr ι ν) (I : ι → Bool) (σ : ν → Bool) :
    (CircuitExpr.and e e').eval I σ = (e.eval I σ && e'.eval I σ) := by
  simp

/-! ### Scott Booleans -/

/-- The parallel or is `1` when one argument is `1` and the other is `⊥`, in either order. -/
example : scottOr Part.none (Part.some true) = Part.some true ∧
    scottOr (Part.some true) Part.none = Part.some true :=
  ⟨scottOr_true_right _, scottOr_true_left _⟩

/-- The parallel or is `⊥` on the pairs `(0, ⊥)` and `(⊥, 0)`. -/
example : scottOr (Part.some false) Part.none = Part.none ∧
    scottOr Part.none (Part.some false) = Part.none :=
  ⟨scottOr_false_none, scottOr_none_false⟩

/-- Negation keeps `⊥`. -/
example : scottNot Part.none = Part.none := scottNot_none

end Cslib.Languages.Synchronous.Tests
