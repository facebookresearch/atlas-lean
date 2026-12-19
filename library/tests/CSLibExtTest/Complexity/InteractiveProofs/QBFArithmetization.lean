/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.InteractiveProofs.QBFArithmetization
public import Mathlib.Data.ZMod.Defs

@[expose] public section

namespace CSLibExtTest.Complexity.InteractiveProofs.QBFArithmetization

open Cslib.Complexity.QBFArithmetization

/-- The sequence for `∃ x₀ ∀ x₁` is `∃₀ L₀ ∀₁ L₀ L₁`. -/
example : shamirOps [(true, 0), (false, 1)] =
    [.ex 0, .lin 0, .all 1, .lin 0, .lin 1] := rfl

/-- Two quantifiers give `2 * (2 + 3) / 2 = 5` operators. -/
example : (shamirOps [(true, 0), (false, 1)]).length = 5 := rfl

open Classical in
/-- Correctness at the all-false point, specialised to `ZMod 7`. -/
example (Q : List (Bool × ℕ)) (φ : Cslib.Logic.LegacyPL.CNF) :
    applyOps (shamirOps Q) (cnfPoly φ) (boolPoint (fun _ => false) : ℕ → ZMod 7) =
      if MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete.EvalQBF Q φ (fun _ => false)
      then 1 else 0 :=
  applyOps_shamirOps_boolPoint Q φ _

/-- The clause `x₀ ∨ ¬x₁` has degree at most two in `x₀`. -/
example : DegreeLE (clausePoly [(0, true), (1, false)] : (ℕ → ZMod 7) → ZMod 7) 0 2 :=
  degreeLE_clausePoly _ 0

/-- Degree bound for the prefix `∃ x₀ ∀ x₁`, whose variables are distinct. -/
example (φ : Cslib.Logic.LegacyPL.CNF) (i : ℕ)
    (hi : i < (shamirOps [(true, 0), (false, 1)]).length) :
    DegreeLE (stage (shamirOps [(true, 0), (false, 1)]) (cnfPoly φ : (ℕ → ZMod 7) → ZMod 7)
      (i + 1)) (shamirOps [(true, 0), (false, 1)])[i].var (max 2 (numLits φ)) :=
  degreeLE_shamirOps_stage (by decide) φ i hi

/-! Concrete values in `ZMod 7`, at the point sending every variable to `3`. -/

/-- `∃ x₀, x₀`: the operators `∃₀ L₀` turn `x₀` into the constant `1`. -/
example : applyOps (shamirOps [(true, 0)]) (cnfPoly [[(0, true)]])
    (fun _ => (3 : ZMod 7)) = 1 := by
  decide

/-- `∀ x₀, x₀ ∨ x₁` with `x₁` free: the formula is `3 - 2 x₀` at `x₁ = 3`, so `∀₀ L₀` gives
`1 * 3 = 3` (an existential operator would give `1`, a sum `4`). -/
example : applyOps (shamirOps [(false, 0)]) (cnfPoly [[(0, true), (1, true)]])
    (fun _ => (3 : ZMod 7)) = 3 := by
  decide

/-- `x₀ ∧ x₀` arithmetizes to `x₀ ^ 2`, which is `9 = 2` at `x₀ = 3`. -/
example : cnfPoly [[(0, true)], [(0, true)]] (fun _ => (3 : ZMod 7)) = 2 := by
  decide

/-- Linearizing `x₀ ^ 2` in `x₀` gives `x₀`, which is `3` at `x₀ = 3`, not `2`. -/
example : applyOps (linBlock [0]) (cnfPoly [[(0, true)], [(0, true)]])
    (fun _ => (3 : ZMod 7)) = 3 := by
  decide

/-- `∀ x₀ ∃ x₁, (x₀ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁)` is true, so its five operators give `1`. -/
example : applyOps (shamirOps [(false, 0), (true, 1)])
    (cnfPoly [[(0, true), (1, true)], [(0, false), (1, false)]]) (fun _ => (3 : ZMod 7)) = 1 := by
  decide

/-- `∃ x₁ ∀ x₀, (x₀ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁)` is false, so its five operators give `0`. -/
example : applyOps (shamirOps [(true, 1), (false, 0)])
    (cnfPoly [[(0, true), (1, true)], [(0, false), (1, false)]]) (fun _ => (3 : ZMod 7)) = 0 := by
  decide

end CSLibExtTest.Complexity.InteractiveProofs.QBFArithmetization
