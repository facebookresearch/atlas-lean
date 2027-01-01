/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.TQBF.PSPACEHard

/-! Tests for the PSPACE-hardness reduction to TQBF. -/

namespace Cslib.Complexity.TQBF.HardnessTests

open Cslib.Complexity.TQBF Cslib.Complexity.TQBF.Reach Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete

/-- `∀ v₀ ∃ v₁, v₀ ↔ v₁` holds. -/
example : EvalQBF [(false, 0), (true, 1)] [[(0, true), (1, false)], [(0, false), (1, true)]]
    (fun _ => false) := by
  simp only [evalQBF_cons_false, evalQBF_cons_true, evalQBF_nil, CNF.satisfies_cons,
    CNF.satisfies_nil, CNFClause.satisfies_cons, CNFClause.satisfies_nil,
    CNFLiteral.satisfies_def, Function.update_apply]
  decide

/-- `∃ v₁ ∀ v₀, v₀ ↔ v₁` fails. -/
example : ¬ EvalQBF [(true, 1), (false, 0)] [[(0, true), (1, false)], [(0, false), (1, true)]]
    (fun _ => false) := by
  simp only [evalQBF_cons_false, evalQBF_cons_true, evalQBF_nil, CNF.satisfies_cons,
    CNF.satisfies_nil, CNFClause.satisfies_cons, CNFClause.satisfies_nil,
    CNFLiteral.satisfies_def, Function.update_apply]
  decide

/-- The Tseitin clauses of an AND gate force the gate's value. -/
example : CNF.Satisfies (fun v => decide (v ≠ 2)) (defClauses 3 (true, [(0, true), (2, true)])) ↔
    false = true := by
  rw [satisfies_defClauses]
  decide

/-- The multiplexer clauses read the first input when the selector is true. -/
example (σ : ℕ → Bool) (h : σ 1 = true) :
    CNF.Satisfies σ (muxClauses 0 1 2 3) ↔ σ 0 = σ 2 := by
  rw [satisfies_muxClauses, h]
  rfl

/-- With one bit per block, one level and no auxiliary variables, the prefix quantifies
`X₀ Y₀ M` existentially, `s` universally and `Z W'` existentially, in variable order. -/
example : qPrefix 1 1 0 =
    [(true, 0), (true, 1), (true, 2), (false, 3), (true, 4), (true, 5)] := by
  decide

/-- The prefix always quantifies the variables `0, …, numVars - 1` in order. -/
example : (qPrefix 2 3 4).map Prod.snd = List.range (numVars 2 3 4) := map_snd_qPrefix 2 3 4

/-- The reduction is correct for every PSPACE problem. -/
example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hL : L ∈ Cslib.Complexity.Classes.PSPACE) :
    ∃ (k : ℕ) (c : Cslib.Turing.MultiTapeTM.Code k) (b : Machine.Bounds),
      ∀ x, L x = tqbfDec (Machine.reduce c b x) :=
  exists_reduce_eq L hL

/-- PSPACE-hardness of TQBF follows from polynomial time of the reductions. -/
example (h : ReducePolyTime) (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hL : L ∈ Cslib.Complexity.Classes.PSPACE) : Cslib.CookLevin.PolyManyOneRed L tqbfDec :=
  polyManyOneRed_tqbfDec_of_reducePolyTime h L hL

/-- TQBF is PSPACE-hard. -/
example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hL : L ∈ Cslib.Complexity.Classes.PSPACE) : Cslib.CookLevin.PolyManyOneRed L tqbfDec :=
  polyManyOneRed_tqbfDec L hL

/-- The reductions are polynomial-time computable. -/
example : ReducePolyTime := reducePolyTime

/-- The symbol test reads the input at the shifted head position. -/
example : Machine.Explicit.symIs [true, false] 2 (some false) = true := by decide

/-- The input head moves right up to position $n + 1$. -/
example : Cslib.Turing.MultiTapeTM.Code.Config.moveInput 3 4 2 = 4 := by decide

/-- Maps over lists are polynomial-time. -/
example : MetaMathlibExt.ComplexityTheory.IsPolyTime (fun l : List ℕ => l.map (· + 1)) := by
  fun_prop

end Cslib.Complexity.TQBF.HardnessTests
