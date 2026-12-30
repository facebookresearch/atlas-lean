/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.HeuristicDomination

/-! # Tests for a noninjective, length-preserving distributional reduction -/

namespace CSLibExtTest.HeuristicDomination

open Cslib.Complexity.Distributional Cslib.Turing
open scoped NNReal ENNReal

-- Rewrite the first bit to one without moving the head; preserve the empty word.
private def forceOne : List Bool → List Bool
  | [] => []
  | _ :: rest => true :: rest

private def rewriteHead : SingleTapeTM Bool where
  State := Unit
  q₀ := ()
  tr _ a := (⟨a.map (fun _ => true), none⟩, none)

private noncomputable def machine : SingleTapeTM.PolyTimeComputable forceOne where
  tm := rewriteHead
  timeBound _ := 1
  poly := 1
  bounds _ := by simp
  outputsFunInTime x := by
    refine ⟨1, le_rfl, Relation.RelatesInSteps.single ?_⟩
    cases x <;> rfl

example : ¬ Function.Injective forceOne := fun hinj =>
  (by decide : [false] ≠ [true]) (hinj (show forceOne [false] = forceOne [true] from rfl))

-- The two distinct singleton inputs coalesce. No representative of the fiber is selected.
example (coin : PMF Bool) : (coin.map (fun b => [b])).map forceOne = PMF.pure [true] := by
  rw [PMF.map_comp]
  exact PMF.map_const _ _

private theorem reduction (K : List Bool → Bool) (μ : PMF (List Bool)) :
    IsDominatedReduction forceOne (K ∘ forceOne) K μ (μ.map forceOne) := by
  refine ⟨⟨machine⟩, fun _ => rfl, Polynomial.X, 1, ?_, ?_⟩
  · intro x; cases x <;> simp [forceOne]
  · intro y; simp

-- The identity machine's first-bit answer is wrong at [true], not everywhere correct.
private def target (x : List Bool) : Bool := if x = [true] then false else x.headD false

private theorem target_heuristic (ν : PMF (List Bool)) : HeuristicPolyTime target ν := by
  refine ⟨id, ⟨SingleTapeTM.PolyTimeComputable.id⟩, fun p => ?_⟩
  let w : List Bool := [true]
  unfold weightedError
  rw [tsum_eq_single w]
  · change (if true = false then 0 else ν w * ↑(p.eval (w.length : ℝ≥0))) < ⊤
    exact ENNReal.mul_lt_top (ν.apply_lt_top w) ENNReal.coe_lt_top
  · intro y hy
    simp [target, show y ≠ [true] from hy]

-- The pulled-back heuristic can err on both one-letter inputs, under any source PMF.
example (μ : PMF (List Bool)) : HeuristicPolyTime (target ∘ forceOne) μ :=
  (reduction target μ).heuristicPolyTime (target_heuristic _)

example : target (forceOne [false]) ≠ (forceOne [false]).headD false ∧
    target (forceOne [true]) ≠ (forceOne [true]).headD false := by decide

end CSLibExtTest.HeuristicDomination
