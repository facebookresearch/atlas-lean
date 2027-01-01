/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Crypto.Framework.RandomFunctionInversion

/-!
# Tests for inverting a random function

The oracle machine `emitter e` asks one query, the empty word, and then outputs the word that `e`
gives for the first cell of its random tape. With `e = none` it always outputs the empty word, which
every length-preserving function maps to itself, so at length zero it succeeds with probability one.
With `e = id` its output is the first random bit, so different tapes give different outputs. The
query bound holds with equality for the algorithm that asks nothing and outputs a fixed word of
length one.
-/

namespace Cslib.Crypto.FrameworkTests.RandomFunctionInversion

open Cslib.Turing Cslib.Turing.RandomTapeTM Cslib.Crypto.Framework MeasureTheory
open Cslib.Complexity.Classes MetaMathlibExt.BitstringEncoding

-- One transition: look at the random cell, optionally emit a bit, and halt.
private def single (e : Option Bool → Option Bool) : RandomTapeTM 0 1 where
  start := 0
  transition _ _ w := ⟨0, fun _ => (none, 0), e (w 0), none⟩
  readOnly _ _ _ := rfl

private theorem halted_single (e x r) : ((single e).run x r 1).Halted := by
  rw [run_eq_iterate]; rfl

private theorem isPPT_single (e) : (single e).IsPPT :=
  ⟨1, fun x r => by simpa using halted_single e x r⟩

private theorem outcome_single (e) (x : List Bool) (r : ℤ → Bool) :
    (single e).outcome x r = some (1, (e (some (r 0))).toList) := by
  have h : ∃ t, ((single e).run x r t).Halted := ⟨1, halted_single e x r⟩
  have ht : Nat.find h = 1 := by
    refine (Nat.find_eq_iff h).mpr ⟨halted_single e x r, fun t hlt => ?_⟩
    rw [show t = 0 by omega, run_eq_iterate]
    exact Option.some_ne_none _
  rw [outcome, dite_eq_left h, ht, run_eq_iterate]
  simp [single, Cslib.Turing.MultiTapeTM.stepWith, _root_.Turing.Cfg.workTapeSymbols, loadTape]

private noncomputable def emitter (e : Option Bool → Option Bool) : PPTOracleMachine where
  queryTapes := 0
  queryStates := 1
  queryMachine := single fun _ => none
  isPPT_queryMachine := isPPT_single _
  outputTapes := 0
  outputStates := 1
  outputMachine := single e
  isPPT_outputMachine := isPPT_single _
  queryCount := 1
  queryLength := 0

private theorem run_emitter (e H x r) : (emitter e).run H x r = (e (some (r 0))).toList := by
  simp [PPTOracleMachine.run, emitter, evalOracle, outcome_single]

-- The value of a length-preserving function has the length of its argument.
example (f : LengthPreservingFunction) (x : List Bool) : (applyWord f x).length = x.length := by
  simp [applyWord]

-- Two random tapes can give two outputs on the same input with the same oracle.
example (H : List Bool → List Bool) (x : List Bool) :
    (emitter id).run H x (fun _ => true) ≠ (emitter id).run H x (fun _ => false) := by
  simp [run_emitter]

-- At length zero the empty output inverts every function, so a polynomial in the theorem has
-- value at least one at zero.
example (f : LengthPreservingFunction) : inversionProb (emitter fun _ => none) f 0 = 1 := by
  simp [inversionProb, run_emitter, applyWord]

-- The query bound is attained at `q = 0`: a fixed output of length one inverts with probability
-- one half.
example (b : Bool) : uniformLengthPreserving {f | applyWord f [true] = [b]} = (0 + 1) / 2 ^ 1 := by
  have h : {f | applyWord f [true] = [b]} = {f | f [true] ∈ ({fun _ => b} : Set _)} := by
    ext f
    simp [applyWord, funext_iff]
  rw [h, measure_apply_mem, PMF.toMeasure_apply_singleton _ _ .of_discrete]
  simp

-- An algorithm that asks its target and outputs the answer makes one query.
example (y : Fin 3 → Bool) :
    uniformLengthPreserving {f | applyWord f (applyWord f (List.ofFn y)) = List.ofFn y} ≤
      (1 + 1) / 2 ^ 3 := by
  have h : FreeM.IsQueryBounded 1
      (.liftBind (List.ofFn y) .pure : OracleComp (List Bool) (List Bool) (List Bool)) :=
    fun _ => trivial
  simpa [OracleComp.run] using uniformLengthPreserving_inverts_le y h

-- The theorem for one machine.
example (e : Option Bool → Option Bool) : ∀ᵐ f ∂uniformLengthPreserving, ∃ p : Polynomial ℕ, ∀ n,
    inversionProb (emitter e) f n ≤ p.eval n / 2 ^ n :=
  ae_exists_polynomial_inversionProb_le.mono fun _ h => h _

end Cslib.Crypto.FrameworkTests.RandomFunctionInversion
