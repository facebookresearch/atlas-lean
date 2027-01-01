/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.JacobiDecoding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic

/-!
# Tests for Jacobi decoding

* For the rule on two tokens that gives the opposite of the last token, true after the empty prefix,
  $4$ rounds from the start false, false, false, false give the greedy answer
  true, false, true, false.
* For an answer of $100$ tokens, $100$ rounds give the greedy answer from every start.
* For an answer of $100$ tokens on two tokens, some rule and some start are still wrong after $99$
  rounds.

The second example assumes a rule and its greedy answer, left unchanged by one round; the others
have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.LanguageModels.JacobiDecoding

open Cslib.MachineLearning.LanguageModels.JacobiDecoding

/-- For the rule on two tokens that gives the opposite of the last token, true after the empty
prefix, $4$ rounds from the start false, false, false, false give the greedy answer
true, false, true, false. -/
example : (jacobiStep (T := 4) (fun h : List Bool => !h.getLastD false))^[4] (fun _ => false) =
    ![true, false, true, false] := by
  decide

/-- For an answer of $100$ tokens, $100$ rounds give the greedy answer from every start. -/
example {V : Type*} (g : List V → V) (ystar : Fin 100 → V) (hstar : jacobiStep g ystar = ystar)
    (y : Fin 100 → V) : (jacobiStep g)^[100] y = ystar :=
  funext fun t => jacobiStep_iterate_apply g hstar y 100 t t.isLt

/-- For an answer of $100$ tokens on two tokens, some rule and some start are still wrong after
$99$ rounds. -/
example : ∃ (g : List Bool → Bool) (y ystar : Fin 100 → Bool), jacobiStep g ystar = ystar ∧
    (jacobiStep g)^[99] y ≠ ystar :=
  exists_jacobiStep_iterate_ne (T := 100) (by omega) Bool.false_ne_true

end CSLibExtTest.MachineLearning.LanguageModels.JacobiDecoding
