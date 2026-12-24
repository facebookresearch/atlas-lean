/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomTranslationEntropyLoss
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Real

example {n : ℕ} (f p : BoolCube n → ℝ) (hf : ∀ x, 0 < f x) (hp : ∀ x, 0 < p x)
    (mf : (𝔼 x, f x)=1) (mp : (𝔼 x, p x)=1) (y : BoolCube n) (ne : f y ≠ 1) :
    let E := fun u : BoolCube n → ℝ => 𝔼 x,u x*log (u x)
    E (boolConv p f) < E f := by
  have h := random_translation_entropy_loss f p hf (fun x => (hp x).le) mf mp
  exact lt_of_le_of_ne h.2.1 (fun eq => ne ((h.2.2.2 hp).mp eq y))
