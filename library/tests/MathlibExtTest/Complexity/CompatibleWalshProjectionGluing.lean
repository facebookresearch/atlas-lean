/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CompatibleWalshProjectionGluing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (F : Finset (Finset (Fin n))) (g : Finset (Fin n) → BoolCube n → ℝ)
    (hg : ∀ R∈F,∀ S : Finset (Fin n),¬S⊆R → boolFourierCoeff n (g R) S=0)
    (R T S : Finset (Fin n)) (hr : R∈F) (ht : T∈F) (l : S⊆R) (r : S⊆T)
    (ne : boolFourierCoeff n (g R) S ≠ boolFourierCoeff n (g T) S) :
    ¬ ∃ f : BoolCube n → ℝ, ∀ U∈F,(fun x => ∑ V : Finset (Fin n),
      (if V⊆U then boolFourierCoeff n f V else 0)*cubeChi n V x)=g U := by
  intro h; exact ne ((compatible_walsh_projection_gluing F g hg).1.mp h R hr T ht S l r)
