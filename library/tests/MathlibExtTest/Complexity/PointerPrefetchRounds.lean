/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PointerPrefetchRounds
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (k : ℕ) (start : Fin 8) (table : Bool × Fin 8 → Fin 8) :
    let path : ℕ → Fin 8 := Nat.rec (motive := fun _ => Fin 8) start
      (fun i v => table (decide (Even i), v))
    let D := univ.image (fun i : Fin k => (decide (Even i.val), path i.val))
    (𝔼 s : Fin 1 → Bool × Fin 8, ((D \ univ.image s).card : ℝ)) =
      (D.card : ℝ) * (15 / 16) := by
  have h := (pointer_prefetch_rounds k 1 start table).2.1
  norm_num at h ⊢ <;> exact h
