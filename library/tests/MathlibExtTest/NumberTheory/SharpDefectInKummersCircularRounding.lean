/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SharpDefectInKummersCircularRounding

open Finset

example :
    let energy (v : Fin 5 → ℝ) := ∑ i : Fin 5, ∑ j : Fin 5, if i < j then (v j - v i) ^ 2 else 0
    let lifts (x : Fin 5 → ℝ) : Set ℝ :=
      {r | ∃ z : Fin 5 → ℤ, r = energy (fun i ↦ x i + (z i : ℝ))}
    Nat.card {v : Fin 5 → Fin 10 // IsLeast (lifts (fun i ↦ ((v i).val : ℝ) / 10))
      (((5 : ℝ) ^ 2 - 1) / 12)} = 240 :=
  (MetaMathlibExt.sharp_defect_in_kummers_circular_rounding 5 10 (by decide) (by decide)).2.trans
    (by decide)
