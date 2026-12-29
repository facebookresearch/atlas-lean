/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WeightedHammingHilbertDistortion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (D : ℝ) (hd : 1 ≤ D) :
    let d := fun x y : BoolCube 2 => ∑ i : Fin 2 with x i≠y i,(1:ℝ)
    (∃ (m : ℕ) (F : BoolCube 2 → Fin m → ℝ),1 ≤ D ∧ ∀ x y,d x y^2 ≤ (∑ j,(F x j-F y j)^2) ∧
      (∑ j,(F x j-F y j)^2) ≤ D^2*d x y^2) → 2 ≤ D^2 := by
  intro d ex
  have h := (weighted_hamming_hilbert_distortion (n := 2) (fun _ => 1) (fun _ => by norm_num)
    D hd).1.mp ex univ
  norm_num at h; linarith
