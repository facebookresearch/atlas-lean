/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MonotoneLayerThresholdMixture
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (n : ℕ) (F : Finset (Fin n) → Bool) (h : Monotone F) (a : F ∅=false) (b : F univ=true) :
    let A := fun (π : Equiv.Perm (Fin n)) (k : ℕ) => univ.filter fun i => (π i).val<k
    let L := fun k => 𝔼 π,if F (A π k) then (1:ℝ) else 0
    ∀ j : ℕ,(∀ π,F (A π j)=F (A π (j+1))) → L (j+1)=L j := by
  intro A L j eq; obtain ⟨_,nn,_,cross,_⟩ := monotone_layer_threshold_mixture n F h a b
  have no : ¬(0<L (j+1)-L j) := by
    intro pos; obtain ⟨π,u,v⟩ := (cross j).mp pos; rw [eq π,v] at u; contradiction
  exact sub_eq_zero.mp (le_antisymm (le_of_not_gt no) (nn j))
