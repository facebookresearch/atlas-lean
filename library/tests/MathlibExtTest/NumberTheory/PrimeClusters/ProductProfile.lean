/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClusters.ProductProfile

open MathlibExt.NumberTheory.PrimeClusters Finset

-- Two scales with factors one and two. The ordered mixed pairs use the smaller scale.
example : ordinaryMass (fun j : Fin 2 ↦ (2:ℝ)^j.val) = 5 / 2 := by
  norm_num [ordinaryMass, scaleWeight, Fin.sum_univ_two, min_def]

example : selectedMass (fun j : Fin 2 ↦ (2:ℝ)^j.val) = 4 := by
  norm_num [selectedMass, scaleWeight, Fin.sum_univ_two]

-- At the boundary p = Y the smallest scale still participates.
example : activeSlots 3 (fun _ : Bool ↦ (0 : Fin 1)) 3 = univ := by decide

-- One selected and one ordinary slot contribute different scalar factors.
example (F : Fin 3 → ℝ) :
    (∑ u : Bool → Fin 3, ∑ v : Bool → Fin 3, ∏ i, slotMass {true} F i (u i) (v i)) =
      selectedMass F * ordinaryMass F := by
  rw [sum_slotMass]
  simp

-- For one scale and no primes, the only term is the empty product.
example : profileMoment ∅ 2 2 1 ({true} : Finset Bool) = 1 := by
  have h : shortSubsets ∅ 2 = {∅} := by decide
  simp [profileMoment, profileWeight, scaleWeight, truncatedMoment, h]

-- At the first scale only the primes up to the base participate.
example : scaleFactor {2, 3, 5} 2 (0 : Fin 3) = Real.exp (1 / 2) := by
  norm_num [scaleFactor, Finset.sum_filter]
