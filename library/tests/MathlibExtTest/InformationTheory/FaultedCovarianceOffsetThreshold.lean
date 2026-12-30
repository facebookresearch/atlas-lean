/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FaultedCovarianceOffsetThreshold
import Mathlib.Tactic

open InformationTheory Set

-- Even two disjoint suspected faults cannot change the floor of this five-probe bank.
example (v : Fin 5 → Fin 5 → ℝ) (A : Fin 5 → ℝ) (b : ℝ)
    (ref : ∀ i j,i≠j → ¬((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) →
      v i j=2+((i:ℝ)+1)*((j:ℝ)+1))
    (alt : ∀ i j,i≠j → ¬((i=3 ∧ j=4) ∨ (i=4 ∧ j=3)) → v i j=b+A i*A j) : b=2 := by
  apply Eq.symm; apply faulted_covariance_offset_threshold.1 (fun i => (i:ℝ)+1) A 2 b v
  · intro i j h; apply Fin.ext; exact_mod_cast (add_right_cancel h : (i:ℝ)=(j:ℝ))
  · exact ⟨0,1,ref⟩
  · exact ⟨3,4,alt⟩
