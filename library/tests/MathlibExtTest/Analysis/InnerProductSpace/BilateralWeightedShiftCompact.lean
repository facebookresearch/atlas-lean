/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.BilateralWeightedShiftCompact

open Filter Topology
open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
open MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator
open MathlibExt.Analysis.InnerProductSpace.BilateralWeightedShiftCompact

-- The criterion restates with its public signature.
example {w : ℤ → ℂ} (hw : ∃ C, ∀ j, ‖w j‖ ≤ C) :
    IsCompactOperator (bilateralShiftCLM ∘L diagonalCLM w hw) ↔
      Tendsto (fun n : ℕ => w (-(n : ℤ))) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => w (n : ℤ)) atTop (𝓝 0) :=
  (isCompactOperator_bilateralShiftCLM_comp_diagonalCLM_iff hw).1

-- Weights vanishing outside a finite set give a compact weighted shift.
example {w : ℤ → ℂ} (hw : ∃ C, ∀ j, ‖w j‖ ≤ C) {s : Set ℤ} (hs : s.Finite)
    (hzero : ∀ j ∉ s, w j = 0) :
    IsCompactOperator (bilateralShiftCLM ∘L diagonalCLM w hw) := by
  refine (isCompactOperator_bilateralShiftCLM_comp_diagonalCLM_iff hw).2.2 fun ε hε => ?_
  refine hs.subset fun j (hj : ε ≤ ‖w j‖) => ?_
  by_contra hjs
  rw [hzero j hjs, norm_zero] at hj
  exact (not_le.2 hε) hj

-- The unweighted bilateral shift (all weights `1`) is not compact.
example : ¬ IsCompactOperator
    (bilateralShiftCLM ∘L diagonalCLM (fun _ : ℤ => (1 : ℂ)) ⟨1, fun _ => by simp⟩) := by
  rw [(isCompactOperator_bilateralShiftCLM_comp_diagonalCLM_iff _).1]
  rintro ⟨-, h⟩
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
