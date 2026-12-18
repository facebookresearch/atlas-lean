/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.Hydraulics.PipeNetworkSquareLaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open FluidDynamics.Hydraulics.PipeNetwork

-- The headline theorem also gives the same series law for a one-pipe path.
example (q : Fin 1 → ℝ) (h : Fin 2 → ℝ)
    (hp : IsPipeFlowEquations Fin.castSucc Fin.succ (fun _ => 2) q
      (fun v => (if v = Fin.last 1 then (3 : ℝ) else 0) - (if v = 0 then 3 else 0)) h) :
    q 0 = 3 ∧ h 0 - h (Fin.last 1) = 18 := by
  obtain ⟨hq, hdrop⟩ := (pipe_network_square_law.{0, 0} (fun _ : Fin 1 => 2)).2.1 hp
  exact ⟨hq 0, by norm_num [Fin.sum_univ_one, abs_of_nonneg] at hdrop ⊢; exact hdrop⟩
