/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.SystemsBiology.NetworkRobustness

/-! # Boundary cases for quadratic certificates of gene network robustness -/

open Matrix GeneRegulatoryNetwork.Robustness

variable {n : ℕ}

-- With one unit fluctuation, its correction uses half the deterministic drift margin.
example : lyapunovDrift (-1 : Matrix (Fin n) (Fin n) ℝ) (fun _ : Fin 1 => 1) 1 = -1 := by
  simp [lyapunovDrift, add_assoc]

-- The non-strict certificate permits equality at the unit energy gain.
example : IsJointCertificate (m := n) (-1 : Matrix (Fin n) (Fin n) ℝ)
    (fun _ : Fin 1 => 0) 1 1 1 := by
  refine ⟨one_pos, PosDef.one, ?_⟩
  simp [add_assoc, PosSemidef.zero]

-- If the input matrix vanishes, every positive level can work for the same weight.
example {ρ : ℝ} (hρ : 0 < ρ) :
    IsJointCertificate (-1 : Matrix (Fin n) (Fin n) ℝ) (fun _ : Fin 1 => 0)
      (0 : Matrix (Fin n) (Fin 1) ℝ) 1 ρ := by
  refine ⟨hρ, PosDef.one, ?_⟩
  simp [add_assoc, PosSemidef.one]

-- A zero level is not a certificate even when the disturbance term vanishes.
example : ¬ IsJointCertificate (-1 : Matrix (Fin n) (Fin n) ℝ) (fun _ : Fin 1 => 0)
    (0 : Matrix (Fin n) (Fin 1) ℝ) 1 0 := by
  simp [IsJointCertificate]
