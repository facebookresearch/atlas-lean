/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryKLBoundaryProfile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

open Real Set Filter
open scoped Topology
open MathlibExt.InformationTheory (bernoulliKL)

example :
    let p := fun n : ℕ => (1/2:ℝ)^(n+1)
    ∃ q : ℕ → ℝ, (∀ n, 0 < q n ∧ q n ≤ p n) ∧
      (∀ n, bernoulliKL (p n) (q n) = (n:ℝ)) ∧
      Tendsto (fun n => bernoulliKL (q n) (p n)) atTop (𝓝 0) := by
  let p := fun n : ℕ => (1/2:ℝ)^(n+1)
  have hp (n : ℕ) : p n ∈ Ioo (0:ℝ) 1 :=
    ⟨pow_pos (by norm_num) _,
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)⟩
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have hlim : Tendsto p atTop (𝓝 0) := by
    simpa only [p, pow_succ, zero_mul] using hpow.mul_const (1/2:ℝ)
  obtain ⟨q, hq, _, hr⟩ := InformationTheory.binary_kl_boundary_profile
    p (fun n => (n:ℝ)) hp (fun n => Nat.cast_nonneg n) hlim
  exact ⟨q, fun n => (hq n).1, fun n => (hq n).2.2.1, hr⟩
