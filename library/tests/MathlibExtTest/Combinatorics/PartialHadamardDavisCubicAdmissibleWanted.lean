/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PartialHadamardDavisCubicAdmissibleWanted

namespace MathlibExtTest.Combinatorics.PartialHadamardDavisCubicAdmissibleWanted

open MathlibExt.Combinatorics.PartialHadamard
open MathlibExt.Combinatorics.PartialHadamardWanted
open Filter Topology

/-! # Partial Hadamard asymptotics for fixed and growing row counts -/

example : Tendsto (fun k : ℕ =>
    (partialHadamardCount 2 (4 * k) : ℝ) / leadingTerm 2 k) atTop (𝓝 1) := by
  apply davisCubicAdmissible_wanted (fun _ => 2) id (fun _ => le_rfl)
  exact tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)

example : Tendsto (fun k : ℕ =>
    (partialHadamardCount (k + 2) (4 * (k * (k + 2) ^ 3)) : ℝ) /
      leadingTerm (k + 2) (k * (k + 2) ^ 3)) atTop (𝓝 1) := by
  apply davisCubicAdmissible_wanted (fun k => k + 2) (fun k => k * (k + 2) ^ 3)
    (fun k => by omega)
  refine tendsto_natCast_atTop_atTop.congr' (Eventually.of_forall fun k => ?_)
  simp only [Nat.cast_mul, Nat.cast_pow, Real.rpow_ofNat]
  rw [mul_div_cancel_right₀ _ (by positivity)]

end MathlibExtTest.Combinatorics.PartialHadamardDavisCubicAdmissibleWanted
