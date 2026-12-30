/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.StationaryDivisorIntervals

/-!
# Tests for outputs of stationary divisor methods forming intervals in δ

* A seat vector that both Adams's method (`δ = 0`) and Jefferson's method (`δ = 1`) output is
  also an output of Webster's method (`δ = 1/2`).
* Every apportionment instance has finitely many breaking points, and `0` and `1` are among them.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.StationaryDivisorIntervals

open MathlibExt.GameTheory.SocialChoice.StationaryDivisorMethods

-- An output of both Adams's and Jefferson's methods is an output of Webster's method.
example {ι : Type*} [Fintype ι] (I : Instance ι) (x : ι → ℕ) (h₀ : x ∈ divisorMethod I 0)
    (h₁ : x ∈ divisorMethod I 1) : x ∈ divisorMethod I (1 / 2) :=
  (divisorMethod_intervals_and_breakingPoints_finite I le_rfl one_pos le_rfl).1 x ⟨h₀, h₁⟩ _
    ⟨by norm_num, by norm_num⟩

-- Every instance has finitely many breaking points, among them `0` and `1`.
example {ι : Type*} [Fintype ι] (I : Instance ι) :
    (breakingPoints I).Finite ∧ (0 : ℝ) ∈ breakingPoints I ∧ (1 : ℝ) ∈ breakingPoints I := by
  obtain ⟨-, hfin, r, σ, hσ⟩ :=
    divisorMethod_intervals_and_breakingPoints_finite I le_rfl one_pos le_rfl
  exact ⟨hfin, ⟨r, σ, hσ, 0, Nat.zero_le r, hσ.1⟩, ⟨r, σ, hσ, r, le_rfl, hσ.2.1⟩⟩

end MathlibExtTest.GameTheory.SocialChoice.StationaryDivisorIntervals
