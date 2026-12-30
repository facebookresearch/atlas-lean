/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OverringView

open OverringView

-- Both endpoints give actual subalgebras of the chosen field.
example : (∃! T : Subalgebra ℤ ℚ, T.toSubring = (algebraMap ℤ ℚ).range) ∧
    (∃! T : Subalgebra ℤ ℚ, T.toSubring = ⊤) := by
  obtain ⟨_, _, unique, _, lo, hi, _⟩ := rules ℤ ℚ
  exact ⟨(unique _).mp lo, (unique _).mp hi⟩

-- The numerator and denominator live in the specified subring, not an isomorphic copy.
example (S : Subring ℚ) (hS : ∀ n : ℤ, algebraMap ℤ ℚ n ∈ S) (x : ℚ) :
    ∃ a b : S, b ≠ 0 ∧ x = (a : ℚ) / (b : ℚ) := by
  obtain ⟨_, mem, _, _, _, _, frac⟩ := rules ℤ ℚ
  exact frac S ((mem S).mpr hS) x
