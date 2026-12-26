/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.SmoothNumberGaps.PrimePowerTests

open NumberField MathlibExt.NumberTheory.SmoothNumberGaps

-- The root supplied for 3 is integral, while 2 lacks even a field root.
example :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (n : ℕ),
      2 < n ∧ (∃ x : 𝓞 K, x ^ n = 3) ∧ ∀ b : K, b ^ n ≠ 2 := by
  obtain ⟨K, _, _, n, _, h⟩ := power_test_field (fun _ : Unit => 2) (by decide) 2 {3}
  obtain ⟨_, hn, _, h₂, h₃⟩ := h ()
  exact ⟨K, inferInstance, inferInstance, n (), hn, by simpa using h₃ 3 (by simp) (by decide),
    by simpa using h₂⟩
