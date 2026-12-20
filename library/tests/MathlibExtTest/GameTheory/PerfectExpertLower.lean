/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PerfectExpertLower

open MathlibExt.GameTheory.PerfectExpertLower

-- Six experts suffice to cover every two-round outcome even though six is not a power of two.
example : ∃ advice : Fin 6 → Fin 2 → Bool, Function.Surjective advice := by
  obtain ⟨a, h, _⟩ := exists_advice_expected_mistakes 6 (by decide)
  exact ⟨a, h⟩
