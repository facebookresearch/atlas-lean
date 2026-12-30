/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PeriodFixedPoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

/-!
# Tests for fixed points of period mutations
-/

namespace DomainsTest.Biology.Ecology.PeriodFixedPoints

open Domains.Biology.Ecology.PeriodFixedPoints

/-! With a constant fitness no change of period helps, so every pair of periods at least `2` is a
global fixed point, and no pair with a period below `2` is a fixed point at all. -/

example : IsGlobalFixedPoint (fun _ _ => ((1 : ℚ), (-1 : ℚ))) 7 3 :=
  isGlobalFixedPoint_iff.2 ⟨by decide, by decide, fun _ _ => le_rfl, fun _ _ => le_rfl⟩

example : ¬ IsPFixedPoint (fun _ _ => ((0 : ℚ), (0 : ℚ))) 5 1 4 := fun h => absurd h.1 (by decide)

/-! If the first species gains from a longer period, a change by `1` helps it, so no pair is a
`1`-fixed point; but every pair of periods at least `2` is a `0`-fixed point, since the only
change allowed is none. -/

example (c₁ c₂ : ℕ) : ¬ IsPFixedPoint (fun c _ => ((c : ℚ), (0 : ℚ))) 1 c₁ c₂ := by
  rintro ⟨h₁, -, h, -⟩
  have := h (c₁ + 1) (by omega) (by omega) (by omega)
  push_cast at this
  linarith

example : IsPFixedPoint (fun c _ => ((c : ℚ), (0 : ℚ))) 0 4 9 :=
  ⟨by decide, by decide, fun c _ hc hc' => by
    have : c = 4 := by omega
    subst this
    exact le_rfl, fun _ _ _ _ => le_rfl⟩

-- A pair that is a `0`-fixed point need not be a global one.
example : ¬ IsGlobalFixedPoint (fun c _ => ((c : ℚ), (0 : ℚ))) 4 9 := by
  intro h
  have := (isGlobalFixedPoint_iff.1 h).2.2.1 5 (by decide)
  norm_num at this

end DomainsTest.Biology.Ecology.PeriodFixedPoints
