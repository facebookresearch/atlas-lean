/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.KarpLuby

namespace MetaMathlibExt.Complexity.KeyTheorems.KarpLuby

open MetaMathlibExt.ComplexityTheory

/-- At precision one, the FPRAS gives a polynomial-time estimator that is within the count itself
of the count on at least two thirds of the random strings. -/
example (x : List Bool) :
    ∃ p : Polynomial ℕ, ∃ Est : List Bool × List Bool × List Bool → ℕ, IsPolyTime Est ∧
      3 * Set.ncard {r : Fin (p.eval (x.length + 1)) → Bool |
        |(Est (x, List.ofFn r, [true]) : ℚ) - (dnfCountOf x : ℚ)| ≤ (dnfCountOf x : ℚ)} ≥
        2 * 2 ^ (p.eval (x.length + 1)) := by
  obtain ⟨p, Est, hE, h⟩ := karp_luby_dnf_counting
  exact ⟨p, Est, hE, by simpa using h x [true] (by simp)⟩

end MetaMathlibExt.Complexity.KeyTheorems.KarpLuby
