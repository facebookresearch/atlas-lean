/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.MASubsetPH
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Tests for MA in the polynomial hierarchy

A single bounded alternating verifier must accept a yes-instance and reject a
no-instance of the same MA language. If the hierarchy collapses to P, MA does too.
-/

namespace CSLibExtTest.Complexity.KeyTheorems.MASubsetPH

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.MASubsetPH
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (ph_collapses)

example (L : DecisionProblem) (hL : L ∈ MA) (x y : List Bool)
    (hx : L x = true) (hy : L y = false) :
    ∃ (k : ℕ) (p : Polynomial ℕ) (R : List Bool × List (List Bool) → Bool),
      IsPolyTime R ∧ AltQuant p.eval k true R x ∧ ¬ AltQuant p.eval k true R y := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (ma_subset_ph hL)
  obtain ⟨p, R, hR, h⟩ := hk
  exact ⟨k, p, R, hR, (h x).mp hx, fun hy' => by simpa [hy] using (h y).mpr hy'⟩

example (h : P = NP) : MA ⊆ P :=
  (ph_collapses h) ▸ ma_subset_ph

end CSLibExtTest.Complexity.KeyTheorems.MASubsetPH
