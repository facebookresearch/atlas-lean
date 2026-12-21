/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.SearchToDecision

open Cslib.Complexity

-- At certificate length zero, a yes instance's recovered witness must be the empty word.
example (h : P = NP) (L : DecisionProblem) (V : List Bool × List Bool → Bool)
    (hV : IsPolyTime V) (hs : ∀ x, L x = true ↔ V (x, []) = true) :
    ∃ B : List Bool → List Bool, IsPolyTime B ∧ ∀ x, L x = true → B x = [] ∧ V (x, B x) = true := by
  obtain ⟨B, hB, hc⟩ := exists_certificate_finder_of_p_eq_np h L 0 V hV (fun x => by simpa using hs x)
  exact ⟨B, hB, fun x hx => ⟨List.length_eq_zero_iff.mp (by simpa using (hc x hx).1), (hc x hx).2⟩⟩
