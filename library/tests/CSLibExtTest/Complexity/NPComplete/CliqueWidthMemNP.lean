/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CliqueWidthMemNP

/-!
# The CLIQUE-WIDTH verifier on raw bit strings
-/

open MetaMathlibExt.Complexity.NPComplete.CliqueWidth

-- No certificate within the polynomial bound can make the verifier accept an undecodable word.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
      (∀ x, cliqueWidthDec x ↔ ∃ w, List.length w ≤ p.eval x.length ∧ R (x, w)) ∧
      ∀ w, List.length w ≤ p.eval 0 → R ([], w) = false := by
  obtain ⟨p, R, hp, hv⟩ := cliqueWidth_mem_NP
  refine ⟨p, R, hp, hv, fun w hw => ?_⟩
  apply Bool.eq_false_iff.mpr
  exact fun h => Bool.false_ne_true ((hv []).mpr ⟨w, hw, h⟩)
