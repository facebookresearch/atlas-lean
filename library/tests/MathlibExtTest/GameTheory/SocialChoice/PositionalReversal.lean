/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PositionalReversal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.SocialChoice.PositionalReversal

open MathlibExt.GameTheory.SocialChoice.PositionalReversal

-- These weights are strictly decreasing, but not an affine rescaling of Borda: the three
-- adjacent gaps differ. Opposite positions still sum to zero, so reversal works.
private def nonBorda : Fin 4 → ℝ := ![3, 2, -2, -3]

example : Reverses nonBorda := by
  apply (reverses_iff _).mpr; refine ⟨0, fun i => ?_⟩
  fin_cases i <;> norm_num [nonBorda, Fin.rev]

-- Even strict descent does not suffice: the two ends sum to three, twice the middle is four.
example : ¬ Reverses (![3, 2, 0] : Fin 3 → ℝ) := by
  rintro h; obtain ⟨K, hc⟩ := (reverses_iff _).mp h
  have h₀ := hc 0; have h₁ := hc 1
  norm_num [Fin.rev] at h₀ h₁; linarith

-- At three positions plurality fails, whereas on four positions the top-two cutoff works.
example : (¬ Reverses (fun i : Fin 3 => if i.val < 1 then (1 : ℝ) else 0)) ∧
    Reverses (fun i : Fin 4 => if i.val < 2 then (1 : ℝ) else 0) := by
  rw [cutoff_iff 2 1 (by decide), cutoff_iff 3 2 (by decide)]; decide

-- A strict reversal of ballot positions can still leave the *profile* unchanged. For Borda
-- these two ballots give every candidate four points; the same fixed label priority before
-- and after would retain the very same strict tie-broken ordering.
example : let P := (Equiv.refl (Fin 3)) ::ₘ Fin.revPerm ::ₘ 0
    let w := fun i : Fin 3 => (3 : ℝ) - i.val
    ∀ a, total w P a = 4 ∧ total w (reverseProfile P) a = 4 := by
  intro P w a
  fin_cases a <;> norm_num [total, reverseProfile, P, w, Fin.rev]

end MathlibExtTest.GameTheory.SocialChoice.PositionalReversal
