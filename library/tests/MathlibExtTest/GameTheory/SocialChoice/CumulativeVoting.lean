/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CumulativeVoting
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.SocialChoice.CumulativeVoting

open MathlibExt.GameTheory.SocialChoice.CumulativeVoting Finset

-- Both tokens on one ballot can count for the same candidate.
example : tally (fun _ : Fin 1 × Fin 2 => (1 : Fin 3)) 1 = 2 ∧
    tally (fun _ : Fin 1 × Fin 2 => (1 : Fin 3)) 0 = 0 := by decide

-- Equality at the threshold really can lose a seat: three equal scores, two seats.
example : ¬ Guarantees 1 2 1 2 ({0} : Finset (Fin 3)) := by
  rw [guarantees_iff _ (by decide) (by decide) (by decide)]; decide

example : Top 2 (fun _ : Fin 3 => 1) ({1, 2} : Finset (Fin 3)) ∧
    ¬ ({0} : Finset (Fin 3)) ⊆ {1, 2} := by
  unfold MathlibExt.GameTheory.SocialChoice.CumulativeVoting.Top; decide

-- For 3 of 12 voters and 8 seats the printed proportional floor is 2. Distinguish a one-token
-- budget (where that conclusion fails) from eight tokens per voter. There are nine candidates.
private def pair : Finset (Fin 9) := {0, 1}

example : (8 * 3 / (3 + 9) : ℕ) = pair.card ∧ ¬ Guarantees 3 9 1 8 pair ∧
    Guarantees 3 9 8 8 pair := by
  refine ⟨by decide, ?_, (proportional_floor pair (by decide) (by decide) (by decide)).1⟩
  rw [guarantees_iff _ (by decide) (by decide) (by decide)]; decide

-- In the divisible model each of the two desired candidates receives half a credit per voter.
-- Even an arbitrary opponent allocation cannot invalidate their guaranteed inclusion.
example (g : Fin 9 → Fin 9 → ℚ) (hg : ∀ i c, 0 ≤ g i c) (hu : ∀ i, ∑ c, g i c = 1) :
    ∀ W, Top 8 (fun c => 3 * (if c ∈ pair then (1 : ℚ) / 2 else 0) + ∑ i, g i c) W → pair ⊆ W := by
  have h := divisible_floor (m := 3) (n := 9) (k := 8) pair (by decide) (by decide)
    (by decide) (by decide)
  simpa only [show pair.card = 2 by decide, Nat.cast_ofNat] using (h.2 g hg hu).2

-- The trivial empty target also works with no group members, including at zero seats.
example : Guarantees 0 2 0 0 (∅ : Finset (Fin 1)) :=
  (proportional_floor _ (by decide) (by decide) (by decide)).1

end MathlibExtTest.GameTheory.SocialChoice.CumulativeVoting
