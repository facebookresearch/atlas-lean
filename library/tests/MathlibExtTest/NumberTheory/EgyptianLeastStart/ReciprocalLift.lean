/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.ReciprocalLift

/-!
# A first lift for the residue one gives a nonempty set below the prime
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

example {t p : ℕ} (ht : 10000 ≤ t) (hp : p.Prime)
    (hN : height t (100 * t + 1) < p) (hD : 2000 * p ≤ Nat.lcmUpto t) :
    ∃ s : Finset ℕ, s.Nonempty ∧ (∀ d ∈ s, d < p) ∧ ∑ d ∈ s, (d : ZMod p)⁻¹ = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs, he⟩ := lift_cover ht (adequate_initial _) hp hN hD 1
  refine ⟨s, ?_, fun d hd => (hs d hd).1.trans_lt hN, he⟩
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp at he
  · exact h
