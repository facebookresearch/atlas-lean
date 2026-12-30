/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.AutFnFiniteIndexPositiveBetti

/-!
# Positive cyclic rank and the obstruction to positive Betti rank in every rank above three
-/

namespace MathlibExt.Topology.AutFnFiniteIndexPositiveBettiWanted

example : firstBettiRank (Multiplicative ℤ) = 1 := by
  let e : ℤ ≃+ Additive (Group.Abelianization (Multiplicative ℤ)) :=
    (Group.Abelianization.equivOfComm (H := Multiplicative ℤ)).toAdditive
  exact e.toIntLinearEquiv.rank_eq.symm.trans (CommSemiring.rank_self ℤ)

example : conjecture ↔ (∀ n : ℕ, 3 < n → ∃ H : Subgroup (MulAut (FreeGroup (Fin n))),
    H.FiniteIndex ∧ 0 < Module.rank ℤ (Additive (Group.Abelianization H))) := Iff.rfl

example :
    ∃ n : ℕ, 3 < n ∧ ∀ H : Subgroup (MulAut (FreeGroup (Fin n))),
      H.FiniteIndex → firstBettiRank H = 0 := by
  by_contra! h
  exact conjecture_refuted fun n hn => by
    obtain ⟨H, hi, hpos⟩ := h n hn
    exact ⟨H, hi, bot_lt_iff_ne_bot.mpr hpos⟩

end MathlibExt.Topology.AutFnFiniteIndexPositiveBettiWanted
