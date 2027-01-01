/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Preference.RationalizationNumberBounds
import MathlibExt.GameTheory.Matching.StableMechanism
import Mathlib.Tactic

/-!
# Tests for bounds on the rationalization number

* Every choice function on $3$ alternatives is rationalized by $2$ orders.
* For the natural orders on $4$ and $5$ alternatives, there exist second-best choice functions with
  rationalization numbers $2$ and $3$, respectively.

The first example quantifies over an arbitrary choice function. The other examples obtain
second-best choice functions from the existence theorem; no extra proposition is assumed.
-/

namespace DomainsTest.Economics.Preference.RationalizationNumberBounds

open MathlibExt.Order Domains.Economics.Preference.MultipleRationales

-- The natural order on `Fin n`: a larger index is preferred.
private def natOrder (n : ℕ) : StrictTotalOrder (Fin n) :=
  MathlibExt.GameTheory.Matching.StableMechanism.rankOrder
    (fun x : Fin n => x.val) (fun _ _ h => Fin.ext h)

example (c : Choice (Fin 3)) : rationalizationNumber c ≤ 2 := by
  simpa using rationalizationNumber_le_card_sub_one (by simp) c

example : ∃ c : Choice (Fin 4), IsSecondBest (natOrder 4) c ∧ rationalizationNumber c = 2 := by
  obtain ⟨c, hc⟩ := exists_isSecondBest (natOrder 4)
  refine ⟨c, hc, ?_⟩
  rw [rationalizationNumber_eq_clog (by simp) _ hc, Fintype.card_fin,
    show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.clog_pow 2 2 (by norm_num)]

example : ∃ c : Choice (Fin 5), IsSecondBest (natOrder 5) c ∧ rationalizationNumber c = 3 := by
  obtain ⟨c, hc⟩ := exists_isSecondBest (natOrder 5)
  refine ⟨c, hc, ?_⟩
  rw [rationalizationNumber_eq_clog (by simp) _ hc, Fintype.card_fin]
  apply le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num)
  · exact Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num))

end DomainsTest.Economics.Preference.RationalizationNumberBounds
