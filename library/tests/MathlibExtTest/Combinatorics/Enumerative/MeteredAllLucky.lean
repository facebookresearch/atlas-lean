/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MeteredParkingFunctions

namespace MetaMathlibExt

open Finset

private theorem lucky_words (m n t : ℕ) :
    (univ.filter fun f : Fin m → Fin n =>
      IsMeteredParkingFunction t f ∧ meteredLuckyCount t f = m) =
    univ.filter (fun f =>
      ∀ i j : Fin m, i.val < j.val → j.val ≤ i.val + t → f i ≠ f j) := by
  ext f
  simp only [mem_filter, mem_univ, true_and, metered_all_lucky_iff]

-- The only words on two spots with no consecutive repeat are the two alternating words.
example : (univ.filter fun f : Fin 3 → Fin 2 =>
    IsMeteredParkingFunction 1 f ∧ meteredLuckyCount 1 f = 3) = {![0, 1, 0], ![1, 0, 1]} := by
  rw [lucky_words]
  decide

-- With no meter memory every word works, but with memory two the third car has no free spot.
example : (univ.filter fun f : Fin 3 → Fin 2 =>
    IsMeteredParkingFunction 0 f ∧ meteredLuckyCount 0 f = 3) = univ := by
  rw [lucky_words]
  decide

example : (univ.filter fun f : Fin 3 → Fin 2 =>
    IsMeteredParkingFunction 2 f ∧ meteredLuckyCount 2 f = 3) = ∅ := by
  rw [lucky_words]
  decide

-- A meter longer than the street also forces an inadmissible repeat.
example : (univ.filter fun f : Fin 4 → Fin 2 =>
    IsMeteredParkingFunction 3 f ∧ meteredLuckyCount 3 f = 4) = ∅ := by
  rw [lucky_words]
  decide

-- Independently evaluate the falling-factorial side for all four cases.
example : (2 : ℕ).descFactorial 1 * (2 - 1) ^ (3 - 1) = 2 ∧
    (2 : ℕ).descFactorial 0 * (2 - 0) ^ (3 - 0) = 8 ∧
    (2 : ℕ).descFactorial 2 * (2 - 2) ^ (3 - 2) = 0 ∧
    (2 : ℕ).descFactorial 3 * (2 - 3) ^ (4 - 3) = 0 := by decide

example : (univ.filter fun f : Fin 3 → Fin 2 =>
    IsMeteredParkingFunction 1 f ∧ meteredLuckyCount 1 f = 3).card = 2 :=
  metered_all_lucky_card (by decide) (by decide)

-- Extended boundary `n = 1`, `t = 0`: the single constant function `(0, 0)` has both cars lucky.
example : (univ.filter fun f : Fin 2 → Fin 1 =>
    IsMeteredParkingFunction 0 f ∧ meteredLuckyCount 0 f = 2).card = 1 :=
  metered_all_lucky_card (by decide) (by decide)

end MetaMathlibExt
