/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeakAscentClass86

open MetaMathlibExt

-- The lower endpoint has the four nondecreasing words and one word that descends to zero.
example : (weakAscentAvoiders {[0, 0, 0], [0, 2, 1], [1, 0, 1], [1, 2, 0]} 3).ncard = 5 := by
  rw [(weakAscent_class86_card_eq_motzkin 3 (by decide)).1]
  norm_num [motzkinNumber_eq_sum_range_half, Finset.sum_range_succ, catalan_two, Nat.choose]

example : (weakAscentAvoiders {[0, 0, 0], [0, 2, 1], [1, 0, 1], [1, 0, 2]} 4).ncard = 11 := by
  rw [(weakAscent_class86_card_eq_motzkin 4 (by decide)).2.1]
  norm_num [motzkinNumber_eq_sum_range_half, Finset.sum_range_succ, catalan_two, Nat.choose]

example : (weakAscentAvoiders {[0, 0, 0], [0, 2, 1], [1, 1, 0], [1, 2, 0]} 5).ncard = 25 := by
  rw [(weakAscent_class86_card_eq_motzkin 5 (by decide)).2.2]
  norm_num [motzkinNumber_eq_sum_range_half, Finset.sum_range_succ, catalan_two, Nat.choose]

-- At length zero the empty word belongs to both families.
example :
    {w : List ℕ | w.length = 0 ∧ IsWeakAscentSeq w ∧ w.Pairwise (· ≤ ·)}.ncard = 1 ∧
      {w : List ℕ | w.length = 0 ∧ IsWeakAscentSeq w ∧ w.Pairwise (· ≤ ·) ∧
          ¬ ContainsPattern w [0, 0, 0]}.ncard = 1 := by
  rw [(weakAscent_weaklyIncreasing_card 0).1, (weakAscent_weaklyIncreasing_card 0).2,
    catalan_zero, motzkinNumber_zero]
  exact ⟨rfl, rfl⟩

-- At length three, the word 000 makes the unrestricted and avoiding counts differ.
example :
    {w : List ℕ | w.length = 3 ∧ IsWeakAscentSeq w ∧ w.Pairwise (· ≤ ·)}.ncard = 5 ∧
      {w : List ℕ | w.length = 3 ∧ IsWeakAscentSeq w ∧ w.Pairwise (· ≤ ·) ∧
          ¬ ContainsPattern w [0, 0, 0]}.ncard = 4 := by
  rw [(weakAscent_weaklyIncreasing_card 3).1, (weakAscent_weaklyIncreasing_card 3).2,
    catalan_three]
  norm_num [motzkinNumber_eq_sum_range_half, Finset.sum_range_succ, catalan_two, Nat.choose]
