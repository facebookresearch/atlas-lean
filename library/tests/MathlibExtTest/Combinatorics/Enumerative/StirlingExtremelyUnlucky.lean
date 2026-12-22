/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingExtremelyUnlucky
import MathlibExt.Combinatorics.Enumerative.StirlingLuckySetComputation

open MetaMathlibExt

private abbrev firstWord : Fin 6 → ℕ := ![1, 1, 2, 2, 3, 3]
private abbrev secondWord : Fin 6 → ℕ := ![1, 1, 2, 3, 3, 2]

-- The order-one boundary case: the cars both prefer spot 1 and park in spots 1 and 2.
example : IsStirlingPermutation 1 ![1, 1] ∧ stirlingLuckySet (n := 1) ![1, 1] = {1} := by
  have hw : IsStirlingPermutation 1 ![1, 1] :=
    IsStirlingPermutation.of_count_ofFn (by decide) (by decide) (by decide)
  exact ⟨hw, (stirlingLuckySet_of_greedy_assignment hw ![0, 1] {1} (by decide) (by decide)).1⟩

-- Both legal order-three insertions in Example 8 park in arrival order.
private theorem firstWord_ok :
    IsStirlingPermutation 3 firstWord ∧ stirlingLuckySet (n := 3) firstWord = {1} := by
  have hw : IsStirlingPermutation 3 firstWord :=
    IsStirlingPermutation.of_count_ofFn (by decide) (by decide) (by decide)
  exact ⟨hw, (stirlingLuckySet_of_greedy_assignment hw id {1} (by decide) (by decide)).1⟩

private theorem secondWord_ok :
    IsStirlingPermutation 3 secondWord ∧ stirlingLuckySet (n := 3) secondWord = {1} := by
  have hw : IsStirlingPermutation 3 secondWord :=
    IsStirlingPermutation.of_count_ofFn (by decide) (by decide) (by decide)
  exact ⟨hw, (stirlingLuckySet_of_greedy_assignment hw id {1} (by decide) (by decide)).1⟩

-- Moving the maximal pair one slot earlier makes car 3 lucky as well.
example : stirlingLuckySet (n := 3) ![1, 1, 3, 3, 2, 2] = {1, 3} := by
  have hw : IsStirlingPermutation 3 ![1, 1, 3, 3, 2, 2] :=
    IsStirlingPermutation.of_count_ofFn (by decide) (by decide) (by decide)
  exact (stirlingLuckySet_of_greedy_assignment hw id {1, 3} (by decide) (by decide)).1

-- An exhaustive check on the three-letter alphabet, using only list counts and inequalities.
private def OrderThreeConditions (w : Fin 6 → ℕ) : Prop :=
  ((List.ofFn w).count 1 = 2 ∧ (List.ofFn w).count 2 = 2 ∧ (List.ofFn w).count 3 = 2) →
  (∀ i j k : Fin 6, i < j → j < k → w i = w k → w i < w j) →
  (w 0 < 2 ∧ w 1 < 2 ∧ w 2 < 3) → w = firstWord ∨ w = secondWord

-- There are 3^6 tuples; the larger recursion limit is for kernel reduction of the enumeration.
set_option maxRecDepth 8192 in
private theorem orderThree_exhaustive : ∀ v : Fin 6 → Fin 3,
    OrderThreeConditions (fun i => (v i).val + 1) := by
  unfold OrderThreeConditions
  decide

-- Check that the two words above exhaust the order-three solutions, without the count theorem.
example : ∀ w : Fin 6 → ℕ, IsStirlingPermutation 3 w ∧ stirlingLuckySet (n := 3) w = {1} ↔
    w = firstWord ∨ w = secondWord := by
  intro w
  constructor
  · rintro ⟨hw, hl⟩
    have hb (i : Fin 6) := Finset.mem_Icc.mp (hw.letter_mem_Icc i)
    let v (i : Fin 6) : Fin 3 := ⟨w i - 1, by have := (hb i).2; omega⟩
    have hv : (fun i => (v i).val + 1) = w := funext fun i => by
      have := (hb i).1
      dsimp [v]
      omega
    have hcount : OrderThreeConditions (fun i => (v i).val + 1) := orderThree_exhaustive v
    rw [hv] at hcount
    apply hcount
    · exact ⟨by simpa using hw.count_ofFn 1, by simpa using hw.count_ofFn 2,
        by simpa using hw.count_ofFn 3⟩
    · exact fun _ _ _ => hw.lt_of_eq_of_between
    · have hp := (stirlingLuckySet_eq_singleton_iff 3 (by decide) w hw).mp hl
      exact ⟨hp 2 (by decide) 0 (by decide), hp 2 (by decide) 1 (by decide),
        hp 3 (by decide) 2 (by decide)⟩
  · rintro (rfl | rfl)
    · exact firstWord_ok
    · exact secondWord_ok

-- A client of the public count theorem at the first order with two choices of slot.
example : Nat.card {w : Fin 6 → ℕ //
    IsStirlingPermutation 3 w ∧ stirlingLuckySet (n := 3) w = {1}} = 2 :=
  card_extremely_unlucky_stirling 3 (by decide)
