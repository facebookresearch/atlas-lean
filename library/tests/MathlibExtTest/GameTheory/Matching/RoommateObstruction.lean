/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.RoommateObstruction
import Mathlib.Tactic

/-!
**Parity and outsider checks.**
When four people rank their cyclic successor first and predecessor second, matching every
other edge can be stable. For a five-person top-two ring with a sixth person outside,
every pairing instead has a blocking pair of ring neighbors.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.7, p. 189, poses the existence question;
the even-ring boundary and five-cycle example are verified here. -/

namespace MathlibExtTest.GameTheory.Matching.RoommateObstruction

open MathlibExt.Order MathlibExt.GameTheory.Matching.RoommateObstruction

private def scores {n : ℕ} (k : ℕ) (x z : Fin n) : ℕ :=
  if x.val < k ∧ z.val = (x.val + 1) % k then 0
  else if x.val < k ∧ z.val = (x.val + k - 1) % k then 1 else 2 + z.val

private def prefs {n : ℕ} (k : ℕ) (x : Fin n) : StrictTotalOrder (Fin n) where
  lt a b := scores k x a < scores k x b
  irrefl _ := Nat.lt_irrefl _
  trans := Nat.lt_trans
  total h := by
    apply lt_or_gt_of_ne; intro eq; apply h; apply Fin.ext
    unfold scores at eq; split_ifs at eq <;> omega

private def alternate : Pairing (Fin 4) where
  mate := ![1, 0, 3, 2]
  twice := by intro x; fin_cases x <;> rfl
  different := by decide

example : Stable (prefs 4) alternate := by
  change ∀ a b : Fin 4, ¬ (a ≠ b ∧ alternate.mate a ≠ b ∧
    scores 4 a b < scores 4 a (alternate.mate a) ∧ scores 4 b a < scores 4 b (alternate.mate b))
  decide

private def five (i : ℕ) : Fin 6 := ⟨i % 5, by omega⟩

example (M : Pairing (Fin 6)) : ∃ i < 5, Blocks (prefs 5) M (five i) (five (i + 1)) := by
  apply odd_ring_blocker (k := 5) (v := five) _ _ (by decide) rfl rfl
  intro t ht
  have facts : ∀ i : Fin 5,
      let a := five i; let b := five (i.val + 1); let c := five (i.val + 2)
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (∀ z, z ≠ a → z ≠ b → scores 5 a b < scores 5 a z) ∧
        ∀ z, z ≠ b → z ≠ a → z ≠ c → scores 5 b a < scores 5 b z := by decide
  obtain ⟨ab, bc, ac, one, two⟩ := facts ⟨t, ht⟩
  exact ⟨ab, bc, ac, one, two⟩

example : Blocks triangleProfile (reversePairing 2) 2 0 := by
  unfold Blocks; simp only [triangleProfile]; decide

end MathlibExtTest.GameTheory.Matching.RoommateObstruction
