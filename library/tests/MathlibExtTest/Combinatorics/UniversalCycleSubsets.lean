/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.UniversalCycleSubsets
import Mathlib.Data.Fintype.Powerset

/-!
# Cyclic windows, wraparound and the asymptotic existence theorem
-/

namespace MathlibExtTest.Combinatorics.UniversalCycleSubsets

open MathlibExt.Combinatorics.UniversalCycleSubsetsWanted

-- Each example uses a closed window function so the computation does not depend on
-- a local proof that the number of starts is positive.
private def cyclic (n k : ℕ) [NeZero n] (i : Fin n) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin k ↦ Fin.ofNat n (i.val + j.val)

-- All three pairs occur, including the last-to-first pair.
example : IsUniversalCycle 3 2 (fun i ↦ ⟨i.val, i.isLt⟩) := by
  intro h
  change (∀ i, (cyclic 3 2 i).card = 2) ∧ ∀ S, S.card = 2 → ∃! i, cyclic 3 2 i = S
  unfold ExistsUnique
  decide

-- All singletons, with no change of alphabet between windows.
example : IsUniversalCycle 4 1 (fun i ↦ ⟨i.val, i.isLt⟩) := by
  intro h
  change (∀ i, (cyclic 4 1 i).card = 1) ∧ ∀ S, S.card = 1 → ∃! i, cyclic 4 1 i = S
  unfold ExistsUnique
  decide

-- On the same three-letter cycle, repeating the first letter destroys universality.
example : ¬IsUniversalCycle 3 2 (fun _ ↦ 0) := by
  intro h
  have bad := (h (by decide)).1 ⟨0,by decide⟩
  revert bad
  decide

-- Apply the actual theorem on an infinite admissible sequence of sizes. On each such
-- cycle the prescribed triple occurs exactly once, even if its occurrence wraps.
example : ∃ M : ℕ, ∀ m ≥ M, let n := 6*m+1
    ∃ c : Fin (n.choose 3) → Fin n, IsUniversalCycle n 3 c ∧
      ∀ (x y z : Fin n), x ≠ y → x ≠ z → y ≠ z → ∃! i : Fin (n.choose 3),
        Finset.univ.image (fun j : Fin 3 ↦ c ⟨(i.val+j.val) % n.choose 3,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (fun no ↦ (Fin.elim0 (no ▸ i))))⟩) = {x,y,z} := by
  obtain ⟨N,go⟩ := conjecture_holds 3
  refine ⟨max 1 N,?_⟩; intro m big n
  have div : 3 ∣ (n-1).choose (3-1) := by
    change 3 ∣ (6*m).choose 2
    have id := Nat.choose_mul (n := 6*m) (k := 2) (s := 1) (by decide)
    have eq : (6*m).choose 2 * 2 = 6*m*((6*m-1).choose 1) := by simpa using id
    refine ⟨m * ((6*m-1).choose 1),?_⟩
    rw [Nat.mul_assoc] at eq
    omega
  obtain ⟨c,ok⟩ := go n (by dsimp only [n]; omega) div
  refine ⟨c,ok,?_⟩; intro x y z xy xz yz
  have pos := Nat.choose_pos (show 3 ≤ n by dsimp only [n]; omega)
  apply (ok pos).2
  simp [xy,xz,yz]

-- At rank one every letter appears at exactly one position of the resulting word.
example : ∃ N : ℕ, ∀ n ≥ N, ∃ c : Fin (n.choose 1) → Fin n,
    ∀ v : Fin n, ∃! i, c i = v := by
  obtain ⟨N,go⟩ := conjecture_holds 1
  refine ⟨max N 1,?_⟩; intro n hn
  obtain ⟨c,ok⟩ := go n (by omega) (one_dvd _)
  have pos : 0 < n.choose 1 := by rw [Nat.choose_one_right]; omega
  refine ⟨c,fun v ↦ ?_⟩
  have same (i : Fin (n.choose 1)) : (Finset.univ.image fun j : Fin 1 ↦
      c ⟨(i.val+j.val) % n.choose 1,Nat.mod_lt _ pos⟩) = {c i} := by
    ext z; simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
    have atZero : (⟨(i.val + (0 : Fin 1).val) % n.choose 1,Nat.mod_lt _ pos⟩ :
        Fin (n.choose 1)) = i := Fin.ext (by
      change (i.val + 0) % n.choose 1 = i.val; rw [Nat.add_zero,Nat.mod_eq_of_lt i.isLt])
    constructor
    · rintro ⟨j,h⟩; have hj : j = 0 := Subsingleton.elim ..
      subst j; exact h.symm.trans (congrArg c atZero)
    · rintro rfl; exact ⟨0,congrArg c atZero⟩
  simpa only [same,Finset.singleton_inj] using (ok pos).2 {v} (Finset.card_singleton _)

end MathlibExtTest.Combinatorics.UniversalCycleSubsets
