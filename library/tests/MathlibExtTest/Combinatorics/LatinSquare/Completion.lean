/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LatinSquare.Completion

open MetaMathlibExt

-- Extend once and then complete, with the new row still in place.
example {r n : ℕ} {L : Fin r → Fin n → Fin n} (hL : IsLatinRectangle L) (hr : r < n) :
    ∃ S : Fin n → Fin n → Fin n, IsLatinRectangle S ∧
      ∀ i j, S (i.castLE hr.le) j = L i j := by
  obtain ⟨M, hM, he⟩ := hL.hall_extension hr
  obtain ⟨S, hS, he'⟩ := hM.hall_completion hr
  exact ⟨S, hS, fun i j => (he' i.castSucc j).trans (he i j)⟩

-- At and below the threshold the count condition imposes no restriction.
example {r s n : ℕ} {L : Fin r → Fin s → Fin n} (hL : IsLatinRectangle L) (h : r + s ≤ n) :
    ∃ S : Fin n → Fin n → Fin n, IsLatinRectangle S ∧
      ∀ i j, S (i.castLE (by omega)) (j.castLE (by omega)) = L i j := by
  apply (hL.ryser_completion (by omega) (by omega)).mpr
  intro x
  rw [Nat.sub_eq_zero_of_le h]
  exact Nat.zero_le _

-- A Latin subsquare of order two omits the third symbol and cannot fit in order three.
private def block (i j : Fin 2) : Fin 3 := if i = j then 0 else 1

example : ¬ ∃ S : Fin 3 → Fin 3 → Fin 3, IsLatinRectangle S ∧
    ∀ i j, S i.castSucc j.castSucc = block i j := by
  have h : IsLatinRectangle block := by
    constructor <;> unfold Function.Injective <;> decide
  intro hs
  have hcount := (h.ryser_completion (by decide) (by decide)).mp hs 2
  revert hcount
  decide
