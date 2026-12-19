/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.UniversalSet
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Tests for universal sets of words

Concrete checks of `factorAt`, `IsUniversalSet` and `minUniversalSize` over small alphabets,
proved from the definitions: factors of a four-letter word, a universal set of binary words of
length `2` for windows of `2` words and a set that misses the window `010`, and the exact values
`β_2(D_{1,2}) = 2` (above the bound `σ ^ k / w = 1`), `β_2(D_{2,2}) = 3` and `β_1(D_{2,2}) = 4`.
-/

namespace MathlibExtTest.Combinatorics.Words.UniversalSet

open MetaMathlibExt.Words

@[expose] public section

/-! ### `factorAt` -/

example : factorAt (![1, 2, 3, 4] : Fin 4 → ℕ) 2 1 (by omega) = ![2, 3] := by
  funext j
  fin_cases j <;> rfl

example : factorAt (![1, 2, 3, 4] : Fin 4 → ℕ) 2 1 (by omega) ≠ ![1, 2] := by
  intro h
  have := congrFun h 0
  simp [factorAt] at this

example : factorAt (![1, 2, 3, 4] : Fin 4 → ℕ) 0 4 (by omega) = ![] := by
  funext j
  exact j.elim0

/-! ### `IsUniversalSet` -/

theorem factor0 (s : Fin 3 → Bool) : factorAt s 2 0 (by omega) = ![s 0, s 1] := by
  funext j
  fin_cases j <;> rfl

theorem factor1 (s : Fin 3 → Bool) : factorAt s 2 1 (by omega) = ![s 1, s 2] := by
  funext j
  fin_cases j <;> rfl

/-- The set `{00, 11, 01}` meets every window of three binary letters. -/
theorem isUniversalSet_two_two : IsUniversalSet 2
    ({![false, false], ![true, true], ![false, true]} : Finset (Fin 2 → Bool)) := by
  change ∀ s : Fin 3 → Bool, ∃ x, ∃ h : x + 2 ≤ 3, factorAt s 2 x h ∈ _
  intro s
  have h0 := factor0 s
  have h1 := factor1 s
  cases ha : s 0 <;> cases hb : s 1 <;> cases hc : s 2 <;>
    first
    | exact ⟨0, by omega, by rw [h0, ha, hb]; decide⟩
    | exact ⟨1, by omega, by rw [h1, hb, hc]; decide⟩

/-- The set `{00, 11}` misses both factors `01` and `10` of the window `010`. -/
theorem not_isUniversalSet_two_two :
    ¬ IsUniversalSet 2 ({![false, false], ![true, true]} : Finset (Fin 2 → Bool)) := by
  intro h
  obtain ⟨x, hx, hmem⟩ := h (![false, true, false] : Fin 3 → Bool)
  have hx' : x = 0 ∨ x = 1 := by omega
  rcases hx' with rfl | rfl
  · rw [factor0] at hmem
    revert hmem
    decide
  · rw [factor1] at hmem
    revert hmem
    decide

/-- For `w = 1` a universal set must contain every word: the empty set is not universal. -/
example : ¬ IsUniversalSet 1 (∅ : Finset (Fin 2 → Bool)) := by
  intro h
  obtain ⟨x, hx, hmem⟩ := h (![false, false] : Fin 2 → Bool)
  simp at hmem

/-! ### `minUniversalSize` -/

theorem factor_const (b : Bool) (x : ℕ) (hx : x + 1 ≤ 2 + 1 - 1) :
    factorAt (fun _ : Fin (2 + 1 - 1) => b) 1 x hx = ![b] := by
  funext j
  fin_cases j
  rfl

/-- `β_2(D_{1,2}) = 2`: every universal set for windows of two binary letters contains both
letters, and the set of both letters is universal. -/
theorem minUniversalSize_bool_two_one : minUniversalSize Bool 2 1 = 2 := by
  unfold minUniversalSize
  have huniv : IsUniversalSet 2 (Finset.univ : Finset (Fin 1 → Bool)) :=
    fun _ => ⟨0, by omega, Finset.mem_univ _⟩
  have hcard : (Finset.univ : Finset (Fin 1 → Bool)).card = 2 := by simp
  apply le_antisymm
  · exact Nat.sInf_le ⟨Finset.univ, huniv, hcard⟩
  · refine le_csInf ⟨2, Finset.univ, huniv, hcard⟩ ?_
    rintro n ⟨U, hU, rfl⟩
    have hmem : ∀ b : Bool, ![b] ∈ U := by
      intro b
      obtain ⟨x, hx, hm⟩ := hU (fun _ => b)
      rwa [factor_const] at hm
    have hsub : ({![false], ![true]} : Finset (Fin 1 → Bool)) ⊆ U := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hmem false
      · exact hmem true
    have hpair : ({![false], ![true]} : Finset (Fin 1 → Bool)).card = 2 := by decide
    exact hpair ▸ Finset.card_le_card hsub

/-- Every universal set for windows of three binary letters contains `00` and `11`. -/
theorem mem_of_constant_window (U : Finset (Fin 2 → Bool)) (hU : IsUniversalSet 2 U) (a : Bool) :
    ![a, a] ∈ U := by
  obtain ⟨x, hx, hm⟩ := hU (![a, a, a] : Fin 3 → Bool)
  have hx' : x = 0 ∨ x = 1 := by omega
  rcases hx' with rfl | rfl
  · rw [factor0] at hm
    simpa using hm
  · rw [factor1] at hm
    simpa using hm

/-- `β_2(D_{2,2}) = 3`: a universal set contains `00`, `11` and one of `01`, `10` (from the window
`010`), and `{00, 11, 01}` is universal. -/
theorem minUniversalSize_bool_two_two : minUniversalSize Bool 2 2 = 3 := by
  unfold minUniversalSize
  have h3 : ({![false, false], ![true, true], ![false, true]} :
      Finset (Fin 2 → Bool)).card = 3 := by decide
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, isUniversalSet_two_two, h3⟩
  · refine le_csInf ⟨3, _, isUniversalSet_two_two, h3⟩ ?_
    rintro n ⟨U, hU, rfl⟩
    have h00 := mem_of_constant_window U hU false
    have h11 := mem_of_constant_window U hU true
    obtain ⟨x, hx, hm⟩ := hU (![false, true, false] : Fin 3 → Bool)
    have hx' : x = 0 ∨ x = 1 := by omega
    rcases hx' with rfl | rfl
    · rw [factor0] at hm
      have hsub : ({![false, false], ![true, true], ![false, true]} :
          Finset (Fin 2 → Bool)) ⊆ U := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact h00
        · exact h11
        · simpa using hm
      exact h3 ▸ Finset.card_le_card hsub
    · rw [factor1] at hm
      have h3' : ({![false, false], ![true, true], ![true, false]} :
          Finset (Fin 2 → Bool)).card = 3 := by decide
      have hsub : ({![false, false], ![true, true], ![true, false]} :
          Finset (Fin 2 → Bool)) ⊆ U := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact h00
        · exact h11
        · simpa using hm
      exact h3' ▸ Finset.card_le_card hsub

/-- `β_1(D_{2,2}) = 4`: for windows of one word every word must belong to a universal set. -/
theorem minUniversalSize_bool_one_two : minUniversalSize Bool 1 2 = 4 := by
  unfold minUniversalSize
  have huniv : IsUniversalSet 1 (Finset.univ : Finset (Fin 2 → Bool)) :=
    fun _ => ⟨0, by omega, Finset.mem_univ _⟩
  have hcard : (Finset.univ : Finset (Fin 2 → Bool)).card = 4 := by simp
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, huniv, hcard⟩
  · refine le_csInf ⟨4, _, huniv, hcard⟩ ?_
    rintro n ⟨U, hU, rfl⟩
    have hsub : (Finset.univ : Finset (Fin 2 → Bool)) ⊆ U := by
      intro y _
      obtain ⟨x, hx, hm⟩ := hU y
      have hx0 : x = 0 := by omega
      subst hx0
      have hy : factorAt y 2 0 hx = y := by
        funext j
        fin_cases j <;> rfl
      rwa [hy] at hm
    exact hcard ▸ Finset.card_le_card hsub

/-- The value `β_2(D_{1,2}) = 2` is not the bound `σ ^ k / w = 1`. -/
example : minUniversalSize Bool 2 1 ≠ 1 := by
  rw [minUniversalSize_bool_two_one]
  decide

end

end MathlibExtTest.Combinatorics.Words.UniversalSet
