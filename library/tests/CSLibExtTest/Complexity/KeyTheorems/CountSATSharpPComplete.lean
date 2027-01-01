/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.KeyTheorems.CountSATSharpPComplete

/-!
# Tests for `#SAT` `#P`-completeness

Checks membership, hardness, degenerate encodings (empty bitstring, zero variables, out-of-range
variable indices, empty clause), and small concrete counts of `countSatFun`.
-/

namespace CSLibExtTest.Complexity.KeyTheorems.CountSATSharpPComplete

open Cslib.Complexity.Classes Cslib.Logic.LegacyPL
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.CountSATSharpPComplete

-- `#SAT` is `#P`-complete and therefore lies in `#P`.
example : SharpPComplete countSatFun := count_sat_sharpP_complete

example : countSatFun ∈ SharpP := count_sat_sharpP_complete.1

-- Any function in `#P` reduces to `countSatFun` via a polynomial-time oracle machine.
example {g : List Bool → ℕ} (hg : g ∈ SharpP) :
    ∃ p q : Polynomial ℕ,
      ∃ nextQ : List Bool × List (List Bool × ℕ) → List Bool,
      ∃ final : List Bool × List (List Bool × ℕ) → ℕ,
      MetaMathlibExt.ComplexityTheory.IsPolyTime nextQ ∧
      MetaMathlibExt.ComplexityTheory.IsPolyTime final ∧
      ∀ x, g x = evalOracle (q.eval x.length) nextQ final countSatFun x (p.eval x.length) [] :=
  count_sat_sharpP_complete.2 g hg

-- Degenerate case: malformed input (empty bitstring) gives 0.
example : countSatFun [] = 0 := by
  unfold countSatFun
  have h : bitDecode (α := List Bool × CNF) [] = none := by decide
  rw [h]

-- Degenerate case: 0 variables with the empty CNF has 1 satisfying assignment (the empty map).
example : countSatFun (bitEncode (([] : List Bool), ([] : CNF))) = 1 := by
  unfold countSatFun
  rw [bitDecode_bitEncode]
  have hset : {a : Fin 0 → Bool |
      CNF.Satisfies (fun v => if h : v < 0 then a ⟨v, h⟩ else false) ([] : CNF)} = Set.univ := by
    ext a
    simp [CNF.satisfies_def]
  have hcard : ({a : Fin 0 → Bool |
      CNF.Satisfies (fun v => if h : v < 0 then a ⟨v, h⟩ else false) ([] : CNF)}).ncard = 1 := by
    rw [hset, Set.ncard_univ]
    simp
  change (if ∀ clause ∈ ([] : CNF), ∀ l ∈ clause, l.1 < 0 then _ else 0) = 1
  have hb : ∀ clause ∈ ([] : CNF), ∀ l ∈ clause, l.1 < 0 := by decide
  rw [ite_eq_left hb]
  exact hcard

-- Degenerate case: an out-of-range variable index gives 0.
example : countSatFun (bitEncode ([false], ([[(1, true)]] : CNF))) = 0 := by
  unfold countSatFun
  rw [bitDecode_bitEncode]
  simp

-- Degenerate case: a CNF containing the empty clause is unsatisfiable and gives 0.
example : countSatFun (bitEncode ([false], ([[]] : CNF))) = 0 := by
  unfold countSatFun
  rw [bitDecode_bitEncode]
  have hset : {a : Fin 1 → Bool |
      CNF.Satisfies (fun v => if h : v < 1 then a ⟨v, h⟩ else false) ([[]] : CNF)} = ∅ := by
    ext a
    simp [CNF.satisfies_def, CNFClause.satisfies_def]
  have hcard : ({a : Fin 1 → Bool |
      CNF.Satisfies (fun v => if h : v < 1 then a ⟨v, h⟩ else false) ([[]] : CNF)}).ncard = 0 := by
    rw [hset, Set.ncard_empty]
  change (if ∀ clause ∈ ([[]] : CNF), ∀ l ∈ clause, l.1 < 1 then _ else 0) = 0
  have hb : ∀ clause ∈ ([[]] : CNF), ∀ l ∈ clause, l.1 < 1 := by decide
  rw [ite_eq_left hb]
  exact hcard

-- Concrete 1-variable unit clause `(x₀)` has exactly 1 satisfying assignment.
example : countSatFun (bitEncode ([false], ([[(0, true)]] : CNF))) = 1 := by
  unfold countSatFun
  rw [bitDecode_bitEncode]
  have hset : {a : Fin 1 → Bool |
      CNF.Satisfies (fun v => if h : v < 1 then a ⟨v, h⟩ else false) ([[(0, true)]] : CNF)} =
      {fun _ => true} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, CNF.satisfies_def, CNFClause.satisfies_def,
      List.mem_singleton, forall_eq, exists_eq_left, Nat.zero_lt_one, ↓reduceDIte]
    constructor
    · intro h
      funext i
      have hi : i = 0 := Fin.eq_zero i
      simpa [hi] using h
    · rintro rfl
      rfl
  have hcard : ({a : Fin 1 → Bool |
      CNF.Satisfies (fun v => if h : v < 1 then a ⟨v, h⟩ else false)
        ([[(0, true)]] : CNF)}).ncard = 1 := by
    rw [hset, Set.ncard_singleton]
  change (if ∀ clause ∈ ([[(0, true)]] : CNF), ∀ l ∈ clause, l.1 < 1 then _ else 0) = 1
  have hb : ∀ clause ∈ ([[(0, true)]] : CNF), ∀ l ∈ clause, l.1 < 1 := by decide
  rw [ite_eq_left hb]
  exact hcard

-- Concrete 2-variable clause `(x₀ ∨ ¬x₁)` has exactly 3 satisfying assignments.
example : countSatFun (bitEncode ([false, false], ([[(0, true), (1, false)]] : CNF))) = 3 := by
  unfold countSatFun
  rw [bitDecode_bitEncode]
  have hset : {a : Fin 2 → Bool |
      CNF.Satisfies (fun v => if h : v < 2 then a ⟨v, h⟩ else false)
        ([[(0, true), (1, false)]] : CNF)} =
      (Set.univ : Set (Fin 2 → Bool)) \ {fun i => decide (i = 1)} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · intro hsat heq
      obtain ⟨l, hl, hls⟩ := hsat [(0, true), (1, false)] List.mem_cons_self
      subst heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [CNFLiteral.Satisfies] at hls
    · intro hne clause hc
      simp only [List.mem_singleton] at hc
      subst hc
      by_cases h0 : a 0 = true
      · exact ⟨(0, true), List.mem_cons_self, by simpa [CNFLiteral.Satisfies] using h0⟩
      · by_cases h1 : a 1 = false
        · exact ⟨(1, false), List.mem_cons_of_mem _ List.mem_cons_self,
            by simpa [CNFLiteral.Satisfies] using h1⟩
        · exfalso
          apply hne
          funext i
          fin_cases i
          · cases h : a 0 <;> simp_all
          · cases h : a 1 <;> simp_all
  have hsub : ({fun i => decide (i = 1)} : Set (Fin 2 → Bool)) ⊆ Set.univ := Set.subset_univ _
  have hcard : ({a : Fin 2 → Bool |
      CNF.Satisfies (fun v => if h : v < 2 then a ⟨v, h⟩ else false)
        ([[(0, true), (1, false)]] : CNF)}).ncard = 3 := by
    rw [hset, Set.ncard_sdiff hsub, Set.ncard_univ, Set.ncard_singleton, Nat.card_fun]
    simp
  change (if ∀ clause ∈ ([[(0, true), (1, false)]] : CNF), ∀ l ∈ clause, l.1 < 2 then _ else 0) = 3
  have hb : ∀ clause ∈ ([[(0, true), (1, false)]] : CNF), ∀ l ∈ clause, l.1 < 2 := by decide
  rw [ite_eq_left hb]
  exact hcard

end CSLibExtTest.Complexity.KeyTheorems.CountSATSharpPComplete
