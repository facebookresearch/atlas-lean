/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HittingSetSizeTwoSatDecPolyManyOneRedHittingSetSizeTwo

/-!
# Tests for SAT reduction to HITTING SET with subsets of size at most two

The tests cover the polynomial-time witness and preservation on accepted and rejected strings,
and check concrete hitting-set instances with two-element and singleton subsets.
-/

open MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo
open MetaMathlibExt.Complexity.NPComplete.HittingSet
open MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ φ : CNF, satDec (encodeCNF φ) = hittingSetSizeTwoDec (f (encodeCNF φ))) ∧
    (∀ x : List Bool, satDec x = false → hittingSetSizeTwoDec (f x) = false) ∧
    (∀ x : List Bool, satDec x = true → hittingSetSizeTwoDec (f x) = true) := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_hittingSetSizeTwo
  exact ⟨f, hf, fun φ => h (encodeCNF φ), fun x hx => (h x).symm.trans hx,
    fun x hx => (h x).symm.trans hx⟩

private lemma sat_encoded (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  simp [satDec, SATLang, IsSATEncoded, encodeCNF_injective.eq_iff]

private lemma sat_positive : satDec (encodeCNF
    [[(0, true), (1, false)], [(0, false), (1, false)]]) = true := by
  apply (sat_encoded _).mpr
  refine ⟨fun _ => false, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨1, false, by simp, rfl⟩

private lemma sat_negative : satDec (encodeCNF [[(0, true)], [(0, false)]]) = false := by
  rw [Bool.eq_false_iff, ne_eq, sat_encoded]
  rintro ⟨v, h⟩
  obtain ⟨x, b, hl, hv⟩ := h [(0, true)] (by simp)
  have he : x = 0 ∧ b = true := by simpa using hl
  obtain ⟨y, d, hl', hv'⟩ := h [(0, false)] (by simp)
  have he' : y = 0 ∧ d = false := by simpa using hl'
  rw [he.1, he.2] at hv
  rw [he'.1, he'.2] at hv'
  rw [hv] at hv'
  cases hv'

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    hittingSetSizeTwoDec (f (encodeCNF
      [[(0, true), (1, false)], [(0, false), (1, false)]])) = true ∧
    hittingSetSizeTwoDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_hittingSetSizeTwo
  exact ⟨f, hf, (h _).symm.trans sat_positive, (h _).symm.trans sat_negative⟩

example : hittingSetSizeTwoDec [] = false := by
  rfl

example : MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo.WellFormed
    (3, [[0, 1], [1, 2]], 1) := by
  simp [MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo.WellFormed,
    MetaMathlibExt.Complexity.NPComplete.HittingSet.WellFormed]

example : HittingSetFeasible (3, [[0, 1], [1, 2]], 1) := by
  refine ⟨{(1 : Fin 3)}, by simp, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨1, by simp, by simp⟩

example : hittingSetSizeTwoDec (bitEncode ((3, [[0, 1], [1, 2]], 1) :
    HittingSetInstance)) = true := by
  have hw : MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo.WellFormed
      (3, [[0, 1], [1, 2]], 1) := by
    simp [MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo.WellFormed,
      MetaMathlibExt.Complexity.NPComplete.HittingSet.WellFormed]
  classical
  simp only [hittingSetSizeTwoDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨hw, {(1 : Fin 3)}, by simp, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨1, by simp, by simp⟩

example : MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo.WellFormed
    (2, [[0], [1]], 1) := by
  simp [MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo.WellFormed,
    MetaMathlibExt.Complexity.NPComplete.HittingSet.WellFormed]

example : hittingSetSizeTwoDec (bitEncode ((2, [[0], [1]], 1) :
    HittingSetInstance)) = false := by
  classical
  simp only [hittingSetSizeTwoDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, s, hcard, hmeet⟩
  have h0 : (0 : Fin 2) ∈ s := by
    obtain ⟨x, hx, h⟩ := hmeet [0] (by simp)
    have he : x = 0 := Fin.ext (by simpa using h)
    exact he ▸ hx
  have h1 : (1 : Fin 2) ∈ s := by
    obtain ⟨x, hx, h⟩ := hmeet [1] (by simp)
    have he : x = 1 := Fin.ext (by simpa using h)
    exact he ▸ hx
  have hsub : ({0, 1} : Finset (Fin 2)) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hlarge := Finset.card_le_card hsub
  have htwo : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [htwo] at hlarge
  change s.card ≤ 1 at hcard
  omega

example : hittingSetSizeTwoDec (bitEncode ((3, [[0, 1, 2]], 2) :
    HittingSetInstance)) = false := by
  classical
  simp only [hittingSetSizeTwoDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨_, hsize⟩, _⟩
  have h := hsize [0, 1, 2] (by simp)
  simp at h
