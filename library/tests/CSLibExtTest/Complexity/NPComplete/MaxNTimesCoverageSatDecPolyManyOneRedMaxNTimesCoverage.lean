/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaxNTimesCoverageSatDecPolyManyOneRedMaxNTimesCoverage

/-! # Concrete coverage decisions and satisfiability branches -/

open MetaMathlibExt.Complexity.NPComplete.MaxNTimesCoverage
open MetaMathlibExt.BitstringEncoding Cslib.CookLevin

private def coveredInstance : Instance := (1, [[1, 0], [0, 1]], [2, 3], 2, 5)

private def missedInstance : Instance := (2, [[1, 0], [0, 1]], [2, 3], 2, 1)

example : WellFormed coveredInstance := by
  simp [WellFormed, coveredInstance]

example : Feasible coveredInstance := by
  refine ⟨[[1, 0], [0, 1]], List.Sublist.refl _, by decide, ?_⟩
  decide

example : ¬ Feasible missedInstance := by
  rintro ⟨sub, hs, _, hw⟩
  change sub.Sublist [[1, 0], [0, 1]] at hs
  change 1 ≤ coveredWeight 2 sub [2, 3] at hw
  have hn : coveredWeight 2 sub [2, 3] = 0 := by
    simp [List.sublist_cons_iff] at hs
    rcases hs with (rfl | rfl) | ⟨r, rfl, rfl | rfl⟩ <;> decide
  rw [hn] at hw
  omega

example : maxNTimesCoverageDec (bitEncode coveredInstance) = true := by
  classical
  simp only [maxNTimesCoverageDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed, coveredInstance], by
    refine ⟨[[1, 0], [0, 1]], List.Sublist.refl _, by decide, ?_⟩
    decide⟩

example : maxNTimesCoverageDec [] = false := rfl

example : maxNTimesCoverageDec (bitEncode ((1, [[1]], [1, 1], 1, 1) : Instance)) = false := by
  classical
  simp [maxNTimesCoverageDec, WellFormed]

private theorem satisfiable : CNFSat [[(0, true)], [(0, false), (1, true)]] := by
  refine ⟨fun _ => true, ?_⟩
  intro C hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem contradictory : ¬ CNFSat [[(0, true)], [(0, false)]] := by
  rintro ⟨v, hv⟩
  have ht := hv [(0, true)] (by simp)
  have hf := hv [(0, false)] (by simp)
  simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
  obtain ⟨x, b, ⟨rfl, rfl⟩, ht⟩ := ht
  obtain ⟨x, b, ⟨rfl, rfl⟩, hf⟩ := hf
  rw [ht] at hf
  cases hf

private theorem satDec_code (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  have h : IsSATEncoded (encodeCNF φ) ↔ CNFSat φ := by
    constructor
    · rintro ⟨ψ, he, hs⟩
      exact encodeCNF_injective he ▸ hs
    · intro hs
      exact ⟨φ, rfl, hs⟩
  by_cases hx : IsSATEncoded (encodeCNF φ)
  · simp [satDec, SATLang, hx, h.mp hx]
  · simp [satDec, SATLang, hx, h.not.mp hx]

example : satDec (encodeCNF [[(0, true)], [(0, false), (1, true)]]) = true :=
  (satDec_code _).mpr satisfiable

example : satDec (encodeCNF [[(0, true)], [(0, false)]]) = false := by
  have h := (satDec_code _).not.mpr contradictory
  cases hd : satDec (encodeCNF [[(0, true)], [(0, false)]]) <;> simp_all

private theorem malformed_sat : satDec [] = false := by
  classical
  have hn : ¬ IsSATEncoded [] := by
    rintro ⟨φ, he, _⟩
    have hd := (decodeCNF_eq_some_iff [] φ).mpr he.symm
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
  simp [satDec, SATLang, hn]

private theorem reduction_branches
    (hred : Cslib.Complexity.PolyManyOneRed satDec maxNTimesCoverageDec) :
    ∃ r : List Bool → List Bool, Cslib.Complexity.IsPolyTime r ∧
      maxNTimesCoverageDec (r (encodeCNF [[(0, true)], [(0, false), (1, true)]])) = true ∧
      maxNTimesCoverageDec (r (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      maxNTimesCoverageDec (r []) = false := by
  obtain ⟨r, hp, hr⟩ := hred
  refine ⟨r, hp, ?_, ?_, ?_⟩
  · rw [← hr]
    exact (satDec_code _).mpr satisfiable
  · rw [← hr]
    have hn := (satDec_code _).not.mpr contradictory
    cases hd : satDec (encodeCNF [[(0, true)], [(0, false)]]) <;> simp_all
  · rw [← hr]
    exact malformed_sat

example : ∃ r : List Bool → List Bool, Cslib.Complexity.IsPolyTime r ∧
    maxNTimesCoverageDec (r (encodeCNF [[(0, true)], [(0, false), (1, true)]])) = true ∧
    maxNTimesCoverageDec (r (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    maxNTimesCoverageDec (r []) = false :=
  reduction_branches satDec_polyManyOneRed_maxNTimesCoverage
