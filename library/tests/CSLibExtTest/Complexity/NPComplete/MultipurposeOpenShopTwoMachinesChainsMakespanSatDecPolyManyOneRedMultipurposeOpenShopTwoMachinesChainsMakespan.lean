/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespanSatDecPolyManyOneRedMultipurposeOpenShopTwoMachinesChainsMakespan

/-! # Tests for the SAT reduction to two-machine open-shop makespan -/

open MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan

example : ¬ WellFormed ((1, [[0]], [[2], [3]], 5), []) := by
  simp [WellFormed]

open Cslib.CookLevin
open MetaMathlibExt.ComplexityTheory

private theorem sat_encoded (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  have he : IsSATEncoded (encodeCNF φ) ↔ CNFSat φ := by
    constructor
    · rintro ⟨ψ, hψ, hsat⟩
      have h : ψ = φ := encodeCNF_injective hψ
      subst ψ
      exact hsat
    · intro h
      exact ⟨φ, rfl, h⟩
  by_cases h : CNFSat φ
  · have hh := he.mpr h
    simp [satDec, SATLang, hh, h]
  · have hh : ¬ IsSATEncoded (encodeCNF φ) := fun hh => h (he.mp hh)
    simp [satDec, SATLang, hh, h]

private theorem sat_positive :
    satDec (encodeCNF [[(0, true), (1, false)], [(1, true)]]) = true := by
  apply (sat_encoded _).mpr
  refine ⟨fun _ => true, ?_⟩
  intro C hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem sat_negative : satDec (encodeCNF [[(0, true)], [(0, false)]]) = false := by
  rw [Bool.eq_false_iff, ne_eq, sat_encoded]
  rintro ⟨v, hv⟩
  have ht := hv [(0, true)] (by simp)
  have hf := hv [(0, false)] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht hf
  obtain ⟨x, b, ⟨rfl, rfl⟩, ht⟩ := ht
  obtain ⟨x, b, ⟨rfl, rfl⟩, hf⟩ := hf
  simp [ht] at hf

private theorem sat_malformed : satDec [] = false := by
  have hn : ¬ IsSATEncoded [] := by
    rintro ⟨φ, h, _⟩
    have hl := congrArg List.length h
    simp only [encodeCNF, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at hl
    omega
  simp [satDec, SATLang, hn]

example : ∃ f : List Bool → List Bool,
    IsPolyTime f ∧
      multipurposeOpenShopTwoMachinesChainsMakespanDec
        (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
      multipurposeOpenShopTwoMachinesChainsMakespanDec
        (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      multipurposeOpenShopTwoMachinesChainsMakespanDec (f []) = false := by
  obtain ⟨f, hf, hc⟩ := satDec_polyManyOneRed_multipurposeOpenShopTwoMachinesChainsMakespan
  exact ⟨f, hf, (hc _).symm.trans sat_positive, (hc _).symm.trans sat_negative,
    (hc []).symm.trans sat_malformed⟩

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ φ : CNF, multipurposeOpenShopTwoMachinesChainsMakespanDec (f (encodeCNF φ)) = true ↔
      CNFSat φ := by
  obtain ⟨f, hf, hc⟩ := satDec_polyManyOneRed_multipurposeOpenShopTwoMachinesChainsMakespan
  refine ⟨f, hf, fun φ => ?_⟩
  rw [← hc]
  exact sat_encoded φ
