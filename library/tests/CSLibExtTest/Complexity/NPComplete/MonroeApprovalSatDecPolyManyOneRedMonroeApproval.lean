/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MonroeApprovalSatDecPolyManyOneRedMonroeApproval

/-! # Tests for the reduction from SAT to approval Monroe -/

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MonroeApproval

private def satisfiable : CNF := [[(0, true), (1, false)], [(1, true), (0, false)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

private def repeatedContradiction : CNF := [[(0, true), (0, true)], [(0, false)]]

private theorem rejects_contradiction {φ : CNF}
    (hp : [(0, true)] ∈ φ ∨ [(0, true), (0, true)] ∈ φ)
    (hn : [(0, false)] ∈ φ) : satDec (encodeCNF φ) = false := by
  rw [satDec, ite_eq_right]
  rintro ⟨ψ, he, v, hv⟩
  have hψ : ψ = φ := encodeCNF_injective he
  subst ψ
  obtain ⟨y, b, hb, hy⟩ := hv _ hn
  have hfalse : v 0 = false := by
    simp only [List.mem_singleton, Prod.mk.injEq] at hb
    simpa [hb.1, hb.2] using hy
  rcases hp with hp | hp
  · obtain ⟨x, c, hc, hx⟩ := hv _ hp
    simp only [List.mem_singleton, Prod.mk.injEq] at hc
    simp [hc.1, hc.2, hfalse] at hx
  · obtain ⟨x, c, hc, hx⟩ := hv _ hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self, Prod.mk.injEq] at hc
    simp [hc.1, hc.2, hfalse] at hx

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    monroeApprovalDec (f (encodeCNF satisfiable)) = true ∧
    monroeApprovalDec (f (encodeCNF [[(0, false)]])) = true ∧
    monroeApprovalDec (f (encodeCNF contradictory)) = false ∧
    monroeApprovalDec (f (encodeCNF repeatedContradiction)) = false ∧
    monroeApprovalDec (f (encodeCNF [[]])) = false ∧
    monroeApprovalDec (f []) = false := by
  obtain ⟨f, htime, hcorrect⟩ := satDec_polyManyOneRed_monroeApproval
  refine ⟨f, htime, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcorrect, satDec, ite_eq_left]
    refine ⟨satisfiable, rfl, fun _ => true, ?_⟩
    intro C hC
    simp [satisfiable] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← hcorrect, satDec, ite_eq_left]
    exact ⟨[[(0, false)]], rfl, fun _ => false, fun C hC => by
      have h : C = [(0, false)] := by simpa using hC
      subst C
      exact ⟨0, false, by simp, rfl⟩⟩
  · rw [← hcorrect]
    exact rejects_contradiction (by simp [contradictory]) (by simp [contradictory])
  · rw [← hcorrect]
    exact rejects_contradiction (by simp [repeatedContradiction])
      (by simp [repeatedContradiction])
  · rw [← hcorrect, satDec, ite_eq_right]
    rintro ⟨φ, h, v, hv⟩
    have hφ : φ = [[]] := encodeCNF_injective h
    subst φ
    obtain ⟨x, b, hb, _⟩ := hv [] (by simp)
    exact List.not_mem_nil hb
  · rw [← hcorrect, satDec, ite_eq_right]
    rintro ⟨φ, h, _⟩
    have hlen := congrArg List.length h
    rw [encodeCNF_length, List.length_nil] at hlen
    omega
