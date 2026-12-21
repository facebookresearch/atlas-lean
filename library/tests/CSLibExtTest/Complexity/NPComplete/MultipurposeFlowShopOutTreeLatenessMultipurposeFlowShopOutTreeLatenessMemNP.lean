/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLatenessMultipurposeFlowShopOutTreeLatenessMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for out-tree flow-shop NP membership
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness

open BitstringEncoding ComplexityTheory
open MultipurposeFlowShopPrecedenceMakespan
  (StagesWellFormed PrecedenceWellFormed Prec IsPrecedenceSchedule completionTime)

private abbrev exampleInstance (k : ℕ) : MultipurposeFlowShopOutTreeLatenessInstance :=
  (2, [[0], [1]], [(0, 1), (1, 0)], [(0, 1)], (k, 2))

private theorem example_wellFormed (k : ℕ) : WellFormed (exampleInstance k) := by
  refine ⟨?_, by simp, ?_, ?_⟩
  · simp [StagesWellFormed]
  · refine ⟨by simp, { irrefl := ?_, trans := ?_ }⟩
    · intro j
      fin_cases j <;> simp [Prec]
    · intro a b c hab hbc
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp_all [Prec]
  · intro j a b ha hb
    have ha' := ha.1
    have hb' := hb.1
    change (a.val, j.val) ∈ [(0, 1)] at ha'
    change (b.val, j.val) ∈ [(0, 1)] at hb'
    simp only [List.mem_singleton, Prod.mk.injEq] at ha' hb'
    exact Fin.ext (ha'.1.trans hb'.1.symm)

private theorem example_feasible :
    MultipurposeFlowShopOutTreeLatenessFeasible (exampleInstance 5) := by
  let σ (j : Job (exampleInstance 5)) (s : Stage (exampleInstance 5)) := 2 * j.val + s.val
  let a (_ : Job (exampleInstance 5)) (s : Stage (exampleInstance 5)) :
      Fin (exampleInstance 5).1 := ⟨s.val, s.isLt⟩
  refine ⟨σ, a, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro j s
    fin_cases s <;> decide
  · intro j s hs
    change 2 * j.val + s.val + 1 ≤ 2 * j.val + (s.val + 1)
    omega
  · intro j s k t hne hm
    have hst : s = t := Fin.ext (congrArg Fin.val hm)
    subst t
    have hjk : j.val ≠ k.val := fun h => hne (by rw [Fin.ext h])
    apply Finset.disjoint_left.mpr
    intro r hj hk
    simp only [Finset.mem_Ico, σ] at hj hk
    omega
  · intro j k h t
    change (j.val, k.val) ∈ [(0, 1)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    apply Finset.sup_le
    intro s _
    change 2 * j.val + s.val + 1 ≤ 2 * k.val + t.val
    have hs : s.val < 2 := s.isLt
    omega
  · intro j
    have h : completionTime (fun _ _ => 1) σ j ≤ 2 * j.val + 2 := by
      apply Finset.sup_le
      intro s _
      change 2 * j.val + s.val + 1 ≤ 2 * j.val + 2
      have hs : s.val < 2 := s.isLt
      omega
    have hd : dueDate (exampleInstance 5) j = (2 * j.val : ℤ) - 1 := by
      fin_cases j <;> decide
    rw [hd]
    change (completionTime (fun _ _ => 1) σ j : ℤ) - (2 * (j.val : ℤ) - 1) ≤ 3
    omega

private theorem tighter_bound_rejects :
    ¬ MultipurposeFlowShopOutTreeLatenessFeasible (exampleInstance 4) := by
  rintro ⟨σ, _, hs, hl⟩
  have hstep := hs.1.2.1 (0 : Job (exampleInstance 4)) (0 : Stage (exampleInstance 4))
    (by decide : (0 : Stage (exampleInstance 4)).val + 1 < (exampleInstance 4).2.1.length)
  have hcomp : σ 0 1 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 1)
  have hlate := hl (0 : Job (exampleInstance 4))
  change (completionTime (fun _ _ => 1) σ 0 : ℤ) - (-1 : ℤ) ≤ 2 at hlate
  change σ 0 0 + 1 ≤ σ 0 1 at hstep
  omega

private abbrev twoParents : MultipurposeFlowShopOutTreeLatenessInstance :=
  (2, [[0], [1]], [(0, 1), (1, 0), (2, 0)], [(0, 2), (1, 2)], (10, 2))

private theorem twoParents_malformed : ¬ WellFormed twoParents := by
  intro h
  have h₀ : ImmediatePredecessor twoParents 0 2 := by
    refine ⟨by simp [Prec, twoParents], ?_⟩
    intro j
    fin_cases j <;> simp [Prec, twoParents]
  have h₁ : ImmediatePredecessor twoParents 1 2 := by
    refine ⟨by simp [Prec, twoParents], ?_⟩
    intro j
    fin_cases j <;> simp [Prec, twoParents]
  exact (by decide : (0 : Job twoParents) ≠ 1) (h.2.2.2 2 0 1 h₀ h₁)

example : ∃ (p : Polynomial ℕ) (verify : (List Bool × List Bool) → Bool),
    IsPolyTime verify ∧
      (∃ w, w.length ≤ p.eval (bitEncode (exampleInstance 5)).length ∧
        verify (bitEncode (exampleInstance 5), w) = true) ∧
      (∀ w, w.length ≤ p.eval (bitEncode (exampleInstance 4)).length →
        verify (bitEncode (exampleInstance 4), w) = false) ∧
      (∀ w, w.length ≤ p.eval (bitEncode twoParents).length →
        verify (bitEncode twoParents, w) = false) ∧
      (∀ w, w.length ≤ p.eval [true].length → verify ([true], w) = false) := by
  classical
  obtain ⟨p, verify, hp, hs⟩ := multipurposeFlowShopOutTreeLateness_mem_NP
  refine ⟨p, verify, hp, (hs _).mp ?_, ?_, ?_, ?_⟩
  · simp [multipurposeFlowShopOutTreeLatenessDec, example_wellFormed, example_feasible]
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro h
    have hd := (hs _).mpr ⟨w, hw, h⟩
    simp [multipurposeFlowShopOutTreeLatenessDec, tighter_bound_rejects] at hd
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro h
    have hd := (hs _).mpr ⟨w, hw, h⟩
    simp [multipurposeFlowShopOutTreeLatenessDec, twoParents_malformed] at hd
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro h
    have hd := (hs [true]).mpr ⟨w, hw, h⟩
    change false = true at hd
    cases hd

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness
