/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionPrecedenceWeightedCompletionMemNP

/-!
# Tests for NP membership of weighted completion with precedence
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion

private def validInstance : PrecedenceWeightedCompletionInstance :=
  ([(2, 3), (5, 4)], [(0, 1)], 34)

private theorem accepts_valid :
    precedenceWeightedCompletionDec (bitEncode validInstance) = true := by
  simp only [precedenceWeightedCompletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, [0, 1], ?_, ?_, ?_⟩
  · intro e he
    simp [validInstance] at he
    subst e
    decide
  · exact List.Perm.refl _
  · intro e he
    simp [validInstance] at he
    subst e
    decide
  · decide

private def malformedInstance : PrecedenceWeightedCompletionInstance :=
  ([(2, 3), (5, 4)], [(0, 0)], 34)

private theorem rejects_malformed :
    precedenceWeightedCompletionDec (bitEncode malformedInstance) = false := by
  simp only [precedenceWeightedCompletionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  intro h
  have hh := (h.1 (0, 0) (by simp [malformedInstance])).2.2
  exact hh rfl

private theorem rejects_undecodable : precedenceWeightedCompletionDec [] = false := by
  rfl

private def tightInstance : PrecedenceWeightedCompletionInstance :=
  ([(2, 3), (5, 4)], [(0, 1)], 33)

private theorem rejects_tight_bound :
    precedenceWeightedCompletionDec (bitEncode tightInstance) = false := by
  simp only [precedenceWeightedCompletionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, order, hp, he, hb⟩
  have hlen : order.length = 2 := hp.length_eq
  have ha : 0 ∈ order := hp.mem_iff.mpr (by decide)
  have hc : 1 ∈ order := hp.mem_iff.mpr (by decide)
  have hprec : order.idxOf 0 < order.idxOf 1 := he (0, 1) (by decide)
  have h₀ := List.idxOf_lt_length_of_mem ha
  have h₁ := List.idxOf_lt_length_of_mem hc
  have hzero : order.idxOf 0 = 0 := by omega
  have hone : order.idxOf 1 = 1 := by omega
  have hget₀ := List.getElem?_idxOf ha
  have hget₁ := List.getElem?_idxOf hc
  rw [hzero] at hget₀
  rw [hone] at hget₁
  have horder : order = [0, 1] := by
    apply List.ext_getElem?
    intro k
    rcases Nat.lt_or_ge k 2 with hk | hk
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact hget₀
      · exact hget₁
    · have hnil : order[k]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      have hnil' : ([0, 1] : List ℕ)[k]? = none := List.getElem?_eq_none_iff.mpr hk
      exact hnil.trans hnil'.symm
  subst order
  exact (by decide : ¬ WeightedCompletion tightInstance.1 [0, 1] ≤ tightInstance.2.2) hb

-- This bound would permit the reverse order, but either direction violates one of the edges.
private def cyclicInstance : PrecedenceWeightedCompletionInstance :=
  ([(2, 3), (5, 4)], [(0, 1), (1, 0)], 50)

private theorem rejects_cycle :
    precedenceWeightedCompletionDec (bitEncode cyclicInstance) = false := by
  simp only [precedenceWeightedCompletionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, order, _, he, _⟩
  have h₀ : order.idxOf 0 < order.idxOf 1 := he (0, 1) (by decide)
  have h₁ : order.idxOf 1 < order.idxOf 0 := he (1, 0) (by decide)
  omega

-- An NP witness exists for a feasible order, and every witness fails for malformed input.
example :
    ∃ p : Polynomial ℕ, ∃ R : (List Bool × List Bool) → Bool,
      MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (bitEncode validInstance).length ∧
        R (bitEncode validInstance, w) = true) ∧
      (∀ w, w.length ≤ p.eval (bitEncode malformedInstance).length →
        R (bitEncode malformedInstance, w) = false) ∧
      (∀ w, w.length ≤ p.eval (bitEncode tightInstance).length →
        R (bitEncode tightInstance, w) = false) ∧
      (∀ w, w.length ≤ p.eval (bitEncode cyclicInstance).length →
        R (bitEncode cyclicInstance, w) = false) ∧
      (∀ w, w.length ≤ p.eval 0 → R ([], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := precedenceWeightedCompletion_mem_NP
  have rejects (x : List Bool) (hx : precedenceWeightedCompletionDec x = false)
      (w : List Bool) (hw : w.length ≤ p.eval x.length) : R (x, w) = false := by
    cases hr : R (x, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [hx] at ha
      contradiction
  exact ⟨p, R, hR, (h _).mp accepts_valid, rejects _ rejects_malformed,
    rejects _ rejects_tight_bound, rejects _ rejects_cycle, rejects _ rejects_undecodable⟩
