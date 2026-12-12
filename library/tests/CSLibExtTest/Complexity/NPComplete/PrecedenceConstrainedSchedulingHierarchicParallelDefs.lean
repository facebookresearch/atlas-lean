/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallelDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallel

open PrecedenceConstrainedScheduling
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PrecedenceConstrainedSchedulingInstance) :
    precedenceConstrainedSchedulingHierarchicParallelDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  simp [precedenceConstrainedSchedulingHierarchicParallelDec, bitDecode_bitEncode]

/-- Arcs that increase the task index and never chain admit no cycle, so they give a strict
order. -/
private theorem strictOrder_of_lt (i : PrecedenceConstrainedSchedulingInstance)
    (h : ∀ a ∈ i.2.2.1, a.1 < a.2) (h2 : ∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.2 ≠ b.1) :
    IsStrictOrder (Task i) (Prec i) where
  irrefl _ ha := absurd (h _ ha) (lt_irrefl _)
  trans _ _ _ hab hbc := absurd rfl (h2 _ hab _ hbc)

/-- At most one of two unit tasks runs at any time when they start at `0` and `1`. -/
private theorem staggered (m : ℕ) (arcs : List (ℕ × ℕ)) (D u : ℕ) :
    (running ([1, 1], m, arcs, D) ![0, 1] u).card ≤ 1 := by
  show (running ([1, 1], 0, [], 0) ![0, 1] u).card ≤ 1
  by_cases hu : u ≤ 1
  · interval_cases u <;> decide
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)).trans_le
      (Nat.zero_le _)
    fin_cases t <;> simp [taskLength] <;> omega

/-- The chain `0 < 1` of unit tasks on `m > 0` processors is well formed for every `D > 0`. -/
private theorem chain_wf (m D : ℕ) (hm : 0 < m) (hD : 0 < D) :
    PrecedenceConstrainedScheduling.WellFormed ([1, 1], m, [(0, 1)], D) :=
  ⟨by simp, hm, by simp, strictOrder_of_lt _ (by simp) (by simp), hD⟩

/-- The chain runs at times `0` and `1` on one processor and ends by `2`. -/
private theorem chain_two (D : ℕ) (hD : 2 ≤ D) :
    PrecedenceConstrainedSchedulingFeasible ([1, 1], 1, [(0, 1)], D) :=
  ⟨![0, 1], staggered _ _ _, fun t => by fin_cases t <;> simp [taskLength] <;> omega,
    fun t t' h => by fin_cases t <;> fin_cases t' <;> simp_all [Prec, taskLength]⟩

/-- With deadline `1` both tasks start at `0`, so task `1` does not follow task `0`. -/
private theorem chain_one : ¬ PrecedenceConstrainedSchedulingFeasible ([1, 1], 1, [(0, 1)], 1) := by
  rintro ⟨σ, -, hD, hP⟩
  have h := hP 0 1 (by simp [Prec])
  have e := hD 1
  simp [taskLength] at h e
  omega

/-- Rule (i) on two nodes gives the chain `0 < 1`. -/
private theorem chain_hpg (m D : ℕ) : IsHierarchicParallel ([1, 1], m, [(0, 1)], D) :=
  ⟨.series .node .node, Equiv.refl _, by
    show ∀ a b : Fin 2, ((a : ℕ), (b : ℕ)) ∈ [(0, 1)] ↔
      (HPG.series .node .node).before a b = true
    decide⟩

/-- The chain on one processor with deadline `2` is accepted. -/
example : precedenceConstrainedSchedulingHierarchicParallelDec
    (bitEncode (([1, 1], 1, [(0, 1)], 2) :
    PrecedenceConstrainedSchedulingInstance)) = true := by
  have hw : WellFormed (([1, 1], 1, [(0, 1)], 2) : PrecedenceConstrainedSchedulingInstance) :=
    ⟨chain_wf 1 2 Nat.one_pos (by decide), chain_hpg 1 2⟩
  simp [precedenceConstrainedSchedulingHierarchicParallelDec, bitDecode_bitEncode, hw,
    chain_two 2 (by decide)]

/-- With deadline `1` both tasks start at `0`, so the well-formed chain is rejected. -/
example : WellFormed (([1, 1], 1, [(0, 1)], 1) : PrecedenceConstrainedSchedulingInstance) ∧
    precedenceConstrainedSchedulingHierarchicParallelDec (bitEncode (([1, 1], 1, [(0, 1)], 1) :
      PrecedenceConstrainedSchedulingInstance)) = false :=
  ⟨⟨chain_wf 1 1 Nat.one_pos Nat.one_pos, chain_hpg 1 1⟩, by
    simp [precedenceConstrainedSchedulingHierarchicParallelDec, bitDecode_bitEncode, chain_one]⟩

/-- Rule (ii) with one middle part orders top `0` before middle `1` before bottom `2`. -/
example : (HPG.diamond .node (.one .node) .node).size = 3 ∧
    (HPG.diamond .node (.one .node) .node).before 0 1 = true ∧
    (HPG.diamond .node (.one .node) .node).before 0 2 = true ∧
    (HPG.diamond .node (.one .node) .node).before 1 2 = true ∧
    (HPG.diamond .node (.one .node) .node).before 1 0 = false := by
  decide

/-- Different middle parts of a diamond are unordered. -/
example : (HPG.diamond .node (.cons .node (.one .node)) .node).before 1 2 = false ∧
    (HPG.diamond .node (.cons .node (.one .node)) .node).before 2 1 = false ∧
    (HPG.diamond .node (.cons .node (.one .node)) .node).before 1 3 = true := by
  decide

/-- The order is matched up to renumbering: the chain `1 < 0` is the series of two nodes after
swapping the tasks. -/
example : IsHierarchicParallel ([1, 1], 1, [(1, 0)], 2) :=
  ⟨.series .node .node, Equiv.swap 0 1, by unfold Prec; decide⟩

/-- A task of length `2` is malformed, although it alone ends by `2`. -/
example : PrecedenceConstrainedSchedulingFeasible ([2], 1, [], 2) ∧
    ¬ WellFormed (([2], 1, [], 2) : PrecedenceConstrainedSchedulingInstance) :=
  ⟨⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by simp), by unfold taskLength; decide,
    by unfold Prec; decide⟩, fun h => absurd (h.1.1 2 (by simp)) (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : precedenceConstrainedSchedulingHierarchicParallelDec [true] = false := by
  have h : bitDecode (α := PrecedenceConstrainedSchedulingInstance) [true] = none := rfl
  simp [precedenceConstrainedSchedulingHierarchicParallelDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallel
