/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLatenessMultiprocessorTaskFlowShopTreeLatenessMemNP
import Mathlib.Tactic.FinCases

/-!
# Polynomial certificates for MPT flow shops with tree precedence and maximum lateness

The examples use three jobs and two stages that share a processor, with a negative lateness bound.
They exercise both forest orientations, rejection for a negative due date that no schedule can
meet, and rejection for bad framing.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLateness

open BitstringEncoding ComplexityTheory
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec UnitJobs)

private def edges (inTree : Bool) : List (ℕ × ℕ) :=
  if inTree then [(0, 2), (1, 2)] else [(0, 1), (0, 2)]

private def sample (inTree : Bool) (firstDue : ℕ × ℕ) :
    MultiprocessorTaskFlowShopTreeLatenessInstance :=
  (2, [[0, 1], [1]], [([1, 1], firstDue), ([1, 1], (7, 0)), ([1, 1], (9, 0))], edges inTree,
    (0, 1))

private theorem edge_increasing {d : Bool} {j k : Fin 3} (h : Prec (edges d) j k) :
    j < k := by
  cases d <;> fin_cases j <;> fin_cases k <;>
    first | decide | (revert h; simp [Prec, edges])

private theorem edge_no_middle {d : Bool} {j a k : Fin 3}
    (h : Prec (edges d) j a) (h' : Prec (edges d) a k) : False := by
  cases d <;> fin_cases j <;> fin_cases a <;> fin_cases k <;> revert h h' <;> simp [Prec, edges]

private theorem path_is_edge {d : Bool} {j k : Fin 3}
    (h : Relation.TransGen (Prec (edges d)) j k) : Prec (edges d) j k := by
  induction h with
  | single h => exact h
  | tail _ h ih => exact (edge_no_middle ih h).elim

private theorem sample_wellFormed (d : Bool) (r : ℕ × ℕ) : WellFormed (sample d r) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · change ([([1, 1], r), ([1, 1], (7, 0)), ([1, 1], (9, 0))] : List (List ℕ × ℕ × ℕ)) ≠ []
    simp
  · change StagesWellFormed 2 [[0, 1], [1]]
    simp [StagesWellFormed]
  · change ∀ m ∈ ([[0, 1], [1]] : List (List ℕ)), m ≠ []
    simp
  · change UnitJobs 2 [[1, 1], [1, 1], [1, 1]]
    simp [UnitJobs]
  · change ∀ a ∈ edges d, a.1 < 3 ∧ a.2 < 3
    cases d <;> simp [edges]
  · change ∀ j : Fin 3, ¬ Relation.TransGen (Prec (edges d)) j j
    exact fun j h => (lt_irrefl j) (edge_increasing (path_is_edge h))
  · cases d
    · right
      intro j a b ha hb
      have ha' : Prec (edges false) a j := path_is_edge ha.1
      have hb' : Prec (edges false) b j := path_is_edge hb.1
      fin_cases j <;> fin_cases a <;> fin_cases b <;> revert ha' hb' <;> simp [Prec, edges]
    · left
      intro j a b ha hb
      have ha' : Prec (edges true) j a := path_is_edge ha.1
      have hb' : Prec (edges true) j b := path_is_edge hb.1
      fin_cases j <;> fin_cases a <;> fin_cases b <;> revert ha' hb' <;> simp [Prec, edges]

private def serial (j : Fin 3) (s : Fin 2) : ℕ := 2 * j.val + 2 + s.val

private theorem sample_feasible (d : Bool) :
    MultiprocessorTaskFlowShopTreeLatenessFeasible (sample d (5, 0)) := by
  refine ⟨serial, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro j s hs
    change 2 * j.val + 2 + s.val + 1 ≤ 2 * j.val + 2 + (s.val + 1)
    omega
  · intro j s k t hn _
    apply Finset.disjoint_left.mpr
    intro u hu hv
    simp only [Finset.mem_Ico] at hu hv
    have hs : s.val < 2 := s.isLt
    have ht : t.val < 2 := t.isLt
    change serial j s ≤ u ∧ u < serial j s + 1 at hu
    change serial k t ≤ u ∧ u < serial k t + 1 at hv
    unfold serial at hu hv
    have hjk : j = k := Fin.ext (by omega)
    have hst : s = t := Fin.ext (by omega)
    exact hn (by rw [hjk, hst])
  · intro j k he t
    unfold completionTime
    apply Finset.sup_le_iff.mpr
    intro s _
    have hjk : j.val < k.val := edge_increasing he
    have hs : s.val < 2 := s.isLt
    change serial j s + 1 ≤ serial k t
    unfold serial
    omega
  · intro j
    unfold completionTime dueDate bound
    cases d <;> fin_cases j <;> decide

private theorem early_due_infeasible :
    ¬ MultiprocessorTaskFlowShopTreeLatenessFeasible (sample false (0, 3)) := by
  rintro ⟨σ, -, hb⟩
  let j₀ : Fin (sample false (0, 3)).2.2.1.length := ⟨0, by decide⟩
  have h := hb j₀
  have hd : dueDate (sample false (0, 3)) j₀ = -3 := rfl
  have hk : bound (sample false (0, 3)) = -1 := rfl
  rw [hd, hk] at h
  omega

private theorem sample_accepted (d : Bool) :
    multiprocessorTaskFlowShopTreeLatenessDec (bitEncode (sample d (5, 0))) := by
  classical
  simpa [multiprocessorTaskFlowShopTreeLatenessDec, bitDecode_bitEncode] using
    And.intro (sample_wellFormed d (5, 0)) (sample_feasible d)

private theorem early_due_rejected :
    ¬ multiprocessorTaskFlowShopTreeLatenessDec (bitEncode (sample false (0, 3))) := by
  classical
  simpa [multiprocessorTaskFlowShopTreeLatenessDec, bitDecode_bitEncode] using
    fun (h : WellFormed (sample false (0, 3)) ∧
      MultiprocessorTaskFlowShopTreeLatenessFeasible (sample false (0, 3))) =>
        early_due_infeasible h.2

private theorem missing_frame_rejected : ¬ multiprocessorTaskFlowShopTreeLatenessDec [] :=
  by decide

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ d, ∃ w, w.length ≤ p.eval (bitEncode (sample d (5, 0))).length ∧
      R (bitEncode (sample d (5, 0)), w)) ∧
    (∀ w, w.length ≤ p.eval (bitEncode (sample false (0, 3))).length →
      ¬ R (bitEncode (sample false (0, 3)), w)) ∧
    (∀ w, w.length ≤ p.eval 0 → ¬ R ([], w)) := by
  obtain ⟨p, R, hpoly, h⟩ := multiprocessorTaskFlowShopTreeLateness_mem_NP
  refine ⟨p, R, hpoly, fun d => (h _).mp (sample_accepted d), ?_, ?_⟩
  · intro w hw hR
    exact early_due_rejected ((h _).mpr ⟨w, hw, hR⟩)
  · intro w hw hR
    exact missing_frame_rejected ((h []).mpr ⟨w, hw, hR⟩)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLateness
