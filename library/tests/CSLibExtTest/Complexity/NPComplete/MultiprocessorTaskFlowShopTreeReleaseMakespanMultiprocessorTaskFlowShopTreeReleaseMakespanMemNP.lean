/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespanMultiprocessorTaskFlowShopTreeReleaseMakespanMemNP
import Mathlib.Tactic.FinCases

/-!
# Polynomial certificates for MPT flow shops with tree precedence and release dates

A single job on disjoint machines distinguishes the flow-shop and open-shop stage checks.
The certificate examples use three jobs and two stages that share a processor. They exercise
both forest orientations and rejection for a late release date and for bad framing.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespan

open BitstringEncoding ComplexityTheory
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec UnitJobs)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)

-- With disjoint machine sets, only the within-job rule distinguishes the two shops.
-- Reversing the stages works only for the open shop; simultaneous starts fail even there.
example :
    let i : MultiprocessorTaskFlowShopTreeReleaseMakespanInstance :=
      (2, [[0], [1]], [([1, 1], 0)], [], 2)
    TreeReleaseVerifier.Schedule (· ≠ ·) i (fun _ s => 1 - s.val) ∧
      ¬ TreeReleaseVerifier.Schedule (· < ·) i (fun _ s => 1 - s.val) ∧
      ¬ TreeReleaseVerifier.Schedule (· ≠ ·) i (fun _ _ => 0) := by
  simp [TreeReleaseVerifier.Schedule, Prec, Fin.forall_fin_succ]

private def edges (inTree : Bool) : List (ℕ × ℕ) :=
  if inTree then [(0, 2), (1, 2)] else [(0, 1), (0, 2)]

private def sample (inTree : Bool) (firstRelease : ℕ) :
    MultiprocessorTaskFlowShopTreeReleaseMakespanInstance :=
  (2, [[0, 1], [1]], [([1, 1], firstRelease), ([1, 1], 4), ([1, 1], 6)], edges inTree, 8)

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

private theorem sample_wellFormed (d : Bool) (r : ℕ) : WellFormed (sample d r) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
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
    MultiprocessorTaskFlowShopTreeReleaseMakespanFeasible (sample d 2) := by
  refine ⟨serial, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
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
  · intro j s
    cases d <;> fin_cases j <;> fin_cases s <;> decide
  · intro j
    unfold completionTime
    apply Finset.sup_le_iff.mpr
    intro s _
    have hj : j.val < 3 := j.isLt
    have hs : s.val < 2 := s.isLt
    change serial j s + 1 ≤ 8
    unfold serial
    omega

private theorem late_release_infeasible :
    ¬ MultiprocessorTaskFlowShopTreeReleaseMakespanFeasible (sample false 9) := by
  rintro ⟨σ, -, hr, hb⟩
  let j₀ : Fin (sample false 9).2.2.1.length := ⟨0, by decide⟩
  let s₀ : Fin (sample false 9).2.1.length := ⟨0, by decide⟩
  have hstart : 9 ≤ σ j₀ s₀ := hr j₀ s₀
  have hfinish : σ j₀ s₀ + 1 ≤ 8 :=
    Finset.sup_le_iff.mp (hb j₀) s₀ (Finset.mem_univ _)
  omega

private theorem sample_accepted (d : Bool) :
    multiprocessorTaskFlowShopTreeReleaseMakespanDec (bitEncode (sample d 2)) := by
  classical
  simpa [multiprocessorTaskFlowShopTreeReleaseMakespanDec, bitDecode_bitEncode] using
    And.intro (sample_wellFormed d 2) (sample_feasible d)

private theorem late_release_rejected :
    ¬ multiprocessorTaskFlowShopTreeReleaseMakespanDec (bitEncode (sample false 9)) := by
  classical
  simpa [multiprocessorTaskFlowShopTreeReleaseMakespanDec, bitDecode_bitEncode] using
    fun (h : WellFormed (sample false 9) ∧
      MultiprocessorTaskFlowShopTreeReleaseMakespanFeasible (sample false 9)) =>
        late_release_infeasible h.2

private theorem missing_frame_rejected : ¬ multiprocessorTaskFlowShopTreeReleaseMakespanDec [] :=
  by decide

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ d, ∃ w, w.length ≤ p.eval (bitEncode (sample d 2)).length ∧
      R (bitEncode (sample d 2), w)) ∧
    (∀ w, w.length ≤ p.eval (bitEncode (sample false 9)).length →
      ¬ R (bitEncode (sample false 9), w)) ∧
    (∀ w, w.length ≤ p.eval 0 → ¬ R ([], w)) := by
  obtain ⟨p, R, hpoly, h⟩ := multiprocessorTaskFlowShopTreeReleaseMakespan_mem_NP
  refine ⟨p, R, hpoly, fun d => (h _).mp (sample_accepted d), ?_, ?_⟩
  · intro w hw hR
    exact late_release_rejected ((h _).mpr ⟨w, hw, hR⟩)
  · intro w hw hR
    exact missing_frame_rejected ((h []).mpr ⟨w, hw, hR⟩)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespan
