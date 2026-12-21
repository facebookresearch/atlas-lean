/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelaysPrecedenceConstrainedSequencingWithDelaysMemNP

/-!
# Tests for precedence-constrained sequencing with delays

The NP certificate characterization supplies both completeness and soundness.
Two tasks with a positive delay exercise the precedence and finish-time bounds.
-/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧ ∀ x, precedenceConstrainedSequencingWithDelaysDec x ↔
      ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) :=
  precedenceConstrainedSequencingWithDelays_mem_NP

private theorem twoTasks_feasible :
    PrecedenceConstrainedSequencingWithDelaysFeasible ([1, 0], [(0, 1)], 1, 3) := by
  refine ⟨fun t => 2 * t.val, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b h
    dsimp only at h
    apply Fin.ext
    omega
  · intro a b h
    dsimp only at h ⊢
    omega
  · intro a b h
    simp only [Edge, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨ha, hb⟩ := h
    simp [delay, List.get_eq_getElem, ha, hb]
  · intro t
    have h2 : t.val < 2 := t.isLt
    change 2 * t.val + 1 ≤ 3
    omega

private theorem twoTasks_infeasible : ¬ PrecedenceConstrainedSequencingWithDelaysFeasible
    ([1, 0], [(0, 1)], 1, 2) := by
  rintro ⟨σ, _, he, hb⟩
  have h := he (0 : Fin 2) (1 : Fin 2) (by simp [Edge])
  have hk := hb (1 : Fin 2)
  simp only [delay, List.get_eq_getElem] at h
  change σ 0 + 1 < σ 1 at h
  change σ 1 + 1 ≤ 2 at hk
  omega

example : precedenceConstrainedSequencingWithDelaysDec [] = false := by
  rfl

example : precedenceConstrainedSequencingWithDelaysDec
    (bitEncode (([1, 0], [(0, 1)], 0, 3) :
      PrecedenceConstrainedSequencingWithDelaysInstance)) = false := by
  classical
  simp [precedenceConstrainedSequencingWithDelaysDec, WellFormed]

private theorem twoTasks_wellFormed : WellFormed ([1, 0], [(0, 1)], 1, 3) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  have hlt {a b : Fin 2} (h : Relation.TransGen (Edge ([1, 0], [(0, 1)], 1, 3)) a b) :
      a.val < b.val := by
    induction h with
    | single h =>
      simp only [Edge, List.mem_singleton, Prod.mk.injEq] at h
      omega
    | tail _ h ih =>
      simp only [Edge, List.mem_singleton, Prod.mk.injEq] at h
      omega
  intro t ht
  exact Nat.lt_irrefl _ (hlt ht)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode (([1, 0], [(0, 1)], 1, 3) :
      PrecedenceConstrainedSequencingWithDelaysInstance)).length ∧
      R (bitEncode (([1, 0], [(0, 1)], 1, 3) :
        PrecedenceConstrainedSequencingWithDelaysInstance), w)) ∧
    (∀ w, w.length ≤ p.eval (bitEncode (([1, 0], [(0, 1)], 1, 2) :
      PrecedenceConstrainedSequencingWithDelaysInstance)).length →
      R (bitEncode (([1, 0], [(0, 1)], 1, 2) :
        PrecedenceConstrainedSequencingWithDelaysInstance), w) = false) := by
  classical
  obtain ⟨p, R, hp, hiff⟩ := precedenceConstrainedSequencingWithDelays_mem_NP
  refine ⟨p, R, hp, (hiff _).mp ?_, ?_⟩
  · simpa [precedenceConstrainedSequencingWithDelaysDec] using
      And.intro twoTasks_wellFormed twoTasks_feasible
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro hR
    have h := (hiff _).mpr ⟨w, hw, hR⟩
    have hh : WellFormed ([1, 0], [(0, 1)], 1, 2) ∧
        PrecedenceConstrainedSequencingWithDelaysFeasible ([1, 0], [(0, 1)], 1, 2) := by
      simpa [precedenceConstrainedSequencingWithDelaysDec] using h
    exact twoTasks_infeasible hh.2
