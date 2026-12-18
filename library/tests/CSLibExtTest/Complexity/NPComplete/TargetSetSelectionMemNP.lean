/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TargetSetSelectionMemNP
import Mathlib.Tactic.FinCases

/-!
# TARGET SET SELECTION NP membership tests

The tests decide a one-vertex instance, which its own vertex activates, and the well-formed
instance of two vertices without an edge, threshold `1` each and bound `1`, which no single
vertex activates. They extract the verifier that NP membership provides: it accepts some short
certificate of the first instance and no short certificate of the second.
-/

namespace CSLibExtTest.Complexity.NPComplete.TargetSetSelectionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TargetSetSelection

-- One vertex with threshold `1` and bound `1`.
private abbrev single : TargetSetSelectionInstance := (1, [], [1], 1)

-- Two vertices without an edge, threshold `1` each, bound `1`. `apart`, `apart_activated` and the
-- infeasibility argument inside `apart_rejected` repeat the private `apart`, `apart_activated` and
-- `apart_infeasible` of `CSLibExtTest.Complexity.NPComplete.TargetSetSelectionDefs`, which other
-- modules cannot import.
private abbrev apart : TargetSetSelectionInstance := (2, [], [1, 1], 1)

private theorem single_accepted : targetSetSelectionDec (bitEncode single) = true := by
  classical
  simp only [targetSetSelectionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, Finset.univ, by decide,
    Set.eq_univ_of_forall fun v => ?_⟩
  change v ∈ activated single (Finset.univ : Finset (Fin 1)) (0 + 1)
  exact Or.inl (Finset.mem_coe.2 (Finset.mem_univ v))

-- Without edges no vertex ever gets an active neighbor, so the active set never grows.
private theorem apart_activated (S : Set (Fin 2)) (k : ℕ) : activated apart S k = S := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [activated, ih]
    refine Set.union_eq_left.mpr fun v hv => ?_
    have hn : (Graph apart).neighborSet v = ∅ := by
      ext w
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    change threshold apart v ≤ _ at hv
    rw [hn, Set.empty_inter, Set.ncard_empty] at hv
    have : threshold apart v = 1 := by fin_cases v <;> rfl
    omega

private theorem apart_rejected : targetSetSelectionDec (bitEncode apart) = false := by
  classical
  simp only [targetSetSelectionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hS, h⟩
  rw [apart_activated] at h
  have hS' : S = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    exact (Set.ext_iff.mp h v).mpr trivial
  rw [hS'] at hS
  exact absurd hS (by decide)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode single).length ∧
      R (bitEncode single, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode apart).length →
      R (bitEncode apart, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := targetSetSelection_mem_NP
  refine ⟨p, R, hR, (h _).mp single_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode apart, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [apart_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.TargetSetSelectionMemNP
