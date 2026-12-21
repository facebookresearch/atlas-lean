/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MetricKCenterMemNP

/-!
# METRIC K-CENTER NP membership tests

The tests extract the verifier that NP membership provides and use it on three bit strings: the
encoding of the path metric `0 - 1 - 2` with one center of radius `1`, which some short
certificate passes; a second bit string for the same instance, with both distances `2` written as
the noncanonical binary payload `(false)`, which some short certificate passes too; and the
encoding of two points at distance `2` with one center of radius `1`, which no short certificate
passes.
-/

namespace CSLibExtTest.Complexity.NPComplete.MetricKCenterMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.MetricKCenter
open MetaMathlibExt.Complexity.NPComplete.KCenter (KCenterInstance)

-- The path metric `0 - 1 - 2`, one center, radius `1`: the instance of the path-metric example
-- of `CSLibExtTest.Complexity.NPComplete.MetricKCenterDefs`.
private def path : KCenterInstance := ([[0, 1, 2], [1, 0, 1], [2, 1, 0]], 1, 1)

-- The same instance, with the entries `2` written as `(false)`, which decodes to `2` as well.
private def pathRaw : List Bool :=
  delimit (([[[], [true], [false]], [[true], [], [true]], [[false], [true], []]].map
    fun r => delimit (r.map delimit).flatten).flatten) ++ (delimit [true] ++ [true])

-- Two points at distance `2`, one center, radius `1`: the instance of the two-point example of
-- `CSLibExtTest.Complexity.NPComplete.MetricKCenterDefs`.
private def far : KCenterInstance := ([[0, 2], [2, 0]], 1, 1)

example : pathRaw ≠ bitEncode path := by decide

private theorem pathRaw_decode : bitDecode (α := KCenterInstance) pathRaw = some path := by
  decide

-- Adapted from the path-metric example of `CSLibExtTest.Complexity.NPComplete.MetricKCenterDefs`.
private theorem path_feasible : WellFormed path ∧ KCenter.KCenterFeasible path :=
  ⟨by unfold WellFormed KCenter.WellFormed distance path; decide, [1], by decide, by decide,
    by decide, [1, 1, 1], rfl, by decide⟩

-- `path_accepted` and the last example follow `path_accepted` and the last example of
-- `CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem path_accepted : metricKCenterDec (bitEncode path) = true := by
  simp only [metricKCenterDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact path_feasible

private theorem pathRaw_accepted : metricKCenterDec pathRaw = true := by
  simp only [metricKCenterDec, pathRaw_decode, decide_eq_true_eq]
  exact path_feasible

-- Adapted from the two-point example of `CSLibExtTest.Complexity.NPComplete.MetricKCenterDefs`.
private theorem far_rejected : metricKCenterDec (bitEncode far) = false := by
  simp only [metricKCenterDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, fs, -, hlen, hlt, assign, -, hassign⟩
  obtain ⟨h0m, h0c⟩ := hassign 0 (by decide)
  obtain ⟨h1m, h1c⟩ := hassign 1 (by decide)
  have h0lt := hlt _ h0m
  have h1lt := hlt _ h1m
  simp only [far, List.getD_cons_zero, List.getD_cons_succ, List.length_cons,
    List.length_nil] at h0c h1c h0lt h1lt hlen
  generalize assign.getD 0 0 = a at h0m h0c h0lt
  generalize assign.getD 1 0 = b at h1m h1c h1lt
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp at h0c h1c <;> try omega
  rcases fs with _ | ⟨x, _ | ⟨y, fs⟩⟩
  · simp at h0m
  · simp at h0m h1m; omega
  · simp at hlen

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode path).length ∧
      R (bitEncode path, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval pathRaw.length ∧ R (pathRaw, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode far).length →
      R (bitEncode far, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := metricKCenter_mem_NP
  refine ⟨p, R, hR, (h _).mp path_accepted, (h _).mp pathRaw_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode far, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [far_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MetricKCenterMemNP
