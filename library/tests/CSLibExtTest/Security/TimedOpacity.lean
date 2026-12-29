/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.TimedOpacity
import Mathlib.Tactic.NormNum

/-!
# Boundary tests for timed opacity
-/

namespace Cslib.Timed.TimedOpacityTests

open ParametricTimedAutomaton

-- One edge checks the parameter before resetting the clock. Its destination requires zero.
private def enter : Edge 3 1 1 1 := ⟨0, [⟨0, .ge, fun _ => 1, 0⟩], 0, [0], 1⟩
private def exitEdge : Edge 3 1 1 1 := ⟨1, [], 0, [], 2⟩
private def bypass : Edge 3 1 1 1 := ⟨0, [], 0, [], 2⟩

private abbrev timer : ParametricTimedAutomaton where
  locations := 3
  actions := 1
  clocks := 1
  params := 1
  start := 0
  final := 2
  invariant q := if q = 1 then [⟨0, .eq, fun _ => 0, 0⟩] else []
  edges := [enter, exitEdge, bypass]

example : timer.IsLU := by
  refine ⟨fun _ => false, ?_, ?_⟩
  · intro q
    fin_cases q <;> simp [timer, Atom.Respects]
  · simp [timer, enter, exitEdge, bypass, Atom.Respects]

-- The same measured time arises from the two routes, with no delay after the final edge.
example : timer.OpaqueFor (fun _ => 1) 1 {1} := by
  let z := ClockValuation.zero (Fin 1)
  have reset : (z.shift 1).reset {x | x ∈ ([0] : List (Fin 1))} = z := by
    apply ClockValuation.ext
    intro x
    exact ClockValuation.reset_apply_mem _ _ _ (by simp [Fin.eq_zero x])
  have hin : (timer.toLTS (fun _ => 1)).Tr (0, z) (1, enter) (1, z) := by
    refine ⟨by simp [timer], rfl, rfl, ?_, ?_, reset.symm, ?_⟩
    · simp [timer, Satisfies]
    · norm_num [enter, Satisfies, ClockValuation.shift, z, ClockValuation.zero, timer]
    · simp [timer, Satisfies, z, ClockValuation.zero]
  have hout : (timer.toLTS (fun _ => 1)).Tr (1, z) (0, exitEdge) (2, z) := by
    simp [toLTS, timer, exitEdge, Satisfies, z, ClockValuation.zero, ClockValuation.shift]
    exact (ClockValuation.reset_empty z).symm
  have hdirect : (timer.toLTS (fun _ => 1)).Tr (0, z) (1, bypass) (2, z.shift 1) := by
    simp [toLTS, timer, bypass, Satisfies, ClockValuation.reset_empty]
  rintro d (rfl : d = 1)
  constructor
  · refine ⟨[0], [2], by decide, ?_, _, _, _, .stepL hin (.of_tr hout), rfl, ?_⟩
    · simp [timer, Satisfies]
    · simp
  · refine ⟨[0, 2], by decide, ?_, _, _, _, .of_tr hdirect, rfl, ?_⟩
    · simp [timer, Satisfies]
    · simp

-- At the initial location the empty run counts, even when it also witnesses the secret visit.
example : 0 ∈ timer.durationsVia 0 0 0 := by
  exact ⟨[], [], by simp, by simp [timer, Satisfies], [], _, _, .refl _, rfl, rfl⟩

-- Returning to a target already visited at the start cannot make a later secret count.
example (A : ParametricTimedAutomaton) (v : Fin A.params → NNRat)
    (q : Fin A.locations) (hq : q ≠ A.start) (d : NNReal) :
    d ∉ A.durationsVia v q A.start := by
  rintro ⟨pre, post, hpre, -, labels, μ, states, run, hroute, -⟩
  have first : (pre ++ q :: post).head? = some A.start := by
    rw [hroute]
    cases run <;> rfl
  cases pre with
  | nil => exact hq (Option.some.inj first)
  | cons l ls =>
    have heq : l = A.start := Option.some.inj first
    exact hpre (by simp [heq])

-- Fractional parameters are not rounded before multiplication by a signed coefficient.
example : Satisfies (fun _ : Fin 1 => 1 / 2) (ClockValuation.zero (Fin 1))
    [⟨0, .eq, fun _ => -2, 1⟩] := by
  norm_num [Satisfies, ClockValuation.zero]

-- Impossible start invariant, even with no edges: full opacity but no common duration.
private abbrev blocked : ParametricTimedAutomaton :=
  ⟨1, 0, 1, 0, 0, 0, fun _ => [⟨0, .lt, fun _ => 0, 0⟩], []⟩

example : blocked.OpacityEmpty 0 ∧ ¬ blocked.FullOpacityEmpty 0 := by
  have h (v : Fin blocked.params → NNRat) (route) (d) :
      ¬ blocked.RunTo v blocked.final route d := by
    intro run
    simpa [blocked, Satisfies, ClockValuation.zero] using run.1
  constructor
  · rintro ⟨v, D, ⟨d, hd⟩, hop⟩
    obtain ⟨route, -, hr⟩ := (hop hd).2
    exact h v route d hr
  · exact fun he => he ⟨0, blocked.fullyOpaque_of_unreachable 0 0 (h 0)⟩

-- A negative coefficient reverses polarity; equality must satisfy both signs.
example : (⟨0, .lt, fun _ => -2, -1⟩ : Atom 1 1).Respects (fun _ => false) := by
  simp [Atom.Respects]

example (upper : Fin 1 → Bool) : ¬ (⟨0, .eq, fun _ => 1, 0⟩ : Atom 1 1).Respects upper := by
  intro h
  have h0 := h 0
  cases hcase : upper 0 <;> simp [hcase] at h0

-- The private location is part of the machine input, not a hidden choice of the decider.
example (A : ParametricTimedAutomaton) : Function.Injective A.inputCode := by
  intro s t h
  simpa [inputCode, Encodable.encode_injective.eq_iff, Fin.val_inj] using h

example : 3 ∈ durationSet [(true, 1, 2)] := by
  exact ⟨true, 1, 2, by simp, 1, by norm_num⟩

example : 1 ∉ durationSet [(false, 1, 0)] := by
  simp [durationSet]

end Cslib.Timed.TimedOpacityTests
