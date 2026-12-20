/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLineMemNP

/-!
# TSP WITH RELEASE TIMES AND DEADLINES ON A LINE NP membership tests

The tests decide, for every deadline `d`, an instance with jobs on both sides of the start that is
feasible exactly when `9 ≤ d`, two jobs at one place served at one time, and a job served after
waiting at the start; and they read the threshold `9 ≤ d` off the verifier that NP membership
provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.TspReleaseDeadlinesOnLineMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLine

-- Start at `4`; a job at `1` with deadline `3` and a job at `7` with deadline `d`, both released
-- at `0`.
private def bothSides (d : ℕ) : TspReleaseDeadlinesOnLineInstance := (4, [(1, 0, 3), (7, 0, d)])

-- The job at `1` is served at time `3`, so the job at `7` is reached at time `9` at the earliest;
-- serving the job at `7` first reaches `1` after its deadline.
private theorem bothSides_dec (d : ℕ) :
    tspReleaseDeadlinesOnLineDec (bitEncode (bothSides d)) = decide (9 ≤ d) := by
  classical
  have hw : WellFormed (bothSides d) := by simp [WellFormed, numJobs, bothSides]
  simp only [tspReleaseDeadlinesOnLineDec, bitDecode_bitEncode]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, and_iff_right hw]
  constructor
  · rintro ⟨order, hp, t, hwin, hhead, hzip⟩
    have h₀ : 0 ∈ order := hp.mem_iff.mpr (by simp [numJobs, bothSides])
    have h₁ : 1 ∈ order := hp.mem_iff.mpr (by simp [numJobs, bothSides])
    have hlen : order.length = 2 := by simpa [numJobs, bothSides] using hp.length_eq
    have w₀ := hwin 0 (by simp [numJobs, bothSides])
    have w₁ := hwin 1 (by simp [numJobs, bothSides])
    simp only [release, deadline, bothSides, List.getD_cons_zero, List.getD_cons_succ] at w₀ w₁
    match order, hlen, h₀, h₁, hhead, hzip with
    | [a, b], _, h₀, h₁, hhead, hzip =>
      have hh := hhead a (by simp)
      have hz := hzip (a, b) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h₀ h₁
      rcases h₀ with rfl | rfl <;> rcases h₁ with h | h
      all_goals first
        | omega
        | (subst h
           simp only [location, bothSides, List.getD_cons_zero, List.getD_cons_succ, Nat.dist]
             at hh hz
           omega)
  · intro hd
    refine ⟨List.range 2, List.Perm.refl _, fun a => if a = 0 then 3 else 9, fun a ha => ?_,
      fun a ha => ?_, fun p hp => ?_⟩
    · have ha' : a < 2 := by simpa [numJobs, bothSides] using ha
      rcases a with _ | _ | a
      · simp [release, deadline, bothSides]
      · simp [release, deadline, bothSides, hd]
      · omega
    · rw [show (List.range 2).head? = some 0 from rfl, Option.mem_some_iff] at ha
      subst ha
      simp [location, bothSides, Nat.dist]
    · rw [show (List.range 2).zip (List.range 2).tail = [(0, 1)] from rfl, List.mem_singleton]
        at hp
      subst hp
      simp [location, bothSides, Nat.dist]

-- The verifier that NP membership provides accepts a certificate within its bound for
-- `bothSides d` exactly for the deadlines `d ≥ 9`.
example : ∃ R : List Bool × List Bool → Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∃ q : Polynomial ℕ, ∀ d : ℕ, 9 ≤ d ↔ ∃ w : List Bool,
      w.length ≤ q.eval (bitEncode (bothSides d)).length ∧ R (bitEncode (bothSides d), w) := by
  obtain ⟨q, R, hR, h⟩ := tspReleaseDeadlinesOnLine_mem_NP
  exact ⟨R, hR, q, fun d => by rw [← h, bothSides_dec, decide_eq_true_iff]⟩

-- Two jobs at `6`, each with a window starting at `4`, are served together at time `4`.
example : tspReleaseDeadlinesOnLineDec
    (bitEncode ((2, [(6, 4, 4), (6, 4, 5)]) : TspReleaseDeadlinesOnLineInstance)) = true := by
  classical
  have hf : TspReleaseDeadlinesOnLineFeasible (2, [(6, 4, 4), (6, 4, 5)]) :=
    ⟨List.range 2, List.Perm.refl _, fun _ => 4, by decide, by decide, by decide⟩
  simp [tspReleaseDeadlinesOnLineDec, bitDecode_bitEncode, WellFormed, numJobs, hf]

-- A job at the start released at `5` is served at time `5`.
example : tspReleaseDeadlinesOnLineDec
    (bitEncode ((3, [(3, 5, 5)]) : TspReleaseDeadlinesOnLineInstance)) = true := by
  classical
  have hf : TspReleaseDeadlinesOnLineFeasible (3, [(3, 5, 5)]) :=
    ⟨[0], List.Perm.refl _, fun _ => 5, by decide, by decide, by decide⟩
  simp [tspReleaseDeadlinesOnLineDec, bitDecode_bitEncode, WellFormed, numJobs, hf]

end CSLibExtTest.Complexity.NPComplete.TspReleaseDeadlinesOnLineMemNP
