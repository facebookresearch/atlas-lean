/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.PolynomialAverages.PolynomialSequence

import Mathlib.Tactic

/-! Degrees and reductions of polynomial sequences. -/

@[expose] public section

namespace MathlibExtTest.Dynamics.Ergodic.PolynomialAverages.PolynomialSequence

open MathlibExt.Dynamics.PolynomialAverages

-- The squares form a sequence of degree at most two, and not of degree at most one.
example : IsPolySeq 2 fun n : ℕ => (n : ℤ) ^ 2 := by
  intro h k n
  simp only [fwdDiff]
  push_cast
  ring

example : ¬ IsPolySeq 1 fun n : ℕ => (n : ℤ) ^ 2 := by
  intro h
  have := h 1 1
  norm_num [fwdDiff] at this

-- The powers of two are not polynomial of degree at most two.
example : ¬ IsPolySeq 2 fun n : ℕ => (2 : ℤ) ^ n := by
  intro h
  have := h 1 1 1
  norm_num [fwdDiff] at this

-- Values of integer polynomials.
example : ∃ e, IsPolySeq e fun n : ℕ => (Polynomial.X ^ 5 - 3 : Polynomial ℤ).eval (n : ℤ) :=
  exists_isPolySeq_eval _

-- Reduction at a sequence removes the members that differ from it by a constant.
example (r : ℕ → ℤ) (c : ℤ) : reduce r {fun n => r n + c} = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro s ⟨q, rfl, hq, -⟩
  exact hq fun n => by simp

-- Reducing `{0, n ^ 2}` at `n ^ 2` leaves only sequences of degree at most one.
example (s : ℕ → ℕ → ℤ)
    (hs : s ∈ reduce (fun n : ℕ => (n : ℤ) ^ 2) {0, fun n : ℕ => (n : ℤ) ^ 2}) :
    IsPolySeq 1 s := by
  obtain ⟨q, rfl | rfl, hq, rfl | rfl⟩ := hs
  · exact IsPolySeq.zero 1
  · intro h n
    funext m
    simp only [fwdDiff, Pi.add_apply, Pi.sub_apply, shiftSeq, liftSeq, Pi.zero_apply]
    push_cast
    ring
  · exact absurd (fun n => by simp) hq
  · exact absurd (fun n => by simp) hq

end MathlibExtTest.Dynamics.Ergodic.PolynomialAverages.PolynomialSequence
