/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SimultaneousDiophantineApproximationSimultaneousDiophantineApproximationMemNP

/-!
# Tests for Good Simultaneous Diophantine Approximation in NP
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimultaneousDiophantineApproximation

open MetaMathlibExt BitstringEncoding

private def coordinates : List RatCode := [((1, 0), 3), ((0, 2), 5)]

private def positive : SimultaneousDiophantineApproximationInstance := (coordinates, 3, 1, 5)

private def tooSmall : SimultaneousDiophantineApproximationInstance := (coordinates, 1, 1, 5)

private def encodeInstance (i : SimultaneousDiophantineApproximationInstance) : List Bool :=
  bitEncode i

private theorem accepts_encoding (i : SimultaneousDiophantineApproximationInstance) :
    simultaneousDiophantineApproximationDec (encodeInstance i) = true ↔
      WellFormed i ∧ SimultaneousDiophantineApproximationFeasible i := by
  simp [simultaneousDiophantineApproximationDec, encodeInstance]

private theorem accepts_positive :
    simultaneousDiophantineApproximationDec (encodeInstance positive) = true := by
  apply (accepts_encoding _).2
  constructor
  · simp [WellFormed, positive, coordinates]
  · refine ⟨3, by decide, by decide, ?_⟩
    intro a ha
    simp only [positive, coordinates, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> decide +kernel

private theorem rejects_tooSmall :
    simultaneousDiophantineApproximationDec (encodeInstance tooSmall) ≠ true := by
  intro h
  obtain ⟨_, Q, h₁, h₂, hall⟩ := (accepts_encoding tooSmall).mp h
  have hQ : Q = 1 := by change Q ≤ 1 at h₂; omega
  subst Q
  exact (by decide +kernel :
    ¬ |(round ((1 : ℚ) * RatCode.val ((1, 0), 3)) : ℚ) -
        (1 : ℚ) * RatCode.val ((1, 0), 3)| ≤ (1 : ℚ) / 5)
    (hall ((1, 0), 3) (by simp [tooSmall, coordinates]))

private theorem rejects_malformed (i : SimultaneousDiophantineApproximationInstance)
    (h : ¬ WellFormed i) :
    simultaneousDiophantineApproximationDec (encodeInstance i) ≠ true :=
  fun ha => h ((accepts_encoding i).mp ha).1

example :
    ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      Cslib.Complexity.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (encodeInstance positive).length ∧
        R (encodeInstance positive, w)) ∧
      ∀ x ∈ [encodeInstance tooSmall,
        encodeInstance (coordinates, 0, 1, 5),
        encodeInstance ([], 3, 1, 5),
        encodeInstance ([((1, 0), 0)], 3, 1, 5),
        encodeInstance (coordinates, 3, 0, 5),
        encodeInstance (coordinates, 3, 1, 0), []],
        ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hpoly, hspec⟩ := simultaneousDiophantineApproximation_mem_NP
  refine ⟨p, R, hpoly, (hspec _).mp accepts_positive, ?_⟩
  intro x hx w hw
  have hno : simultaneousDiophantineApproximationDec x ≠ true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rejects_tooSmall
    · intro h
      obtain ⟨_, Q, hQ, hN, _⟩ := (accepts_encoding _).mp h
      change Q ≤ 0 at hN
      omega
    · exact rejects_malformed _ (by simp [WellFormed])
    · exact rejects_malformed _ (by simp [WellFormed])
    · exact rejects_malformed _ (by simp [WellFormed])
    · exact rejects_malformed _ (by simp [WellFormed])
    · change false ≠ true
      decide
  cases h : R (x, w)
  · rfl
  · exact (hno ((hspec x).mpr ⟨w, hw, h⟩)).elim

end MetaMathlibExt.Complexity.NPComplete.SimultaneousDiophantineApproximation
