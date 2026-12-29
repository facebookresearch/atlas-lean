/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.QuadraticProgrammingQuadraticProgrammingMemNP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# QUADRATIC PROGRAMMING NP membership tests

The programs maximize `y₀² + y₁² - y₁` over the triangle `y₀, y₁ ≥ 0`, `y₀ + y₁ ≤ 3/2`, where the
maximum `9/4` is attained at the vertex `(3/2, 0)`, and `y² - 5 y` over the unbounded ray `y ≥ 1/3`.
The verifier and the length bound that `quadraticProgramming_mem_NP` provides are applied to
encodings of yes-instances and no-instances, to a malformed instance and to a bit string that
encodes no instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.QuadraticProgrammingQuadraticProgrammingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming

-- Whether `y₀² + y₁² - y₁` reaches `B` on the triangle `y₀, y₁ ≥ 0`, `y₀ + y₁ ≤ 3/2`.
private def triangle (B : RatCode) : QuadraticProgrammingInstance :=
  (2, [([((1, 0), 1), ((1, 0), 1)], ((3, 0), 2)), ([((0, 1), 1), ((0, 0), 1)], ((0, 0), 1)),
    ([((0, 0), 1), ((0, 1), 1)], ((0, 0), 1))],
    [((1, 0), 1), ((1, 0), 1)], [((0, 0), 1), ((0, 1), 1)], B)

-- Whether `y² - 5 y` reaches `B` on the ray `y ≥ 1/3`, written `-3 y ≤ -1`.
private def ray (B : RatCode) : QuadraticProgrammingInstance :=
  (1, [([((0, 3), 1)], ((0, 1), 1))], [((1, 0), 1)], [((0, 5), 1)], B)

private theorem dec_encode (i : QuadraticProgrammingInstance) :
    quadraticProgrammingDec (bitEncode i) = true ↔
      WellFormed i ∧ QuadraticProgrammingFeasible i := by
  simp [quadraticProgrammingDec]

-- The bound `9/4` is attained at `(3/2, 0)`.
private theorem triangle_yes :
    quadraticProgrammingDec (bitEncode (triangle ((9, 0), 4))) = true := by
  refine (dec_encode _).2 ⟨by unfold WellFormed; decide, ?_⟩
  unfold QuadraticProgrammingFeasible triangle
  dsimp only
  refine ⟨![3 / 2, 0], ?_, ?_⟩
  · simp [ratVal, Fin.sum_univ_two]
    norm_num
  · simp [ratVal, Fin.sum_univ_two]
    norm_num

-- The bound `5/2` exceeds the maximum over the triangle.
private theorem triangle_no :
    quadraticProgrammingDec (bitEncode (triangle ((5, 0), 2))) = false := by
  rw [Bool.eq_false_iff, Ne, dec_encode]
  rintro ⟨-, h⟩
  unfold QuadraticProgrammingFeasible triangle at h
  dsimp only at h
  obtain ⟨y, hy, hB⟩ := h
  simp [ratVal, Fin.sum_univ_two] at hy hB
  obtain ⟨h₁, h₂, h₃⟩ := hy
  nlinarith [mul_nonneg h₂ h₃]

-- The objective is unbounded on the ray, so the bound `1000` is reached, at `y = 100`.
private theorem ray_yes : quadraticProgrammingDec (bitEncode (ray ((1000, 0), 1))) = true := by
  refine (dec_encode _).2 ⟨by unfold WellFormed; decide, ?_⟩
  unfold QuadraticProgrammingFeasible ray
  dsimp only
  refine ⟨fun _ => 100, ?_, ?_⟩
  · simp [ratVal]
    norm_num
  · simp [ratVal]
    norm_num

-- The same program with a zero denominator in its bound is malformed.
private theorem ray_malformed :
    quadraticProgrammingDec (bitEncode (ray ((1000, 0), 0))) = false := by
  rw [Bool.eq_false_iff, Ne, dec_encode]
  exact fun h => absurd h.1 (by unfold WellFormed; decide)

-- Two continuation bits are not the encoding of an instance.
private theorem undecodable : quadraticProgrammingDec [true, true] = false := by
  have h : bitDecode (α := QuadraticProgrammingInstance) [true, true] = none := by decide
  simp [quadraticProgrammingDec, h]

-- One verifier and one polynomial bound separate the yes-instances from the other three strings.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ x ∈ [bitEncode (triangle ((9, 0), 4)), bitEncode (ray ((1000, 0), 1))],
      ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    ∀ x ∈ [bitEncode (triangle ((5, 0), 2)), bitEncode (ray ((1000, 0), 0)), [true, true]],
      ∀ w, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := quadraticProgramming_mem_NP
  refine ⟨p, R, hR, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(h _).1 triangle_yes, (h _).1 ray_yes⟩
  · have hno {x : List Bool} (hx : quadraticProgrammingDec x = false) (w : List Bool)
        (hw : w.length ≤ p.eval x.length) : R (x, w) = false := by
      by_contra hR'
      exact Bool.false_ne_true (hx.symm.trans ((h x).2 ⟨w, hw, by simpa using hR'⟩))
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hno triangle_no, hno ray_malformed, hno undecodable⟩

end CSLibExtTest.Complexity.NPComplete.QuadraticProgrammingQuadraticProgrammingMemNP
