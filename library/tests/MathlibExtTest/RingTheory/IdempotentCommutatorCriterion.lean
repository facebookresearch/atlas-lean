/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.IdempotentCommutatorCriterion
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Idempotent commutators over the integers modulo nine

The first matrix is a nonzero commutator. The second anticommutes with an involution, but
no square root of its prescribed shift can commute with it. The scalar ring of characteristic
two provides a separate check on the invertibility hypothesis.
-/

namespace IdempotentCommutator.Examples
open Matrix
private abbrev F := Fin 2
private abbrev K := ZMod 9
private abbrev M := Matrix F F K
local instance invTwo : Invertible (2 : M) := ⟨5, by decide +kernel, by decide +kernel⟩
private def p : M := !![1, 0; 0, 0]
private def q : M := !![1, 1; 0, 0]
private def t : M := !![0, 1; 0, 0]
private def u : M := !![1, 0; 0, -1]
private def v : M := !![1, 2; 0, -1]
private def swap : M := !![0, 1; 1, 0]
private def rad : M := !![0, -1; 1, 0]
private def isRep (a : M) :=
  ∃ e f : M, IsIdempotentElem e ∧ IsIdempotentElem f ∧ e * f - f * e = a
private lemma quarter : (⅟ (2 : M)) ^ 2 = 7 := by decide +kernel
private lemma represented : isRep t :=
  ⟨p, q, (by decide +kernel : p * p = p), (by decide +kernel : q * q = q), by decide +kernel⟩
private lemma nonzero : t ≠ 0 := by decide +kernel

-- The factor four and the sign of the commutator are visible in the upper - right entry.
example : u ^ 2 = 1 ∧ v ^ 2 = 1 ∧ u * v - v * u = 4 * t ∧ u * v - v * u ≠ t := by decide +kernel
example : ∃ a s : M, a ^ 2 = 1 ∧ a * t = -(t * a) ∧ Commute a s ∧ Commute s t ∧
    s ^ 2 = t ^ 2 + (⅟ (2 : M)) ^ 2 :=
  (iff_involution_and_square_root t).2.mp ((iff_involution_and_square_root t).1.mp represented)

-- Here a square root exists, and an anticommuting involution exists, but compatibility fails.
example : swap ^ 2 = 1 ∧ swap * u = -(u * swap) ∧ rad ^ 2 = u ^ 2 + (⅟ (2 : M)) ^ 2 ∧
    ¬Commute rad u := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (by decide +kernel : rad * u ≠ u * rad)
private theorem not_represented : ¬isRep u := by
  intro h
  obtain ⟨_, s, _, _, _, cs, hs⟩ :=
    (iff_involution_and_square_root u).2.mp ((iff_involution_and_square_root u).1.mp h)
  have e := congrArg (fun A : M ↦ A 0 1) cs.eq
  have eq : -(s 0 1) = s 0 1 := by simpa [u, Matrix.mul_apply, Fin.sum_univ_two] using e
  have hz : s 0 1 = 0 := (by decide : ∀ x : K, -x = x → x = 0) _ eq
  have sq := congrArg (fun A : M ↦ A 0 0) hs
  rw [quarter] at sq
  have elem : s 0 0 * s 0 0 = 8 := by
    simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_two, u, hz, Matrix.ofNat_apply,
      show (1 : K) + 7 = 8 by decide] using sq
  exact (by decide : ∀ x : K, x * x ≠ 8) _ elem

-- If 2 is not invertible, the involution clause need not imply the idempotent clause.
example : (4 : ZMod 2) * 1 = 1 * 1 - 1 * 1 ∧
    ¬∃ e f : ZMod 2, IsIdempotentElem e ∧ IsIdempotentElem f ∧ e * f - f * e = 1 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨e, f, _, _, he⟩; rw [mul_comm f e, sub_self] at he; exact zero_ne_one he

end IdempotentCommutator.Examples
