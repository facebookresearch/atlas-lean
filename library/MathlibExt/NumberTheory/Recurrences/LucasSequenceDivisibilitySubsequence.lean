/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
import MathlibExt.NumberTheory.Recurrences.LucasAdditionCompanion
import Mathlib.Tactic.Ring

/-! # Lucas sequences at multiples of a fixed index

For integer Lucas parameters $(P,Q)$ with $Q\ne 0$, the terms at multiples of $m$ are
$U_m(P,Q)$ times the first-kind sequence with parameters $(V_m(P,Q),Q^m)$.
-/

namespace MetaMathlibExt

/-- The Lucas parameters for a step of length $m$ are $(V_m(P,Q),Q^m)$. -/
@[expose] public def lucasSubParams (P : LucasSequenceParams) (m : ℕ) : LucasSequenceParams where
  p := lucasV P m
  q := P.q ^ m
  q_ne_zero := pow_ne_zero m P.q_ne_zero

/-- For $m,k\in\mathbb{N}$, the first-kind Lucas sequence satisfies
$U_{mk}(P,Q)=U_m(P,Q)\,U_k(V_m(P,Q),Q^m)$. -/
public theorem lucasU_mul_eq (P : LucasSequenceParams) (m k : ℕ) :
    lucasU P (m * k) = lucasU P m * lucasU (lucasSubParams P m) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lucasU]
  | one => simp [lucasU]
  | more k ih0 ih1 =>
    have hm : m ≤ m * (k + 1) := by rw [Nat.mul_succ]; omega
    have hsub : m * (k + 1) - m = m * k := by simp [Nat.mul_succ]
    rw [show m * (k + 2) = m * (k + 1) + m by rw [Nat.mul_succ],
      lucasU_add_eq_mul_lucasV_sub P hm, hsub, ih1, ih0, lucasU_add_two]
    dsimp [lucasSubParams]
    ring

end MetaMathlibExt
