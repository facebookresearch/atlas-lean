/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.WittVector.PrimitiveElement

/-! The operators `teichTail` and `primitiveStep` on multiples of `p` and on Teichmüller
representatives. -/

open WittVector

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [CharP B p] [PerfectRing B p]

private theorem teichTail_teichmuller_add (b : B) (x : WittVector p B) :
    teichTail (teichmuller p b + (p : WittVector p B) * x) = x := by
  have h := eq_teichmuller_add_p_mul_teichTail (teichmuller p b + (p : WittVector p B) * x)
  have h0 : (teichmuller p b + (p : WittVector p B) * x).coeff 0 = b := by
    rw [add_coeff_zero, teichmuller_coeff_zero, mul_coeff_zero, coeff_p_zero, zero_mul, add_zero]
  rw [h0] at h
  exact (sub_eq_zero.mp (eq_zero_of_p_mul_eq_zero _ (by linear_combination h))).symm

example (x : WittVector p B) : teichTail ((p : WittVector p B) * x) = x := by
  simpa using teichTail_teichmuller_add 0 x

-- Teichmüller representatives are fixed points of the operator.
example (π b : B) (α : WittVector p B) :
    primitiveStep π α (teichmuller p b) = teichmuller p b := by
  have h : teichTail (teichmuller p b) = 0 := by simpa using teichTail_teichmuller_add b 0
  rw [primitiveStep, h, mul_zero, sub_zero, teichmuller_coeff_zero]

-- For `π = 1` and `α = -1` the generator is `p - 1`; the operator maps `[b] + p x` to `[b] + x`.
example (b : B) (x : WittVector p B) :
    primitiveStep 1 (-1) (teichmuller p b + (p : WittVector p B) * x) = teichmuller p b + x := by
  have h0 : (teichmuller p b + (p : WittVector p B) * x).coeff 0 = b := by
    rw [add_coeff_zero, teichmuller_coeff_zero, mul_coeff_zero, coeff_p_zero, zero_mul, add_zero]
  rw [primitiveStep, teichTail_teichmuller_add, h0, map_one]
  ring
