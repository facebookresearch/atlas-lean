/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.PoleBounds

open MathlibExt.OrbitSeries PowerSeries

-- Delaying the constant polynomial tests the sign with no pole at one.
example (s : ℕ) : PoleJet (X ^ s) 0 1 (-(s : ℚ)) := by
  have h : PoleJet 1 0 1 0 := by
    refine ⟨1, 1, fun i => ?_, by simp, by simp, by simp, by simp⟩
    rw [Polynomial.coeff_one]
    split <;> simp
  simpa using h.delay s

-- The series supported on even degrees has pole bound one despite the weight two.
example : PoleBound (mk fun i => if i % 2 = 0 then 1 else 0) 1 := by
  apply PoleBound.of_weights (A := 1) {()} (fun _ => 2) (by simp)
  simp only [Finset.prod_singleton, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
    Polynomial.coe_X, one_sub_mul]
  ext i
  rw [map_sub, coeff_X_pow_mul', coeff_mk, coeff_one]
  match i with
  | 0 => simp
  | 1 => simp
  | i + 2 => simp

-- An upper bound of zero still works when a given denominator has redundant factors.
example {F G : PowerSeries ℚ} (hf : PoleBound F 3) (hg : PoleBound G 0)
    (hp : ∀ i, 0 ≤ coeff i F) (hle : ∀ i, coeff i F ≤ coeff i G) :
    ∃ a b, PoleJet F 0 a b := hf.of_le hg hp hle
