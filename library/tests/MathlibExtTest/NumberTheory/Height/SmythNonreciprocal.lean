/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Height.SmythNonreciprocal
import Mathlib.Tactic.ComputeDegree

open Polynomial MathlibExt.NumberTheory.LehmerConstant

-- Sharpness persists after multiplication by the reciprocal factor X - 1.
example : intMahlerMeasure (smythPolynomial * (X - 1)) = intMahlerMeasure smythPolynomial := by
  let p : ℤ[X] := X ^ 4 - X ^ 3 - X ^ 2 + 1
  have hp : smythPolynomial * (X - 1) = p := by unfold smythPolynomial p; ring
  have hd : p.natDegree = 4 := by unfold p; compute_degree!
  have h₁ : p.coeff 1 = 0 := by norm_num [p, coeff_X_pow, coeff_one]
  have h₃ : p.reverse.coeff 1 = -1 := by
    rw [coeff_reverse, hd, show revAt 4 1 = 3 by decide]
    norm_num [p, coeff_X_pow, coeff_one]
  have hnr : ¬ IsReciprocal p := by
    rintro (h | h) <;> have e := congrArg (fun q : ℤ[X] => q.coeff 1) h <;>
      simp [h₁, h₃] at e
  apply le_antisymm
  · rw [show (1 : ℤ[X]) = C 1 by simp, intMahlerMeasure_mul, intMahlerMeasure_X_sub_one, mul_one]
  · rw [hp]
    exact smyth1971Nonreciprocal_wanted (f := p) (hf := hnr) (hf0 := by simp [p])

-- X is nonreciprocal but vanishes at zero; its measure is only one.
example : ¬ IsReciprocal (X : ℤ[X]) ∧ (X : ℤ[X]).eval 0 = 0 ∧ intMahlerMeasure X = 1 := by
  refine ⟨?_, by simp, intMahlerMeasure_X⟩
  rintro (h | h) <;> have e := congrArg (fun q : ℤ[X] => q.coeff 0) h <;> simp at e
