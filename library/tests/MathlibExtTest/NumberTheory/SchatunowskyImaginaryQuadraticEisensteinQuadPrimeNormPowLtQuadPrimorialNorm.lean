/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticEisensteinQuadPrimeNormPowLtQuadPrimorialNorm
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Eisenstein primorial inequalities at the seven thresholds
-/

open NumberField MetaMathlibExt

local notation "E" => CyclotomicField 3 ℚ

private lemma discr_three : discr E = -3 := by
  have : IsCyclotomicExtension {3} ℚ E := by
    convert CyclotomicField.isCyclotomicExtension 3 ℚ using 1
    exact Subsingleton.elim _ _
  simpa using IsCyclotomicExtension.Rat.discr_prime 3 E

example : quadPrimeNorm E 4 ^ 2 < quadPrimorialNorm E 3 :=
  eisenstein_quadPrimeNorm_pow_lt_quadPrimorialNorm discr_three (1, 3) (by decide) 3 le_rfl

example : quadPrimeNorm E 5 ^ 3 < quadPrimorialNorm E 4 :=
  eisenstein_quadPrimeNorm_pow_lt_quadPrimorialNorm discr_three (2, 4) (by decide) 4 le_rfl

example : quadPrimeNorm E 6 ^ 4 < quadPrimorialNorm E 5 :=
  eisenstein_quadPrimeNorm_pow_lt_quadPrimorialNorm discr_three (3, 5) (by decide) 5 le_rfl

example : quadPrimeNorm E 6 ^ 5 < quadPrimorialNorm E 5 :=
  eisenstein_quadPrimeNorm_pow_lt_quadPrimorialNorm discr_three (4, 5) (by decide) 5 le_rfl

example : quadPrimeNorm E 7 ^ 6 < quadPrimorialNorm E 6 :=
  eisenstein_quadPrimeNorm_pow_lt_quadPrimorialNorm discr_three (5, 6) (by decide) 6 le_rfl

example : quadPrimeNorm E 8 ^ 7 < quadPrimorialNorm E 7 :=
  eisenstein_quadPrimeNorm_pow_lt_quadPrimorialNorm discr_three (6, 7) (by decide) 7 le_rfl

example (n : ℕ) : quadPrimeNorm E (n + 8 + 1) ^ 8 < quadPrimorialNorm E (n + 8) :=
  eisenstein_quadPrimeNorm_pow_lt_quadPrimorialNorm discr_three (7, 8) (by decide) _ (by omega)
