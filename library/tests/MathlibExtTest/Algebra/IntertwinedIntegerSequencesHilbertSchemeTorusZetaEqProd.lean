/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntertwinedIntegerSequencesHilbertSchemeTorusZetaEqProd
import Mathlib.Tactic.NormNum

/-!
# Zeta factors over the field with two elements

The length-one and length-three cases test a single odd divisor and two odd divisors with
opposite signs of the offset, respectively.
-/

namespace MathlibExtTest.TorusZeta

open MetaMathlibExt PowerSeries

private noncomputable def points (n m : ℕ) :=
  Nat.card {I : Ideal (AddMonoidAlgebra (GaloisField 2 (1 * m)) (ℤ × ℤ)) //
    Module.finrank (GaloisField 2 (1 * m))
      (AddMonoidAlgebra (GaloisField 2 (1 * m)) (ℤ × ℤ) ⧸ I) = n}

private noncomputable def zeta (n : ℕ) : PowerSeries ℚ :=
  (exp ℚ).subst (PowerSeries.mk fun m : ℕ ↦ if m = 0 then (0 : ℚ) else (points n m : ℚ) / m)

private noncomputable def factor (a : ℚ) : PowerSeries ℚ := 1 - C a * X

example : zeta 1 = factor 2 ^ 2 * (factor 4 * factor 1)⁻¹ := by
  have h := hilbertSchemeTorus_zeta_eq_prod 2 1 1 (by decide) (by decide)
  have hd : (1 : ℕ).divisors.filter Odd = {1} := by decide
  dsimp only at h
  rw [hd, Finset.prod_singleton] at h
  norm_num [zeta, points, factor, pow_two] at h ⊢
  exact h

example : zeta 3 =
    (factor 32 * factor 2 * (factor 64 * factor 1)⁻¹) *
      (factor 4 * factor 16 * (factor 8 ^ 2)⁻¹) := by
  have h := hilbertSchemeTorus_zeta_eq_prod 2 1 3 (by decide) (by decide)
  have hd : (3 : ℕ).divisors.filter Odd = {1, 3} := by decide
  norm_num [zeta, points, factor, hd, Finset.prod_pair (by decide : (1 : ℕ) ≠ 3), pow_two] at h ⊢
  exact h

end MathlibExtTest.TorusZeta
