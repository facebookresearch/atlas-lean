/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.ImaginaryPrimeBasis

/-!
# Tests for imaginary quadratic coordinates and prime pairs
-/

open MathlibExt.NumberTheory.SquarefullSums

open NumberField

example : ∃ (K : Type) (_ : Field K) (_ : NumberField K), Nonempty (Imaginary 5 K) :=
  exists_imaginary (by decide) (by decide)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

example : Ideal.absNorm (E.point (0, 1)) = p := by simp [E.norm_point]

example : E.point (1, 0) ≠ E.point (0, 1) := E.point_injective.ne (by decide)

example {q : ℕ} (hq : Split p q) :
    idealClass p (𝓞 K) (E.pair q).1 = (idealClass p (𝓞 K) (E.pair q).2)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← map_mul]
  exact idealClass_natCast (E.pair_spec hq).1

example {q : ℕ} (hq : Split p q) :
    slope E.coord ((E.pair q).1 * (E.pair q).2) = 0 :=
  slope_natCast E.coord (E.pair_spec hq).1
