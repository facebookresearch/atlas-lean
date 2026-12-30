/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.IdealFactors

/-!
# Tests for the prime ideal induction
-/

open MathlibExt.NumberTheory.SquarefullSums

open NumberField

variable {p q : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

example (b : Bool) : Ideal.absNorm (E.factor 2 b) = 2 := by
  classical
  simp [E.norm_factor Nat.prime_two, localNorm]

example (h : Split p q) (b : Bool) : Ideal.absNorm (E.factor q b) = q := by
  classical
  simp [E.norm_factor h.1, localNorm, h]

example {I : Ideal (𝓞 K)} (hn : Ideal.absNorm I = 1) : I = 1 := by
  have h0 : I ≠ 0 := by
    rintro rfl
    simp at hn
  apply E.factor_induction I h0 (C := fun A => A = 1) rfl
  · rintro A B rfl rfl
    exact one_mul _
  · intro q hq hd
    rw [hn] at hd
    exact (hq.not_dvd_one hd).elim
