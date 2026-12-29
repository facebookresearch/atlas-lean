/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedClassThirtyTwo
import Mathlib.Tactic.LinearCombination

/-! # The class - C32 sets have the same counts, not the same words -/

namespace MetaMathlibExt.SignedClass32Test

open PowerSeries

private abbrev B (v : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, !v⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, false⟩}

-- The last zero changes its bar: each word is accepted by just one of the two pattern sets.
example :
    let a : Fin 3 → ℕ × Bool := ![(0, false), (1, true), (0, false)]
    let b : Fin 3 → ℕ × Bool := ![(0, false), (1, true), (0, true)]
    (∀ p ∈ B false, ¬ SignedInvSeqContains a p) ∧ SignedInvSeqContains a ⟨.gt, true, false⟩ ∧
      (∀ p ∈ B true, ¬ SignedInvSeqContains b p) ∧ SignedInvSeqContains b ⟨.gt, true, true⟩ := by
  unfold SignedInvSeqContains
  decide

example : signedInvAvoidCount (B false) 6 = 152 ∧ signedInvAvoidCount (B true) 6 = 152 := by
  let F := signedInvAvoidGF (B false)
  have e : F - X * (6 • F - X * (12 • F - X * (9 • F - X * (2 • F)))) =
      1 - 4 * X + 5 * X ^ 2 - 3 * X ^ 3 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    have h : (1 - X) * (1 - 2 * X) * (1 - 3 * X + X ^ 2) * F = 1 - 4 * X + 5 * X ^ 2 - 3 * X ^ 3 :=
      signedInvSeq_wilf_and_gf_b1b0_b0b1_b00_01.2
    linear_combination h
  have c (n : ℕ) := congrArg (coeff n) e
  have h0 := c 0; have h1 := c 1; have h2 := c 2; have h3 := c 3
  have h4 := c 4; have h5 := c 5; have h6 := c 6
  norm_num [map_sub, map_add, coeff_succ_X_mul, coeff_zero_X_mul, coeff_X_pow, coeff_X, coeff_one,
    map_nsmul, coeff_ofNat_mul] at h0 h1 h2 h3 h4 h5 h6
  have left : signedInvAvoidCount (B false) 6 = 152 := by
    have : coeff 6 F = 152 := by linarith
    exact_mod_cast (coeff_signedInvAvoidGF (B false) 6).symm.trans this
  exact ⟨left, (congrFun signedInvSeq_wilf_and_gf_b1b0_b0b1_b00_01.1 6).symm.trans left⟩

end MetaMathlibExt.SignedClass32Test
