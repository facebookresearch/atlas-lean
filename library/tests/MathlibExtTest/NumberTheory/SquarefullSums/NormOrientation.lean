/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.NormOrientation

/-!
# Tests for positive squarefull summands at slope zero
-/

open MathlibExt.NumberTheory.SquarefullSums

open NumberField

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

example (I : away p (𝓞 K)) {z : 𝓞 K}
    (hz : (I : Ideal (𝓞 K)) = Ideal.span {z}) (hy : (p : ℤ) ∣ (E.coord z).im)
    (hn : ¬IsSquare (Ideal.absNorm (I : Ideal (𝓞 K)))) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.IsKFull 2 a ∧ Nat.IsKFull 2 b ∧
      Ideal.absNorm (I : Ideal (𝓞 K)) = a + b := by
  have hc : idealClass p (𝓞 K) I = 1 := by
    rw [idealClass_eq_one, hz]
    infer_instance
  have hs : slope E.coord I = 0 := by
    rw [slope_eq E.coord hz, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hy, zero_div]
  obtain ⟨a, b, ha, hb, he⟩ := E.squarefull_of_slope_zero I hc hs hn
  exact ⟨a, b, Nat.pos_of_ne_zero ha.1, Nat.pos_of_ne_zero hb.1, ha, hb, he⟩
