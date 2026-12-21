/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.PhragmenLindelofHalfStrip

@[expose] public section

open Complex Set Filter

-- The upper half-strip statement for a complex-valued function.
example {a b T M : ℝ} {f : ℂ → ℂ} (hd : DiffContOnCl ℂ f (Ioo a b ×ℂ Ioi T))
    (hgr : ∃ c < Real.pi / (b - a), ∃ B,
      f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (Ioo a b ×ℂ Ioi T)]
        fun w ↦ Real.exp (B * Real.exp (c * |w.im|)))
    (ha : ∀ w : ℂ, w.re = a → T ≤ w.im → ‖f w‖ ≤ M)
    (hb : ∀ w : ℂ, w.re = b → T ≤ w.im → ‖f w‖ ≤ M)
    (hT : ∀ w : ℂ, w.im = T → a ≤ w.re → w.re ≤ b → ‖f w‖ ≤ M) :
    ∀ w : ℂ, a ≤ w.re → w.re ≤ b → T ≤ w.im → ‖f w‖ ≤ M :=
  PhragmenLindelof.upper_vertical_half_strip hd hgr ha hb hT

-- The lower half-strip statement for a complex-valued function, with top edge `im w = T`.
example {a b T M : ℝ} {f : ℂ → ℂ} (hd : DiffContOnCl ℂ f (Ioo a b ×ℂ Iio T))
    (hgr : ∃ c < Real.pi / (b - a), ∃ B,
      f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (Ioo a b ×ℂ Iio T)]
        fun w ↦ Real.exp (B * Real.exp (c * |w.im|)))
    (ha : ∀ w : ℂ, w.re = a → w.im ≤ T → ‖f w‖ ≤ M)
    (hb : ∀ w : ℂ, w.re = b → w.im ≤ T → ‖f w‖ ≤ M)
    (hT : ∀ w : ℂ, w.im = T → a ≤ w.re → w.re ≤ b → ‖f w‖ ≤ M) :
    ∀ w : ℂ, a ≤ w.re → w.re ≤ b → w.im ≤ T → ‖f w‖ ≤ M :=
  PhragmenLindelof.lower_vertical_half_strip hd hgr ha hb hT

-- The growth rate may be negative: here `c = -1` and `B = 0`, for the half-strip
-- `0 < re w < 1`, `0 < im w`, with a function bounded by `1` everywhere.
example {f : ℂ → ℂ} (hd : DiffContOnCl ℂ f (Ioo 0 1 ×ℂ Ioi 0))
    (hf : ∀ w : ℂ, ‖f w‖ ≤ 1) (w : ℂ) (h₀ : 0 ≤ w.re) (h₁ : w.re ≤ 1) (hT : 0 ≤ w.im) :
    ‖f w‖ ≤ 1 :=
  PhragmenLindelof.upper_vertical_half_strip hd
    ⟨-1, by rw [sub_zero, div_one]; linarith [Real.pi_pos], 0,
      Asymptotics.isBigO_of_le _ fun w => by simpa using hf w⟩
    (fun w _ _ => hf w) (fun w _ _ => hf w) (fun w _ _ _ => hf w) w h₀ h₁ hT
