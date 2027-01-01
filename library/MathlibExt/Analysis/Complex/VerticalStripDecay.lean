/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Transfer of decay across a strip with a pole at one

Let `0 < b < c` and `d : ℕ`. Suppose `F(s) = G(s)/(s-1)^d` for all `s ≠ 1` and `G` is
complex differentiable at every point of the closed strip `b ≤ Re s ≤ c`. Fix real
`C,A,B,U`. At heights `|Im s| ≥ U` assume `‖F(s)‖ ≤ C |Im s|^A` throughout the strip
and `|Im s| ‖F(s)‖⁴ ≤ B` on both edges. Applying Phragmén–Lindelöf after cancelling
the pole gives a real `D ≥ 0` with `‖F(s)‖ ≤ D/|Im s|^(1/4)` throughout the strip
for `|Im s| ≥ 1`.
-/

open Complex Set Filter Asymptotics
open scoped Topology

namespace PhragmenLindelof

variable {b c : ℝ} {F G : ℂ → ℂ} {d : ℕ}

private lemma bounded_strip (hbc : b < c)
    (hg : ∀ s : ℂ, s.re ∈ Icc b c → DifferentiableAt ℂ G s)
    {C A B U : ℝ} (hC : 0 ≤ C)
    (hpoly : ∀ s : ℂ, s.re ∈ Icc b c → U ≤ |s.im| → ‖G s‖ ≤ C * |s.im| ^ A)
    (hside : ∀ s : ℂ, s.re = b ∨ s.re = c → U ≤ |s.im| → ‖G s‖ ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, s.re ∈ Icc b c → ‖G s‖ ≤ M := by
  have hc : ContinuousOn G (Icc b c ×ℂ Icc (-U) U) := fun s hs =>
    (hg s hs.1).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hc
  let M := max (max K B) 0
  have hbound (s : ℂ) (hs : s.re = b ∨ s.re = c) : ‖G s‖ ≤ M := by
    rcases le_total U |s.im| with ht | ht
    · exact (hside s hs ht).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have hr : s.re ∈ Icc b c := by rcases hs with h | h <;> simp [h, hbc.le]
      exact (hK s ⟨hr, abs_le.mp ht⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hd : DiffContOnCl ℂ G (re ⁻¹' Ioo b c) := by
    apply DifferentiableOn.diffContOnCl
    have hs : closure (re ⁻¹' Ioo b c) ⊆ re ⁻¹' Icc b c :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
    exact fun z hz => (hg z (hs hz)).differentiableWithinAt
  refine ⟨M, le_max_right _ _, fun s hs => vertical_strip hd ?_
    (fun z h => hbound z (.inl h)) (fun z h => hbound z (.inr h)) hs.1 hs.2⟩
  let r := Real.pi / (c - b) / 2
  have hr : 0 < r := by unfold r; exact half_pos (div_pos Real.pi_pos (sub_pos.mpr hbc))
  refine ⟨r, by unfold r; exact half_lt_self (div_pos Real.pi_pos (sub_pos.mpr hbc)),
    1, IsBigO.of_bound C ?_⟩
  rw [eventually_inf_principal, eventually_comap]
  filter_upwards [eventually_ge_atTop U, (isLittleO_rpow_exp_pos_mul_atTop A hr).def one_pos]
    with t ht hp
  rintro s rfl hs
  change U ≤ |s.im| at ht
  change s.re ∈ Ioo b c at hs
  refine (hpoly s (Ioo_subset_Icc_self hs) ht).trans (mul_le_mul_of_nonneg_left ?_ hC)
  simp only [Function.comp_apply, one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hp ⊢
  exact (le_abs_self _).trans (hp.trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)))

private lemma ratio_bounds {s : ℂ} (ht : 1 ≤ |s.im|) :
    1 / 2 ≤ ‖(s - 1) / s‖ ∧ ‖(s - 1) / s‖ ≤ 2 := by
  have h₁ := ht.trans (abs_im_le_norm s)
  have h₂ : 1 ≤ ‖s - 1‖ := ht.trans (by simpa using abs_im_le_norm (s - 1))
  have h₃ := norm_sub_le s 1
  have h₄ := norm_add_le (s - 1) 1
  rw [sub_add_cancel, norm_one] at h₄
  rw [norm_one] at h₃
  rw [norm_div, le_div_iff₀ (by linarith : 0 < ‖s‖), div_le_iff₀ (by linarith : 0 < ‖s‖)]
  constructor <;> linarith

/-- Let `0 < b < c`. Suppose `F(s) = G(s) / (s - 1)^d` off `1`, where `G` is holomorphic
at each point of the closed strip `b ≤ re s ≤ c`. If `F` grows at most polynomially there
and `|Im s| ‖F(s)‖⁴` is bounded on both edges at large height, then `F` is bounded by a
constant times `|Im s|^(-1/4)` on the whole strip for `|Im s| ≥ 1`. -/
public theorem exists_norm_le_div_rpow_of_pole (hb : 0 < b) (hbc : b < c)
    (hg : ∀ s : ℂ, s.re ∈ Icc b c → DifferentiableAt ℂ G s)
    (he : ∀ s : ℂ, s ≠ 1 → F s = G s / (s - 1) ^ d)
    {C A B U : ℝ}
    (hpoly : ∀ s : ℂ, s.re ∈ Icc b c → U ≤ |s.im| → ‖F s‖ ≤ C * |s.im| ^ A)
    (hside : ∀ s : ℂ, s.re = b ∨ s.re = c → U ≤ |s.im| → |s.im| * ‖F s‖ ^ 4 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℂ, s.re ∈ Icc b c → 1 ≤ |s.im| →
      ‖F s‖ ≤ D / |s.im| ^ (1 / 4 : ℝ) := by
  let g (s : ℂ) := s * (G s / s ^ d) ^ 4
  have hd (s : ℂ) (hs : s.re ∈ Icc b c) : DifferentiableAt ℂ g s := by
    have h0 : s ≠ 0 := fun h => (hb.trans_le hs.1).ne' (by simp [h])
    have h := hg s hs
    dsimp [g]
    fun_prop (disch := exact pow_ne_zero _ h0)
  have hnorm (s : ℂ) (ht : 1 ≤ |s.im|) :
      ‖g s‖ = ‖s‖ * ‖F s‖ ^ 4 * ‖(s - 1) / s‖ ^ (d * 4) := by
    have h1 : s ≠ 1 := by rintro rfl; norm_num at ht
    have h : G s / s ^ d = F s * ((s - 1) / s) ^ d := by
      rw [he s h1, div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h1))]
    dsimp only [g]
    rw [h, norm_mul, norm_pow, norm_mul, norm_pow, mul_pow, pow_mul, mul_assoc]
  have hc := hb.trans hbc
  let K := (c + 1) * 2 ^ (d * 4)
  have hK : 0 < K := by dsimp [K]; positivity
  have hupper (s : ℂ) (hs : s.re ∈ Icc b c) (ht : 1 ≤ |s.im|) :
      ‖g s‖ ≤ K * (|s.im| * ‖F s‖ ^ 4) := by
    have hn : ‖s‖ ≤ (c + 1) * |s.im| := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_pos (hb.trans_le hs.1)]
      nlinarith [hs.2]
    rw [hnorm s ht]
    calc
      _ ≤ (c + 1) * |s.im| * ‖F s‖ ^ 4 * 2 ^ (d * 4) := by
        gcongr
        exact (ratio_bounds ht).2
      _ = _ := by dsimp [K]; ring
  have hp (s : ℂ) (hs : s.re ∈ Icc b c) (ht : max U 1 ≤ |s.im|) :
      ‖g s‖ ≤ K * C ^ 4 * |s.im| ^ (1 + A * (4 : ℕ)) := by
    obtain ⟨htU, ht1⟩ := max_le_iff.mp ht
    refine (hupper s hs ht1).trans ?_
    rw [Real.rpow_add (by linarith : 0 < |s.im|), Real.rpow_one,
      Real.rpow_mul_natCast (abs_nonneg _)]
    calc
      _ ≤ K * (|s.im| * (C * |s.im| ^ A) ^ 4) := by gcongr; exact hpoly s hs htU
      _ = _ := by ring
  have hedge (s : ℂ) (hs : s.re = b ∨ s.re = c) (ht : max U 1 ≤ |s.im|) :
      ‖g s‖ ≤ K * B := by
    have h : s.re ∈ Icc b c := by rcases hs with h | h <;> simp [h, hbc.le]
    exact (hupper s h (max_le_iff.mp ht).2).trans
      (mul_le_mul_of_nonneg_left (hside s hs (max_le_iff.mp ht).1) hK.le)
  obtain ⟨M, hm, h⟩ := bounded_strip hbc hd (by positivity : 0 ≤ K * C ^ 4) hp hedge
  let D := M / (1 / 2 : ℝ) ^ (d * 4)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D ^ (1 / 4 : ℝ), by positivity, fun s hs ht => ?_⟩
  have ht0 : 0 < |s.im| := zero_lt_one.trans_le ht
  rw [le_div_iff₀ (by positivity : 0 < |s.im| ^ (1 / 4 : ℝ))]
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (abs_nonneg s.im), ← Real.rpow_mul_natCast hD,
    show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one, Real.rpow_one, mul_comm]
  apply (le_div_iff₀ (by positivity : 0 < (1 / 2 : ℝ) ^ (d * 4))).mpr
  refine le_trans ?_ (h s hs)
  rw [hnorm s ht]
  gcongr
  · exact abs_im_le_norm _
  · exact (ratio_bounds ht).1

end PhragmenLindelof
