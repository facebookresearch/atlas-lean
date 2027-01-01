/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauGrowth
import MathlibExt.Analysis.Complex.PhragmenLindelofPolynomial

/-!
# Growth across the critical strip

Apply the polynomial Phragmén–Lindelöf theorem after clearing the possible pole at one.
The estimate outside the fixed strip already has the required dependence on the real part.
-/

open Complex Filter Metric

namespace MetaMathlibExt.SelbergClassFunction

private lemma strip_growth {g : ℂ → ℂ} (hg : Continuous g) {ρ A : ℝ}
    (h : ∀ z, ‖g z‖ ≤ A * Real.exp (‖z‖ ^ ρ)) {H : ℝ} (hH : 1 ≤ H) :
    ∃ c : ℝ, c < Real.pi / (2 - -H) ∧ ∃ B : ℝ, ∀ z : ℂ, -H < z.re → z.re < 2 →
      ‖g z‖ ≤ Real.exp (B * Real.exp (c * |z.im|)) := by
  obtain ⟨c, hc, hc'⟩ := exists_between (show 0 < Real.pi / (2 - -H) by
    exact div_pos Real.pi_pos (by linarith))
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((isLittleO_rpow_exp_pos_mul_atTop ρ hc).bound zero_lt_one)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hg.continuousOn
  let D := Real.exp (c * (H + 2))
  have hD : 0 ≤ D := (Real.exp_pos _).le
  refine ⟨c, hc', max M |A| + D, fun z hl hr ↦ ?_⟩
  have he : 1 ≤ Real.exp (c * |z.im|) := Real.one_le_exp (by positivity)
  have hA := le_mul_of_one_le_right (le_trans (abs_nonneg A) (le_max_right M |A|)) he
  rw [add_mul]
  rcases le_total ‖z‖ R with hz | hz
  · apply (hM z (by simpa using hz)).trans
    linarith [Real.add_one_le_exp (max M |A| * Real.exp (c * |z.im|) + D * Real.exp (c * |z.im|)),
      mul_nonneg hD (Real.exp_pos (c * |z.im|)).le, le_max_left M |A|]
  rw [Real.exp_add]
  apply (h z).trans
  apply mul_le_mul _ _ (Real.exp_pos _).le (Real.exp_pos _).le
  · linarith [Real.add_one_le_exp (max M |A| * Real.exp (c * |z.im|)), le_abs_self A,
      le_max_right M |A|]
  · apply Real.exp_le_exp.mpr
    have hrho := hR _ hz
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul] at hrho
    refine (le_abs_self _).trans (hrho.trans ?_)
    unfold D
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((norm_le_abs_re_add_abs_im z).trans (by gcongr; exact abs_le.mpr ⟨by linarith,
        by linarith⟩)) hc.le)

private lemma strip_polynomial (F : SelbergClassFunction) {H K : ℝ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hleft : ∀ s : ℂ, H ≤ -s.re → -s.re ≤ |s.im| → ‖F.toFun s‖ ≤ |s.im| ^ (K * -s.re)) :
    ∃ M α : ℝ, 0 ≤ α ∧ ∀ s : ℂ, -H ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖F.toFun s‖ ≤ M * (1 + |s.im|) ^ α := by
  obtain ⟨C, hC⟩ := F.exists_norm_le_on_right
  obtain ⟨m, g, hg, ⟨ρ, A, h⟩, hgf⟩ := F.analyticContinuation
  let α : ℝ := 2 * m + K * H
  have hα : 0 ≤ α := by unfold α; positivity
  obtain ⟨D, -, hD⟩ := PhragmenLindelof.exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip
    (-H) 2 α (by linarith) hα
  let R := max (max H 2) C
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (2 * R)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hbd (z : ℂ) (hz : z.re = -H ∨ z.re = 2) :
      ‖g z‖ ≤ max 1 B * (1 + |z.im|) ^ α := by
    have hR : H ≤ R := (le_max_left H 2).trans (le_max_left _ _)
    have hR₂ : 2 ≤ R := (le_max_right H 2).trans (le_max_left _ _)
    have hre : |z.re| ≤ R := by rcases hz with hz | hz <;> rw [abs_le] <;> constructor <;> linarith
    have ht : 1 ≤ 1 + |z.im| := le_add_of_nonneg_right (abs_nonneg _)
    rcases le_total |z.im| R with hsmall | hlarge
    · have hzR : z ∈ closedBall (0 : ℂ) (2 * R) := by
        rw [mem_closedBall, dist_zero_right]
        linarith [norm_le_abs_re_add_abs_im z]
      apply (hB z hzR).trans
      exact (le_max_right _ _).trans (le_mul_of_one_le_right
        (zero_le_one.trans (le_max_left _ _)) (Real.one_le_rpow ht hα))
    have hz₁ : z ≠ 1 := by rintro rfl; simp at hlarge; linarith
    rw [hgf z hz₁, norm_mul, norm_pow]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (le_max_left 1 B))
    unfold α
    rw [Real.rpow_add (by positivity), Real.rpow_mul_natCast (by positivity), Real.rpow_two]
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · apply pow_le_pow_left₀ (norm_nonneg _)
      have h₁ := norm_sub_le z 1
      rw [norm_one] at h₁
      nlinarith [norm_le_abs_re_add_abs_im z]
    · rcases hz with hz | hz
      · have hl := hleft z (by linarith) (by linarith)
        rw [hz, neg_neg] at hl
        exact hl.trans (Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by positivity))
      · have h₁ : 1 ≤ K * H := hK.trans (le_mul_of_one_le_right (zero_le_one.trans hK) hH)
        apply ((hC z hz.ge).trans ((le_max_right _ _).trans hlarge)).trans
        exact (by linarith : |z.im| ≤ 1 + |z.im|).trans
          (by simpa using Real.rpow_le_rpow_of_exponent_le ht h₁)
  refine ⟨D * max 1 B, α, hα, fun z hl hr ht ↦ ?_⟩
  have hB' := hD g (max 1 B) (zero_le_one.trans (le_max_left _ _)) hg.diffContOnCl
    (strip_growth hg.continuous h hH) (fun z hz ↦ hbd z (.inl hz))
    (fun z hz ↦ hbd z (.inr hz)) z hl hr
  have hs : 1 ≤ ‖z - 1‖ := ht.trans (by simpa using abs_im_le_norm (z - 1))
  have hne : z ≠ 1 := by rintro rfl; norm_num at hs
  rw [hgf z hne, norm_mul, norm_pow] at hB'
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hs)).trans hB'

/-- For sufficiently large absolute imaginary part and `|re s| ≤ |im s|`, a function in the
Selberg class satisfies `‖F(s)‖ ≤ |im s|^(K (1 + |re s|))` for a fixed `K ≥ 1`. -/
public theorem exists_norm_le_rpow_of_abs_re_le_abs_im (F : SelbergClassFunction) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℂ, T ≤ |s.im| → |s.re| ≤ |s.im| →
      ‖F.toFun s‖ ≤ |s.im| ^ (K * (1 + |s.re|)) := by
  obtain ⟨H, K, hH, hK, hleft⟩ := F.exists_norm_le_rpow_on_left
  obtain ⟨C, hC⟩ := F.exists_norm_le_on_right
  obtain ⟨M, α, hα, h⟩ := strip_polynomial F hH hK hleft
  refine ⟨max K (1 + 2 * α), hK.trans (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop C,
    eventually_ge_atTop M] with T ht hc hm
  intro s hs hr
  have ht₁ : 1 ≤ |s.im| := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hmax := le_mul_of_one_le_right (zero_le_one.trans (hK.trans (le_max_left K (1 + 2 * α))))
    (le_add_of_nonneg_right (abs_nonneg s.re) : 1 ≤ 1 + |s.re|)
  rcases le_total s.re (-H) with hl | hl
  · refine (hleft s (by linarith) ((neg_le_abs _).trans hr)).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le ht₁
    exact mul_le_mul (le_max_left _ _) (by linarith [neg_le_abs s.re]) (by linarith)
      (by positivity)
  rcases le_total 2 s.re with h₂ | h₂
  · refine ((hC s h₂).trans (hc.trans hs)).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le ht₁ (hK.trans ((le_max_left _ _).trans hmax))
  apply (h s hl h₂ ht₁).trans
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le ht₁ ((le_max_right _ _).trans hmax))
  rw [Real.rpow_add ht₀, Real.rpow_one, Real.rpow_mul ht₀.le, Real.rpow_two]
  apply mul_le_mul (hm.trans hs) _ (by positivity) ht₀.le
  exact Real.rpow_le_rpow (by positivity) (by nlinarith) hα

end MetaMathlibExt.SelbergClassFunction
