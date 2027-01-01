/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.KotaniExtension
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.FivePoint

/-!
# Bounds for the extended Weyl function

Uniform bounds, Hölder continuity in the phase at real energies, and a lower bound for the growth
of the Lyapunov exponent above the real axis, for the holomorphic extension of the Weyl function
across an interval of zero Lyapunov exponent.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory Metric
open scoped ComplexConjugate

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

section

variable {v : ℝ → ℝ} {B : ℝ}

private theorem sum_geometric_le {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / (1 + ε ^ 2)) ^ (j + 1) ≤ 1 / ε ^ 2 := by
  have hr1 : 1 / (1 + ε ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have : 0 < ε ^ 2 := by positivity
    linarith
  have hr0 : 0 ≤ 1 / (1 + ε ^ 2) := by positivity
  have h1 : ∑ j ∈ Finset.range N, (1 / (1 + ε ^ 2)) ^ (j + 1) =
      1 / (1 + ε ^ 2) * ∑ j ∈ Finset.range N, (1 / (1 + ε ^ 2)) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
  have h2 : ∑ j ∈ Finset.range N, (1 / (1 + ε ^ 2)) ^ j ≤ (1 - 1 / (1 + ε ^ 2))⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun j _ ↦ by positivity
  rw [h1]
  calc 1 / (1 + ε ^ 2) * ∑ j ∈ Finset.range N, (1 / (1 + ε ^ 2)) ^ j
      ≤ 1 / (1 + ε ^ 2) * (1 - 1 / (1 + ε ^ 2))⁻¹ := by gcongr
    _ = 1 / ε ^ 2 := by
        have : (1 : ℝ) - 1 / (1 + ε ^ 2) = ε ^ 2 / (1 + ε ^ 2) := by field_simp; ring
        rw [this]
        field_simp

/- The Weyl function is Lipschitz in the phase, away from the real axis. -/
private theorem norm_weylM_sub_le (hB : ∀ x, |v x| ≤ B) {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hLip : ∀ a b, |v a - v b| ≤ Cv * |a - b|) {ε R : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (α x y : ℝ)
    {z : ℂ} (hz : ε ≤ z.im) (hR : ‖z‖ ≤ R) :
    ‖weylM v α x z - weylM v α y z‖ ≤
      1 / (ε * imLower ε (R + B)) * (1 / ε ^ 2) * Cv * |x - y| := by
  have hc : 0 < imLower ε (R + B) := imLower_pos hε
    (add_nonneg ((norm_nonneg _).trans hR) ((abs_nonneg _).trans (hB 0)))
  have h1 : ∀ N : ℕ, ‖weylM v α x z - weylM v α y z‖ ≤
      1 / (ε * imLower ε (R + B)) * (1 / ε ^ 2) * Cv * |x - y| +
        1 / (ε * imLower ε (R + B)) * (1 / (1 + ε ^ 2)) ^ N * (2 / ε) := by
    intro N
    have h2 := norm_cfracLim_sub_cfracLim_le (w := weylCoeff v α x z) (w' := weylCoeff v α y z)
      (B := R + B) hε hε1 (fun j ↦ by rw [weylCoeff_im]; exact hz)
      (fun j ↦ (norm_weylCoeff_le hB α x z j).trans (by gcongr))
      (fun j ↦ by rw [weylCoeff_im]; exact hz)
      (fun j ↦ (norm_weylCoeff_le hB α y z j).trans (by gcongr)) N
    refine h2.trans ?_
    gcongr ?_ + _
    have h3 : ∀ j, ‖weylCoeff v α x z j - weylCoeff v α y z j‖ ≤ Cv * |x - y| := by
      intro j
      rw [weylCoeff, weylCoeff, sub_sub_sub_cancel_left, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]
      refine (hLip _ _).trans (le_of_eq ?_)
      congr 2
      ring
    calc 1 / (ε * imLower ε (R + B)) * ∑ j ∈ Finset.range N,
          (1 / (1 + ε ^ 2)) ^ (j + 1) * ‖weylCoeff v α x z j - weylCoeff v α y z j‖
        ≤ 1 / (ε * imLower ε (R + B)) * ∑ j ∈ Finset.range N,
          (1 / (1 + ε ^ 2)) ^ (j + 1) * (Cv * |x - y|) := by
          gcongr with j _
          exact h3 j
      _ = 1 / (ε * imLower ε (R + B)) *
          ((∑ j ∈ Finset.range N, (1 / (1 + ε ^ 2)) ^ (j + 1)) * (Cv * |x - y|)) := by
          rw [Finset.sum_mul]
      _ ≤ 1 / (ε * imLower ε (R + B)) * (1 / ε ^ 2 * (Cv * |x - y|)) := by
          gcongr
          exact sum_geometric_le hε N
      _ = _ := by ring
  have h2 := (tendsto_geometric_bound hε (1 / (ε * imLower ε (R + B)))).const_add
    (1 / (ε * imLower ε (R + B)) * (1 / ε ^ 2) * Cv * |x - y|)
  rw [add_zero] at h2
  exact ge_of_tendsto h2 (Eventually.of_forall h1)

end

namespace KotExt

variable {v : ℝ → ℝ} {B α E₀ ρ : ℝ} {M : ℝ → ℂ → ℂ}

/- Reduction of a statement about all phases to a period. -/
private theorem forall_phase {P : (ℂ → ℂ) → Prop} (h : KotExt v α E₀ ρ M)
    (hP : ∀ x ∈ Icc (0 : ℝ) 1, P (M x)) (x : ℝ) : P (M x) := by
  obtain ⟨y, hy, hxy⟩ := (show Function.Periodic M 1 from h.per).exists_mem_Ico₀ one_pos x
  rw [hxy]
  exact hP y ⟨hy.1, hy.2.le⟩

/-- Let `M` extend the Weyl function to the disc of radius `ρ > 0` around `E₀` (`KotExt`). There are
positive constants `C` and `c` with `‖M x z‖ ≤ C` and `Im (M x z) ≥ c` for all phases `x` and all
`z` in the closed disc of radius `ρ / 2` around `E₀`. -/
theorem exists_bounds (h : KotExt v α E₀ ρ M) (hρ : 0 < ρ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x, ∀ z ∈ closedBall (E₀ : ℂ) (ρ / 2),
      ‖M x z‖ ≤ C ∧ c ≤ (M x z).im := by
  have hsub : closedBall (E₀ : ℂ) (ρ / 2) ⊆ ball (E₀ : ℂ) ρ := closedBall_subset_ball (by linarith)
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (E₀ : ℂ) (ρ / 2)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : ContinuousOn (fun p : ℝ × ℂ ↦ M p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ closedBall (E₀ : ℂ) (ρ / 2)) :=
    h.cont.mono (prod_mono (subset_univ _) hsub)
  have hne : (Icc (0 : ℝ) 1 ×ˢ closedBall (E₀ : ℂ) (ρ / 2)).Nonempty :=
    ⟨(0, (E₀ : ℂ)), by simp, mem_closedBall_self (by positivity)⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨p, hp, hpmin⟩ := hK.exists_isMinOn hne (Complex.continuous_im.comp_continuousOn hc)
  refine ⟨max C 1, (M p.1 p.2).im, by positivity, h.im_pos p.1 p.2 (hsub hp.2), ?_⟩
  refine h.forall_phase (P := fun f ↦ ∀ z ∈ closedBall (E₀ : ℂ) (ρ / 2),
    ‖f z‖ ≤ max C 1 ∧ (M p.1 p.2).im ≤ (f z).im) fun x hx z hz ↦ ⟨?_, ?_⟩
  · exact (hC (x, z) ⟨hx, hz⟩).trans (le_max_left _ _)
  · exact hpmin (show ((x, z) : ℝ × ℂ) ∈ _ from ⟨hx, hz⟩)

/- Lipschitz bound in the phase away from the real axis. -/
private theorem exists_lipschitz (h : KotExt v α E₀ ρ M) (hB : ∀ x, |v x| ≤ B) {Cv : ℝ}
    (hCv : 0 ≤ Cv) (hLip : ∀ a b, |v a - v b| ≤ Cv * |a - b|) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ∀ z ∈ ball (E₀ : ℂ) ρ, ε ≤ |z.im| → ‖M x z - M y z‖ ≤ C * |x - y| := by
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  set R : ℝ := |E₀| + |ρ| with hR
  have hc : 0 < imLower ε' (R + B) := imLower_pos hε'0
    (add_nonneg (by positivity) ((abs_nonneg _).trans (hB 0)))
  set C : ℝ := 1 / (ε' * imLower ε' (R + B)) * (1 / ε' ^ 2) * Cv with hC
  have hC0 : 0 ≤ C := by positivity
  have hzR : ∀ z ∈ ball (E₀ : ℂ) ρ, ‖z‖ ≤ R := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖(E₀ : ℂ) + (z - E₀)‖ := by ring_nf
      _ ≤ ‖(E₀ : ℂ)‖ + ‖z - E₀‖ := norm_add_le _ _
      _ ≤ |E₀| + |ρ| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        gcongr
        exact hz.le.trans (le_abs_self _)
  refine ⟨C + Cv, by positivity, fun x y z hz hzε ↦ ?_⟩
  have hne : z.im ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hzε
    linarith
  rcases lt_or_gt_of_ne hne with h0 | h0
  · have h1 : 0 < (conj z).im := by simpa using h0
    have h2 : ε' ≤ (conj z).im := by
      rw [abs_of_neg h0] at hzε
      simp only [Complex.conj_im]
      exact (min_le_left _ _).trans hzε
    rw [h.low x z hz h0, h.low y z hz h0, ← map_sub, RCLike.norm_conj]
    have h3 := norm_weylM_sub_le hB hCv hLip hε'0 (min_le_right _ _) (-α) x y h2
      (R := R) (by rw [RCLike.norm_conj]; exact hzR z hz)
    have h4 : weylStar v α x (conj z) - weylStar v α y (conj z) =
        ((v x - v y : ℝ) : ℂ) - (weylM v (-α) x (conj z) - weylM v (-α) y (conj z)) := by
      simp only [weylStar]; push_cast; ring
    rw [h4]
    calc _ ≤ ‖((v x - v y : ℝ) : ℂ)‖ + ‖weylM v (-α) x (conj z) - weylM v (-α) y (conj z)‖ :=
          norm_sub_le _ _
      _ ≤ Cv * |x - y| + C * |x - y| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact add_le_add (hLip x y) h3
      _ = _ := by ring
  · have h2 : ε' ≤ z.im := by
      rw [abs_of_pos h0] at hzε
      exact (min_le_left _ _).trans hzε
    rw [h.up x z hz h0, h.up y z hz h0]
    refine (norm_weylM_sub_le hB hCv hLip hε'0 (min_le_right _ _) α x y h2 (hzR z hz)).trans ?_
    have : 0 ≤ Cv * |x - y| := by positivity
    change C * |x - y| ≤ (C + Cv) * |x - y|
    linarith

/- Discs around real points close to the centre. -/
private theorem closedBall_subset_of_real {E₀ ρ E : ℝ} (hE : |E - E₀| ≤ ρ / 4) :
    closedBall (E : ℂ) (ρ / 4) ⊆ closedBall (E₀ : ℂ) (ρ / 2) := by
  refine closedBall_subset_closedBall' ?_
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- Let `v` be bounded and Lipschitz with a constant `Cv ≥ 0`, and let `M` extend its Weyl function
to the disc of radius `ρ > 0` around `E₀` (`KotExt`). There is a constant `C > 0` with
`‖M x E - M y E‖ ^ 5 ≤ C |x - y| ^ 4` for all phases `x, y` and all real `E` with
`|E - E₀| ≤ ρ / 4`: at these energies `M` is Hölder continuous in the phase with exponent
`4 / 5`. -/
theorem exists_holder (h : KotExt v α E₀ ρ M) (hρ : 0 < ρ) (hB : ∀ x, |v x| ≤ B) {Cv : ℝ}
    (hCv : 0 ≤ Cv) (hLip : ∀ a b, |v a - v b| ≤ Cv * |a - b|) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ∀ E : ℝ, |E - E₀| ≤ ρ / 4 →
      ‖M x E - M y E‖ ^ 5 ≤ C * |x - y| ^ 4 := by
  obtain ⟨C₁, c₁, hC₁, -, hb⟩ := h.exists_bounds hρ
  obtain ⟨C₂, hC₂, hl⟩ := h.exists_lipschitz hB hCv hLip (show 0 < ρ / 4 / 10 by positivity)
  refine ⟨2 * C₁ * C₂ ^ 4 + 1, by positivity, fun x y E hE ↦ ?_⟩
  have hsub := closedBall_subset_of_real hE
  have hsub2 : closedBall (E₀ : ℂ) (ρ / 2) ⊆ ball (E₀ : ℂ) ρ := closedBall_subset_ball (by linarith)
  have hA : ∀ ζ ∈ closedBall (E : ℂ) (ρ / 4), ‖M x ζ - M y ζ‖ ≤ 2 * C₁ := by
    intro ζ hζ
    calc ‖M x ζ - M y ζ‖ ≤ ‖M x ζ‖ + ‖M y ζ‖ := norm_sub_le _ _
      _ ≤ C₁ + C₁ := add_le_add (hb x ζ (hsub hζ)).1 (hb y ζ (hsub hζ)).1
      _ = 2 * C₁ := by ring
  have hkey : ‖M x E - M y E‖ ^ 5 ≤ 2 * C₁ * (C₂ * |x - y|) ^ 4 := by
    rcases le_or_gt (C₂ * |x - y|) (2 * C₁) with hle | hgt
    · refine norm_pow_five_le (f := fun z ↦ M x z - M y z) (z₀ := (E : ℂ)) (r := ρ / 4)
        (by positivity) ?_ (by rw [Complex.ofReal_im, abs_zero]; positivity) (by positivity) hle
        ?_ ?_
      · apply DifferentiableOn.diffContOnCl
        rw [closure_ball _ (by positivity)]
        exact ((h.diff x).sub (h.diff y)).mono (hsub.trans hsub2)
      · exact fun ζ hζ ↦ hA ζ (sphere_subset_closedBall hζ)
      · exact fun ζ hζ hζ' ↦ hl x y ζ (hsub2 (hsub (sphere_subset_closedBall hζ))) hζ'
    · have h1 := hA E (mem_closedBall_self (by positivity))
      calc ‖M x E - M y E‖ ^ 5 ≤ (2 * C₁) ^ 5 := by gcongr
        _ = 2 * C₁ * (2 * C₁) ^ 4 := by ring
        _ ≤ 2 * C₁ * (C₂ * |x - y|) ^ 4 := by gcongr
  calc ‖M x E - M y E‖ ^ 5 ≤ 2 * C₁ * (C₂ * |x - y|) ^ 4 := hkey
    _ = 2 * C₁ * C₂ ^ 4 * |x - y| ^ 4 := by ring
    _ ≤ (2 * C₁ * C₂ ^ 4 + 1) * |x - y| ^ 4 := by gcongr; linarith

/- The Green function has imaginary part bounded below near the centre. -/
private theorem exists_greenG_im_ge (h : KotExt v α E₀ ρ M) (hρ : 0 < ρ) (hB : ∀ x, |v x| ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, ∀ z ∈ closedBall (E₀ : ℂ) (ρ / 2), 0 < z.im →
      c ≤ (greenG v α x z).im := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hb⟩ := h.exists_bounds hρ
  have hsub2 : closedBall (E₀ : ℂ) (ρ / 2) ⊆ ball (E₀ : ℂ) ρ := closedBall_subset_ball (by linarith)
  refine ⟨c₁ / (2 * C₁) ^ 2, by positivity, fun x z hz hz0 ↦ ?_⟩
  have hcz : conj z ∈ closedBall (E₀ : ℂ) (ρ / 2) := by
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    rwa [show conj z - (E₀ : ℂ) = conj (z - E₀) by simp, RCLike.norm_conj]
  have h1 : weylM v α x z = M x z := (h.up x z (hsub2 hz) hz0).symm
  have h2 : weylStar v α x z = conj (M x (conj z)) := by
    rw [h.low x (conj z) (hsub2 hcz) (by simpa using hz0), Complex.conj_conj, Complex.conj_conj]
  have h3 := hb x z hz
  have h4 := hb x (conj z) hcz
  have h5 : ‖weylStar v α x z - weylM v α x z‖ ≤ 2 * C₁ := by
    rw [h1, h2]
    calc _ ≤ ‖conj (M x (conj z))‖ + ‖M x z‖ := norm_sub_le _ _
      _ ≤ C₁ + C₁ := by rw [RCLike.norm_conj]; exact add_le_add h4.1 h3.1
      _ = 2 * C₁ := by ring
  have h6 : c₁ ≤ -(weylStar v α x z - weylM v α x z).im := by
    rw [h1, h2, Complex.sub_im, Complex.conj_im]
    linarith [h3.2, h4.2]
  have h7 := weylStar_sub_weylM_ne_zero hB α x hz0
  have h8 : 0 < ‖weylStar v α x z - weylM v α x z‖ := norm_pos_iff.mpr h7
  rw [greenG, one_div, Complex.inv_im, Complex.normSq_eq_norm_sq]
  exact div_le_div₀ (hc₁.le.trans h6) h6 (by positivity) (by gcongr)

/-- Let `v` be continuous, `1`-periodic and bounded, and let its Weyl function extend to the disc of
radius `ρ > 0` around `E₀` (`KotExt`). There is a constant `c > 0` such that the Lyapunov exponent
`L` satisfies `c ε ≤ L (E₀ + 2 i ε) - L (E₀ + i ε)` for `0 < ε ≤ ρ / 4`. -/
theorem exists_lyap_growth (h : KotExt v α E₀ ρ M) (hρ : 0 < ρ) (hv : Continuous v)
    (hp : Function.Periodic v 1) (hB : ∀ x, |v x| ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ρ / 4 →
      c * ε ≤ lyap v α (E₀ + (2 * ε : ℝ) * I) - lyap v α (E₀ + ε * I) := by
  obtain ⟨c, hc, hg⟩ := h.exists_greenG_im_ge hρ hB
  refine ⟨c, hc, fun ε hε hερ ↦ ?_⟩
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ lyap v α (E₀ + s * I))
      (∫ x in (0 : ℝ)..1, greenG v α x (E₀ + t * I)).im t := fun t ht ↦
    hasDerivAt_lyap hv hp hB α E₀ ht
  have hge : ∀ t : ℝ, 0 < t → t ≤ ρ / 2 →
      c ≤ (∫ x in (0 : ℝ)..1, greenG v α x (E₀ + t * I)).im := by
    intro t ht htρ
    have him : 0 < ((E₀ : ℂ) + t * I).im := by simpa using ht
    have hmem : (E₀ : ℂ) + t * I ∈ closedBall (E₀ : ℂ) (ρ / 2) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      exact htρ
    have hcG : Continuous fun x ↦ greenG v α x (E₀ + t * I) :=
      continuous_of_continuousOn_prod (continuousOn_greenG_prod hv hB α) him
    have h3 := Complex.imCLM.intervalIntegral_comp_comm (hcG.intervalIntegrable (μ := volume) 0 1)
    simp only [Complex.imCLM_apply] at h3
    rw [← h3]
    have h4 : ∫ _x in (0 : ℝ)..1, c ≤ ∫ x in (0 : ℝ)..1, (greenG v α x (E₀ + t * I)).im :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        ((Complex.continuous_im.comp hcG).intervalIntegrable _ _) fun x _ ↦ hg x _ hmem him
    simpa using h4
  have hmono : MonotoneOn (fun s : ℝ ↦ lyap v α (E₀ + s * I) - c * s) (Icc ε (2 * ε)) := by
    have hd' : ∀ t ∈ Icc ε (2 * ε), HasDerivAt (fun s : ℝ ↦ lyap v α (E₀ + s * I) - c * s)
        ((∫ x in (0 : ℝ)..1, greenG v α x (E₀ + t * I)).im - c * 1) t := fun t ht ↦
      (hd t (hε.trans_le ht.1)).sub ((hasDerivAt_id t).const_mul c)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hd' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' := interior_subset ht
    rw [(hd' t ht').deriv]
    linarith [hge t (hε.trans_le ht'.1) (by linarith [ht'.2])]
  have h5 := hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
    (by linarith)
  beta_reduce at h5
  linarith

end KotExt

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
