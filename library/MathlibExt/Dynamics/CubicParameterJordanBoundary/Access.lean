/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Basin
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Continuation
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic

/-!
# The distinguished fixed point and an invariant cut
-/

@[expose] public section

/-!
## Iterates of the inverse branch on the right half-plane
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

theorem norm_le_of_cub_eq {lam z w : ℂ} (h : cub lam z = w) : ‖z‖ ≤ ‖lam‖ + ‖w‖ + 1 := by
  by_contra hcon
  push Not at hcon
  have h1 : w = z ^ 2 * (z + lam) := by rw [← h]; unfold cub; ring
  have h2 : ‖z‖ - ‖lam‖ ≤ ‖z + lam‖ := by
    have := norm_sub_norm_le z (-lam); rwa [norm_neg, sub_neg_eq_add] at this
  have h3 : ‖w‖ = ‖z‖ ^ 2 * ‖z + lam‖ := by rw [h1, norm_mul, norm_pow]
  have h4 := norm_nonneg lam
  have h5 := norm_nonneg w
  have h6 : 1 ≤ ‖z‖ := by linarith
  have h7 : ‖w‖ + 1 < ‖z + lam‖ := by linarith
  nlinarith [mul_self_nonneg (‖z‖ - 1)]

/- The inverse branch is jointly continuous. -/
theorem continuousAt_uncurry_invBranch {lam w : ℂ} (hlam : 0 < lam.re) (hw : w ∈ rhp) :
    ContinuousAt (Function.uncurry invBranch) (lam, w) := by
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  have hu1 : Tendsto (fun k => (u k).1) atTop (𝓝 lam) := (continuous_fst.tendsto _).comp hu
  have hu2 : Tendsto (fun k => (u k).2) atTop (𝓝 w) := (continuous_snd.tendsto _).comp hu
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hu1.eventually ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hlam)).and
      (hu2.eventually (isOpen_rhp.mem_nhds hw)))
  obtain ⟨C, hC⟩ := (hu1.norm.add hu2.norm).bddAbove_range
  have hmem : ∀ k, invBranch (u (k + N)).1 (u (k + N)).2 ∈ closedBall (0 : ℂ) (C + 1) := fun k => by
    obtain ⟨h1, h2⟩ := hN (k + N) (by omega)
    have h3 := norm_le_of_cub_eq (invBranch_mem h1 h2).2
    have h4 : ‖(u (k + N)).1‖ + ‖(u (k + N)).2‖ ≤ C := hC ⟨k + N, rfl⟩
    rw [mem_closedBall_zero_iff]; linarith
  obtain ⟨z, -, φ, hφ, hφt⟩ := (isCompact_closedBall (0 : ℂ) (C + 1)).tendsto_subseq hmem
  refine ⟨fun k => φ k + N, ?_⟩
  have hidx : Tendsto (fun k => φ k + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have hφt' : Tendsto (fun k => invBranch (u (φ k + N)).1 (u (φ k + N)).2) atTop (𝓝 z) := hφt
  -- the limit is the preimage in the half-plane
  have hc : Continuous fun q : ℂ × ℂ => cub q.1 q.2 := by unfold cub; fun_prop
  have h1 : cub lam z = w := by
    have h2 := (hc.tendsto (lam, z)).comp ((hu1.comp hidx).prodMk_nhds hφt')
    refine tendsto_nhds_unique h2 ((hu2.comp hidx).congr fun k => ?_)
    obtain ⟨a, b⟩ := hN (φ k + N) (by omega)
    exact (invBranch_mem a b).2.symm
  have h2 : 0 ≤ z.re := ge_of_tendsto' ((Complex.continuous_re.tendsto z).comp hφt') fun k => by
    obtain ⟨a, b⟩ := hN (φ k + N) (by omega)
    exact (invBranch_mem a b).1.le
  have h3 : z ∈ rhp := by
    refine lt_of_le_of_ne h2 fun h0 => ?_
    exact cub_notMem_rhp_of_re_eq_zero hlam.le h0.symm (h1 ▸ hw)
  have h4 : Function.uncurry invBranch (lam, w) = z := by
    change invBranch lam w = z
    rw [← h1]; exact invBranch_cub hlam h3 (h1 ▸ hw)
  rw [h4]; exact hφt'

/- The pseudo-hyperbolic distance to `b` in the right half-plane, as a map to the disc. -/
noncomputable def cay (b z : ℂ) : ℂ := (z - b) / (z + (starRingEnd ℂ) b)

theorem add_conj_ne_zero {b z : ℂ} (hb : b ∈ rhp) (hz : z ∈ rhp) : z + (starRingEnd ℂ) b ≠ 0 := by
  have hpos : 0 < (z + starRingEnd ℂ b).re := by
    rw [Complex.add_re, Complex.conj_re]; exact add_pos hz hb
  exact ne_of_apply_ne Complex.re hpos.ne'

theorem norm_cay_lt_one {b z : ℂ} (hb : b ∈ rhp) (hz : z ∈ rhp) : ‖cay b z‖ < 1 := by
  have h0 := add_conj_ne_zero hb hz
  rw [cay, norm_div, div_lt_one (norm_pos_iff.2 h0)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [rhp, mem_ofPred_eq] at hb hz
  simp
  nlinarith

/- The inverse of `cay b`. -/
noncomputable def cayInv (b w : ℂ) : ℂ := (b + (starRingEnd ℂ) b * w) / (1 - w)

theorem one_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h; rw [← sub_eq_zero.1 h, norm_one] at hw; exact lt_irrefl _ hw

theorem cayInv_mem {b w : ℂ} (hb : b ∈ rhp) (hw : ‖w‖ < 1) : cayInv b w ∈ rhp := by
  have h0 := one_sub_ne_zero hw
  have h1 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 h0
  have h2 : Complex.normSq w < 1 := by
    rw [← Complex.sq_norm]; exact pow_lt_one₀ (norm_nonneg _) hw two_ne_zero
  simp only [rhp, mem_ofPred_eq] at hb ⊢
  rw [cayInv, Complex.div_re, ← add_div]
  refine div_pos ?_ h1
  rw [Complex.normSq_apply] at h2
  simp
  nlinarith

theorem cay_cayInv {b w : ℂ} (hb : b ∈ rhp) (hw : ‖w‖ < 1) : cay b (cayInv b w) = w := by
  have h0 := one_sub_ne_zero hw
  have h1 := add_conj_ne_zero hb (cayInv_mem hb hw)
  have h2 : b + (starRingEnd ℂ) b ≠ 0 := add_conj_ne_zero hb hb
  rw [cay, div_eq_iff h1, cayInv]
  field_simp; ring

theorem cayInv_cay {b z : ℂ} (hb : b ∈ rhp) (hz : z ∈ rhp) : cayInv b (cay b z) = z := by
  have h1 := add_conj_ne_zero hb hz
  have h2 : b + (starRingEnd ℂ) b ≠ 0 := add_conj_ne_zero hb hb
  have h0 := one_sub_ne_zero (norm_cay_lt_one hb hz)
  rw [cayInv, div_eq_iff h0, cay]
  field_simp; ring

theorem exists_notMem_rhp (lam : ℂ) : ∃ z ∈ rhp, cub lam z ∉ rhp := by
  set T : ℝ := ‖lam‖ + 1 with hT
  have hT0 : 0 < T := by positivity
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨T / 2, T * √3 / 2⟩, by simp only [rhp, mem_ofPred_eq]; positivity, ?_⟩
  set z : ℂ := ⟨T / 2, T * √3 / 2⟩ with hz
  have hn : ‖z‖ = T := by
    have h1 : ‖z‖ ^ 2 = T ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [hz]; nlinarith
    exact (pow_left_inj₀ (norm_nonneg _) hT0.le two_ne_zero).1 h1
  have hz3 : z ^ 3 = -(T : ℂ) ^ 3 := by
    apply Complex.ext
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, hz, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im]
      linear_combination (-3 * T ^ 3 / 8) * h3
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, hz, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im]
      linear_combination (-(T ^ 3 * √3) / 8) * h3
  simp only [rhp, mem_ofPred_eq, not_lt]
  have h1 : (lam * z ^ 2).re ≤ ‖lam‖ * T ^ 2 := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_pow, hn]
  have h2 : (z ^ 3).re = -T ^ 3 := by
    rw [hz3]; norm_cast
  rw [cub, Complex.add_re, h2]
  have : ‖lam‖ * T ^ 2 ≤ T ^ 3 := by
    have : ‖lam‖ ≤ T := by linarith
    nlinarith [sq_nonneg T]
  linarith

/- On each compact part of the half-plane, the inverse branch contracts the pseudo-hyperbolic
distance to its fixed point. -/
theorem exists_contract {lam : ℂ} (hlam : 0 < lam.re) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ∃ c, 0 ≤ c ∧ c < 1 ∧ ∀ z ∈ rhp, ‖cay (betaPt lam) z‖ ≤ r →
      ‖cay (betaPt lam) (invBranch lam z)‖ ≤ c * ‖cay (betaPt lam) z‖ := by
  set b := betaPt lam with hb
  have hbm : b ∈ rhp := betaPt_mem hlam
  set φ : ℂ → ℂ := fun w => cay b (invBranch lam (cayInv b w)) with hφ
  have hmap : ∀ w ∈ ball (0 : ℂ) 1, invBranch lam (cayInv b w) ∈ rhp := fun w hw =>
    (invBranch_mem hlam (cayInv_mem hbm (by simpa using hw))).1
  have hφ0 : φ 0 = 0 := by
    have h1 : cayInv b 0 = b := by simp [cayInv]
    have h2 : invBranch lam b = b := invBranch_betaPt hlam
    simp only [hφ, h1, h2]
    simp [cay]
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (cayInv b) (ball 0 1) := by
      unfold cayInv
      exact (by fun_prop : DifferentiableOn ℂ (fun w : ℂ => b + (starRingEnd ℂ) b * w) _).div
        (by fun_prop) fun w hw => one_sub_ne_zero (by simpa using hw)
    have h2 := (differentiableOn_invBranch hlam).comp h1
      fun w hw => cayInv_mem hbm (by simpa using hw)
    have h3 : DifferentiableOn ℂ (cay b) rhp := by
      unfold cay
      exact (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => z - b) _).div (by fun_prop)
        fun z hz => add_conj_ne_zero hbm hz
    exact h3.comp h2 hmap
  have hφm : MapsTo φ (ball 0 1) (ball 0 1) := fun w hw => by
    rw [mem_ball_zero_iff]; exact norm_cay_lt_one hbm (hmap w hw)
  -- the derivative quotient has modulus less than `1`
  have hlt : ∀ w ∈ ball (0 : ℂ) 1, ‖dslope φ 0 w‖ < 1 := by
    intro w hw
    have h1 : ‖dslope φ 0 w‖ ≤ 1 / 1 := Complex.norm_dslope_le_div_of_mapsTo_ball hφd (by
      rw [hφ0]; exact fun x hx => ball_subset_closedBall (hφm hx)) hw
    rw [div_one] at h1
    refine lt_of_le_of_ne h1 fun he => ?_
    have h2 := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div (R₁ := 1) (R₂ := 1)
      (c := 0) (f := φ) hφd (by rw [hφ0]; exact fun x hx => ball_subset_closedBall (hφm hx)) hw
      (by rw [he, div_one])
    set C := dslope φ 0 w with hCdef
    have hC : ‖C‖ = 1 := he
    have hCe : EqOn φ (fun z => φ 0 + (z - 0) • C) (ball 0 1) := h2
    obtain ⟨z, hz, hzn⟩ := exists_notMem_rhp lam
    have hC0 : C ≠ 0 := fun h => by rw [h, norm_zero] at hC; exact zero_ne_one hC
    have hw' : cay b z / C ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, hC, div_one]; exact norm_cay_lt_one hbm hz
    have h3 := hCe hw'
    simp only [hφ0, sub_zero, zero_add, smul_eq_mul] at h3
    rw [div_mul_cancel₀ _ hC0] at h3
    have h4 : invBranch lam (cayInv b (cay b z / C)) = z := by
      rw [← cayInv_cay hbm (hmap _ hw')]
      change cayInv b (φ (cay b z / C)) = z
      rw [h3, cayInv_cay hbm hz]
    have h5 := invBranch_mem hlam
      (cayInv_mem hbm (by simpa using hw') : cayInv b (cay b z / C) ∈ rhp)
    rw [h4] at h5
    exact hzn (h5.2 ▸ cayInv_mem hbm (by simpa using hw'))
  have hsc : ContinuousOn (fun w => ‖dslope φ 0 w‖) (closedBall 0 r) :=
    (((continuousOn_dslope (ball_mem_nhds 0 one_pos)).2 ⟨hφd.continuousOn,
      hφd.differentiableAt (ball_mem_nhds 0 one_pos)⟩).mono (closedBall_subset_ball hr)).norm
  obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr0⟩ hsc
  refine ⟨‖dslope φ 0 w₀‖, norm_nonneg _, hlt _ (closedBall_subset_ball hr hw₀), fun z hz hzr => ?_⟩
  have h1 : φ (cay b z) = cay b (invBranch lam z) := by simp only [hφ, cayInv_cay hbm hz]
  have h2 := sub_smul_dslope φ 0 (cay b z)
  rw [hφ0, sub_zero, sub_zero, smul_eq_mul, h1] at h2
  rw [← h2, norm_mul, mul_comm]
  gcongr
  exact hmax (by rwa [mem_closedBall_zero_iff])

theorem invBranch_mapsTo {lam : ℂ} (hlam : 0 < lam.re) : MapsTo (invBranch lam) rhp rhp :=
  fun _ hz => (invBranch_mem hlam hz).1

theorem cub_iterate_iterate_invBranch {lam z : ℂ} (hlam : 0 < lam.re) (hz : z ∈ rhp) (n : ℕ) :
    (cub lam)^[n] ((invBranch lam)^[n] z) = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      (invBranch_mem hlam ((invBranch_mapsTo hlam).iterate n hz)).2, ih]

/- The iterates of the inverse branch converge to the fixed point. -/
theorem tendsto_iterate_invBranch {lam z : ℂ} (hlam : 0 < lam.re) (hz : z ∈ rhp) :
    Tendsto (fun n => cay (betaPt lam) ((invBranch lam)^[n] z)) atTop (𝓝 0) := by
  obtain ⟨c, hc0, hc1, hc⟩ := exists_contract hlam (norm_nonneg _)
    (norm_cay_lt_one (betaPt_mem hlam) hz)
  have h1 : ∀ n, ‖cay (betaPt lam) ((invBranch lam)^[n] z)‖ ≤ c ^ n * ‖cay (betaPt lam) z‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : ‖cay (betaPt lam) ((invBranch lam)^[n] z)‖ ≤ ‖cay (betaPt lam) z‖ :=
        ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc0 hc1.le))
      rw [Function.iterate_succ_apply']
      refine (hc _ ((invBranch_mapsTo hlam).iterate n hz) h2).trans ?_
      rw [pow_succ]
      nlinarith
  refine squeeze_zero_norm h1 ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const ‖cay (betaPt lam) z‖

/- The iterates of the inverse branch converge to the fixed point, locally uniformly in the point
and in the parameter: each neighbourhood of the fixed point contains a compact neighbourhood which
is mapped into itself for all nearby parameters. -/
theorem exists_trap_beta {lam : ℂ} (hlam : 0 < lam.re) {O : Set ℂ} (hO : IsOpen O)
    (hb : betaPt lam ∈ O) :
    ∃ B : Set ℂ, IsCompact B ∧ B ⊆ O ∩ rhp ∧ B ∈ 𝓝 (betaPt lam) ∧
      ∀ᶠ μ in 𝓝 lam, 0 < μ.re ∧ MapsTo (invBranch μ) B B ∧ betaPt μ ∈ B := by
  set b := betaPt lam with hbdef
  have hbm : b ∈ rhp := betaPt_mem hlam
  have hcc : ContinuousOn (cay b) rhp := by
    unfold cay
    exact (by fun_prop : ContinuousOn (fun z : ℂ => z - b) _).div (by fun_prop)
      fun z hz => add_conj_ne_zero hbm hz
  have hci : ContinuousOn (cayInv b) (ball 0 1) := by
    unfold cayInv
    exact (by fun_prop : ContinuousOn (fun w : ℂ => b + (starRingEnd ℂ) b * w) _).div
      (by fun_prop) fun w hw => one_sub_ne_zero (by simpa using hw)
  have hci0 : cayInv b 0 = b := by simp [cayInv]
  have hcb : cay b b = 0 := by simp [cay]
  -- a small disc in the disc model
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), cayInv b w ∈ O := by
    refine (hci.continuousAt (ball_mem_nhds 0 one_pos)).eventually (hO.mem_nhds ?_)
    rwa [hci0]
  obtain ⟨s', hs', hsO⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set s := min (s' / 2) (1 / 2) with hs
  have hs0 : 0 < s := lt_min (by linarith) (by norm_num)
  have hs1 : s < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hsub : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs1
  set B : Set ℂ := cayInv b '' closedBall 0 s with hB
  have hBc : IsCompact B := (isCompact_closedBall _ _).image_of_continuousOn (hci.mono hsub)
  have hBchar : ∀ z ∈ rhp, z ∈ B ↔ ‖cay b z‖ ≤ s := by
    intro z hz
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [cay_cayInv hbm (by simpa using hsub hw)]; simpa using hw
    · intro h2
      exact ⟨cay b z, by simpa using h2, cayInv_cay hbm hz⟩
  have hBr : B ⊆ rhp := by
    rintro _ ⟨w, hw, rfl⟩; exact cayInv_mem hbm (by simpa using hsub hw)
  have hBO : B ⊆ O := by
    rintro _ ⟨w, hw, rfl⟩
    refine hsO w ?_
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff]
    have := hw.trans (min_le_left _ _)
    linarith
  -- the interior part
  set B' : Set ℂ := {z | z ∈ rhp ∧ ‖cay b z‖ < s} with hB'
  have hB'o : IsOpen B' := hcc.norm.isOpen_inter_preimage isOpen_rhp (isOpen_Iio (a := s))
  have hB'B : B' ⊆ B := fun z hz => (hBchar z hz.1).2 hz.2.le
  have hbB' : b ∈ B' := ⟨hbm, by rw [hcb, norm_zero]; exact hs0⟩
  refine ⟨B, hBc, fun z hz => ⟨hBO hz, hBr hz⟩, mem_of_superset (hB'o.mem_nhds hbB') hB'B, ?_⟩
  obtain ⟨c, hc0, hc1, hc⟩ := exists_contract hlam hs0.le hs1
  have h2 : ∀ z ∈ B, invBranch lam z ∈ B' := fun z hz => by
    have hzr := hBr hz
    have h3 := (hBchar z hzr).1 hz
    refine ⟨(invBranch_mem hlam hzr).1, (hc z hzr h3).trans_lt ?_⟩
    nlinarith [norm_nonneg (cay b z)]
  have h3 : ∀ᶠ μ in 𝓝 lam, ∀ z ∈ B, invBranch μ z ∈ B' :=
    hBc.eventually_forall_of_forall_eventually fun z hz =>
      (continuousAt_uncurry_invBranch hlam (hBr hz)).eventually (hB'o.mem_nhds (h2 z hz))
  have h4 : ∀ᶠ μ : ℂ in 𝓝 lam, 0 < μ.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hlam
  filter_upwards [h3, h4] with μ a d
  have hmaps : MapsTo (invBranch μ) B B := fun z hz => hB'B (a z hz)
  refine ⟨d, hmaps, ?_⟩
  -- the orbit of a point of `B` stays in `B` and converges to the fixed point
  have hbB : b ∈ B := hB'B hbB'
  have h5 : ∀ n, (invBranch μ)^[n] b ∈ B := fun n => by
    induction n with
    | zero => exact hbB
    | succ n ih => rw [Function.iterate_succ_apply']; exact hmaps ih
  have hbμ := betaPt_mem d
  have h6 : Tendsto (fun n => (invBranch μ)^[n] b) atTop (𝓝 (betaPt μ)) := by
    have h7 := tendsto_iterate_invBranch d hbm
    have hci' : ContinuousAt (cayInv (betaPt μ)) 0 := by
      unfold cayInv
      exact (by fun_prop : ContinuousAt (fun w : ℂ =>
        betaPt μ + (starRingEnd ℂ) (betaPt μ) * w) 0).div (by fun_prop) (by simp)
    have h8 := hci'.tendsto.comp h7
    have h9 : cayInv (betaPt μ) 0 = betaPt μ := by simp [cayInv]
    rw [h9] at h8
    exact h8.congr fun n => cayInv_cay hbμ ((invBranch_mapsTo d).iterate n hbm)
  exact hBc.isClosed.mem_of_tendsto h6 (Eventually.of_forall h5)

theorem continuousAt_betaPt {lam : ℂ} (hlam : 0 < lam.re) : ContinuousAt betaPt lam := by
  rw [ContinuousAt, tendsto_def]
  intro s hs
  obtain ⟨O, hOs, hO, hbO⟩ := _root_.mem_nhds_iff.1 hs
  obtain ⟨B, -, hBO, -, hev⟩ := exists_trap_beta hlam hO hbO
  filter_upwards [hev] with μ hμ using hOs (hBO hμ.2.2).1

/- Iterates of the inverse branch are jointly continuous. -/
theorem continuousAt_iterate_invBranch {lam w : ℂ} (hlam : 0 < lam.re) (hw : w ∈ rhp) (n : ℕ) :
    ContinuousAt (fun q : ℂ × ℂ => (invBranch q.1)^[n] q.2) (lam, w) := by
  induction n with
  | zero => simpa using continuousAt_snd
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ContinuousAt.comp (g := Function.uncurry invBranch)
      (f := fun q : ℂ × ℂ => (q.1, (invBranch q.1)^[n] q.2))
      (continuousAt_uncurry_invBranch hlam ((invBranch_mapsTo hlam).iterate n hw))
      (continuousAt_fst.prodMk ih)

/- Uniform convergence of the iterates to the fixed point on compact sets, for all parameters
near a given one. -/
theorem eventually_iterate_invBranch_mem {lam : ℂ} (hlam : 0 < lam.re) {O K : Set ℂ}
    (hO : IsOpen O) (hb : betaPt lam ∈ O) (hK : IsCompact K) (hKr : K ⊆ rhp) :
    ∃ N, ∀ᶠ μ in 𝓝 lam, ∀ n ≥ N, ∀ z ∈ K, (invBranch μ)^[n] z ∈ O := by
  obtain ⟨B, hBc, hBO, hBn, hev⟩ := exists_trap_beta hlam hO hb
  have hbm := betaPt_mem hlam
  have hint : ∀ z ∈ K, ∃ n, (invBranch lam)^[n] z ∈ interior B := fun z hz => by
    have h7 := tendsto_iterate_invBranch hlam (hKr hz)
    have hci' : ContinuousAt (cayInv (betaPt lam)) 0 := by
      unfold cayInv
      exact (by fun_prop : ContinuousAt (fun w : ℂ =>
        betaPt lam + (starRingEnd ℂ) (betaPt lam) * w) 0).div (by fun_prop) (by simp)
    have h8 := hci'.tendsto.comp h7
    have h9 : cayInv (betaPt lam) 0 = betaPt lam := by simp [cayInv]
    rw [h9] at h8
    have h10 : Tendsto (fun n => (invBranch lam)^[n] z) atTop (𝓝 (betaPt lam)) :=
      h8.congr fun n => cayInv_cay hbm ((invBranch_mapsTo hlam).iterate n (hKr hz))
    exact (h10.eventually (interior_mem_nhds.2 hBn)).exists
  -- finitely many times suffice
  choose! m hm using hint
  have hloc : ∀ z ∈ K, ∀ᶠ q : ℂ × ℂ in 𝓝 (lam, z), (invBranch q.1)^[m z] q.2 ∈ B := fun z hz =>
    (continuousAt_iterate_invBranch hlam (hKr hz) (m z)).eventually
      (mem_interior_iff_mem_nhds.1 (hm z hz))
  have hloc' : ∀ z ∈ K, ∃ V ∈ 𝓝 z, ∀ᶠ μ in 𝓝 lam, ∀ x ∈ V, (invBranch μ)^[m z] x ∈ B :=
    fun z hz => by
      have h1 := hloc z hz
      rw [nhds_prod_eq, eventually_prod_iff] at h1
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := h1
      exact ⟨{x | Q x}, hQ, hP.mono fun μ hμ x hx => hPQ hμ hx⟩
  choose! V hV hVe using hloc'
  obtain ⟨t, htK, htc⟩ := hK.elim_nhds_subcover V hV
  refine ⟨t.sup m, ?_⟩
  have hall : ∀ᶠ μ in 𝓝 lam, ∀ z ∈ t, ∀ x ∈ V z, (invBranch μ)^[m z] x ∈ B :=
    (Filter.eventually_all_finset t).2 fun z hz => hVe z (htK z hz)
  filter_upwards [hall, hev] with μ a b n hn x hx
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (htc hx)
  have h1 : ∀ k, (invBranch μ)^[k] ((invBranch μ)^[m z] x) ∈ B := fun k => by
    induction k with
    | zero => exact a z hz x hxz
    | succ k ih => rw [Function.iterate_succ_apply']; exact b.2.1 ih
  have h2 := h1 (n - m z)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel ((Finset.le_sup hz).trans hn)] at h2
  exact (hBO h2).1

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## The invariant arc in the right half-plane
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

theorem ne_zero_of_re_pos {lam : ℂ} (h : 0 < lam.re) : lam ≠ 0 := by
  rintro rfl; simp at h

theorem ofReal_mem_ball {t r : ℝ} (h0 : 0 ≤ t) (h1 : t < r) : (t : ℂ) ∈ ball (0 : ℂ) r := by
  rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]

/- The internal ray of angle `0` lies in the right half-plane. -/
theorem psi_mem_rhp {lam : ℂ} (hlam : 0 < lam.re) {t : ℝ} (h0 : 0 < t) (h1 : t < rad lam) :
    psi lam t ∈ rhp := by
  have hne := ne_zero_of_re_pos hlam
  have hψ := isInvCoord_psi hne
  have hr0 := rad_pos hne
  have hr1 := rad_le_one hne
  -- near `0` the ray points in the direction of `lam⁻¹`
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, psi lam s ∈ rhp := by
    have hd := hψ.hasDerivAt (mem_ball_self hr0)
    rw [hψ.deriv_zero] at hd
    have h2 : HasDerivAt (fun s : ℝ => psi lam s) lam⁻¹ 0 := by
      have := HasDerivAt.comp_ofReal (e := psi lam) (z := 0) (by simpa using hd)
      simpa using this
    have h3 := (hasDerivAt_iff_tendsto_slope.1 h2).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := {0}ᶜ) fun s hs => (mem_Ioi.1 hs).ne')
    have h4 : 0 < (lam⁻¹).re := by
      rw [Complex.inv_re]; exact div_pos hlam (Complex.normSq_pos.2 hne)
    have h5 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < (slope (fun s : ℝ => psi lam s) 0 s).re :=
      ((Complex.continuous_re.tendsto _).comp h3).eventually (lt_mem_nhds h4)
    filter_upwards [h5, self_mem_nhdsWithin] with s hs hs0
    have hs0' : (0 : ℝ) < s := hs0
    simp only [slope, vsub_eq_sub, Complex.ofReal_zero, hψ.zero, sub_zero, Complex.smul_re,
      smul_eq_mul] at hs
    exact (mul_pos_iff_of_pos_left (inv_pos.2 hs0')).1 hs
  obtain ⟨ε, hε, hεs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hsmall
  -- a first exit would be mapped outside the half-plane
  by_contra hcon
  set A : Set ℝ := {s | s ∈ Icc (ε / 2) t ∧ psi lam s ∉ rhp} with hA
  have hε0 : (0 : ℝ) < ε := hε
  have hεt : ε ≤ t := by
    by_contra h
    exact hcon (hεs ⟨h0, not_le.1 h⟩)
  have hcont : ContinuousOn (fun s : ℝ => psi lam s) (Icc (ε / 2) t) :=
    hψ.diff.continuousOn.comp (by fun_prop) fun s hs =>
      ofReal_mem_ball (by linarith [hs.1]) (hs.2.trans_lt h1)
  have hAcl : IsClosed A := by
    have := hcont.preimage_isClosed_of_isClosed isClosed_Icc isOpen_rhp.isClosed_compl
    exact this
  have hAne : A.Nonempty := ⟨t, ⟨by linarith, le_rfl⟩, hcon⟩
  have hAb : BddBelow A := ⟨ε / 2, fun s hs => hs.1.1⟩
  obtain ⟨⟨hs1, hs2⟩, hs3⟩ := hAcl.csInf_mem hAne hAb
  set s := sInf A with hs
  have hs0 : 0 < s := by linarith
  have hsr : s < rad lam := hs2.trans_lt h1
  have hbefore : ∀ u : ℝ, 0 < u → u < s → psi lam u ∈ rhp := fun u hu hus => by
    rcases lt_or_ge u ε with h2 | h2
    · exact hεs ⟨hu, h2⟩
    · by_contra h3
      exact absurd (csInf_le hAb ⟨⟨by linarith, hus.le.trans hs2⟩, h3⟩) (not_le.2 hus)
  -- the exit point is on the imaginary axis
  have hre : (psi lam s).re = 0 := by
    refine le_antisymm (not_lt.1 hs3) ?_
    have h2 : ContinuousAt (fun u : ℝ => (psi lam u).re) s :=
      Complex.continuous_re.continuousAt.comp
        (ContinuousAt.comp (g := psi lam) (f := fun u : ℝ => (u : ℂ))
          (hψ.hasDerivAt (ofReal_mem_ball hs0.le hsr)).continuousAt
          Complex.continuous_ofReal.continuousAt)
    refine ge_of_tendsto (h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s))) ?_
    filter_upwards [Ioo_mem_nhdsLT hs0] with u hu using (hbefore u hu.1 hu.2).le
  have h4 := cub_notMem_rhp_of_re_eq_zero hlam.le hre
  rw [hψ.conj _ (ofReal_mem_ball hs0.le hsr)] at h4
  have h5 := hbefore (s ^ 2) (by positivity) (by
    have : s < 1 := hsr.trans_le hr1
    nlinarith)
  push_cast at h5
  exact h4 h5

/- The inverse branch moves along the internal ray of angle `0`. -/
theorem invBranch_psi {lam : ℂ} (hlam : 0 < lam.re) {t : ℝ} (h0 : 0 < t) (h1 : t < rad lam) :
    invBranch lam (psi lam ((t : ℂ) ^ 2)) = psi lam t := by
  have hne := ne_zero_of_re_pos hlam
  have hψ := isInvCoord_psi hne
  rw [← hψ.conj _ (ofReal_mem_ball h0.le h1)]
  refine invBranch_cub hlam (psi_mem_rhp hlam h0 h1) ?_
  rw [hψ.conj _ (ofReal_mem_ball h0.le h1)]
  have h2 := psi_mem_rhp hlam (t := t ^ 2) (by positivity) (by
    have : t < 1 := h1.trans_le (rad_le_one hne)
    nlinarith)
  simpa using h2

/- The radius of the outer part of the cut set. -/
noncomputable def outR (lam : ℂ) : ℝ := ‖lam‖ + 1000000

/- The outer part of the cut set. -/
def outer (lam : ℂ) : Set ℂ := {z | outR lam ≤ ‖z‖}

theorem outR_pos (lam : ℂ) : 0 < outR lam := by unfold outR; positivity

theorem cub_mem_outer {lam z : ℂ} (h : z ∈ outer lam) : cub lam z ∈ outer lam := by
  have h1 : outR lam ≤ ‖z‖ := h
  have h2 := two_mul_norm_le_norm_cub (lam := lam) (z := z) (by unfold outR at h1; linarith)
  change outR lam ≤ _
  linarith [norm_nonneg z]

/- The segment from the point `outR lam` to its image. -/
noncomputable def outSeg (lam : ℂ) : Set ℂ := segment ℝ (outR lam : ℂ) (cub lam (outR lam))

theorem outSeg_subset {lam : ℂ} (hlam : 0 < lam.re) : outSeg lam ⊆ rhp ∩ outer lam := by
  have hR := outR_pos lam
  have hR1 : 3 ≤ outR lam := by unfold outR; linarith [norm_nonneg lam]
  have h1 : outR lam ≤ (cub lam (outR lam)).re := by
    have h2 : cub lam (outR lam) = ((outR lam ^ 2 : ℝ) : ℂ) * (lam + outR lam) := by
      unfold cub; push_cast; ring
    rw [h2, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
    nlinarith [mul_pos (pow_pos hR 2) hlam]
  have hconv : Convex ℝ {z : ℂ | outR lam ≤ z.re} :=
    convex_halfSpace_re_ge _
  intro z hz
  have h3 : outR lam ≤ z.re := hconv.segment_subset (by simp) h1 hz
  exact ⟨by change 0 < z.re; linarith, h3.trans (Complex.re_le_norm z)⟩

/- The invariant arc: the internal ray of angle `0`, the fixed point in the right half-plane, and
the backward orbit of a segment near infinity. -/
noncomputable def arc (lam : ℂ) : Set ℂ :=
  insert (betaPt lam) (⋃ n : ℕ, (invBranch lam)^[n] ''
    ((fun t : ℝ => psi lam t) '' Ioo 0 (rad lam) ∪ outSeg lam))

theorem arc_subset_rhp {lam : ℂ} (hlam : 0 < lam.re) : arc lam ⊆ rhp := by
  rintro z (rfl | hz)
  · exact betaPt_mem hlam
  · obtain ⟨n, w, hw, rfl⟩ := mem_iUnion.1 hz
    refine (invBranch_mapsTo hlam).iterate n ?_
    rcases hw with ⟨t, ht, rfl⟩ | hw
    · exact psi_mem_rhp hlam ht.1 ht.2
    · exact (outSeg_subset hlam hw).1

/- The arc is forward invariant up to the outer part. -/
theorem cub_mem_arc {lam z : ℂ} (hlam : 0 < lam.re) (hz : z ∈ arc lam) :
    cub lam z ∈ arc lam ∪ outer lam := by
  have hne := ne_zero_of_re_pos hlam
  have hψ := isInvCoord_psi hne
  rcases hz with rfl | hz
  · rw [cub_betaPt hlam]; exact Or.inl (Or.inl rfl)
  obtain ⟨n, w, hw, rfl⟩ := mem_iUnion.1 hz
  have hwr : w ∈ rhp := by
    rcases hw with ⟨t, ht, rfl⟩ | hw
    · exact psi_mem_rhp hlam ht.1 ht.2
    · exact (outSeg_subset hlam hw).1
  cases n with
  | zero =>
    rcases hw with ⟨t, ht, rfl⟩ | hw
    · left; right
      refine mem_iUnion.2 ⟨0, _, Or.inl ⟨t ^ 2, ⟨by have := ht.1; positivity, ?_⟩, rfl⟩, ?_⟩
      · have h1 : t < 1 := ht.2.trans_le (rad_le_one hne)
        nlinarith [ht.1, ht.2]
      · simp only [Function.iterate_zero, id]
        rw [hψ.conj _ (ofReal_mem_ball ht.1.le ht.2)]; push_cast; rfl
    · right; exact cub_mem_outer (outSeg_subset hlam hw).2
  | succ n =>
    left; right
    refine mem_iUnion.2 ⟨n, w, hw, ?_⟩
    rw [Function.iterate_succ_apply',
      (invBranch_mem hlam ((invBranch_mapsTo hlam).iterate n hwr)).2]

theorem isConnected_outer (lam : ℂ) : IsConnected (outer lam) := by
  have h : outer lam = (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) ''
      (Ici (outR lam) ×ˢ univ) := by
    ext z
    simp only [outer, mem_ofPred_eq, mem_image, mem_prod, mem_Ici, mem_univ, and_true, Prod.exists]
    constructor
    · intro hz; exact ⟨‖z‖, Complex.arg z, hz, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨a, b, ha, rfl⟩
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact ha.trans (le_abs_self a)
  rw [h]
  exact (isConnected_Ici.prod isConnected_univ).image _ (by fun_prop)

theorem not_isBounded_outer (lam : ℂ) : ¬ Bornology.IsBounded (outer lam) := by
  intro h
  obtain ⟨C, hC⟩ := h.exists_norm_le
  have hm : ((|C| + outR lam + 1 : ℝ) : ℂ) ∈ outer lam := by
    have := outR_pos lam
    change outR lam ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [abs_nonneg C]
  have h2 := hC _ hm
  have := outR_pos lam
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
  linarith [le_abs_self C]

/- The part of the arc beyond the point of parameter `t` of the internal ray. -/
noncomputable def tail (lam : ℂ) (t : ℝ) : Set ℂ :=
  insert (betaPt lam) (⋃ n : ℕ, (invBranch lam)^[n] ''
    ((fun t : ℝ => psi lam t) '' Ico t (rad lam) ∪ outSeg lam))

theorem tail_subset_arc {lam : ℂ} {t : ℝ} (ht : 0 < t) : tail lam t ⊆ arc lam := by
  refine insert_subset_insert (iUnion_mono fun n => image_mono (union_subset_union_left _ ?_))
  exact image_mono fun s hs => ⟨ht.trans_le hs.1, hs.2⟩

private theorem continuousOn_iterate_invBranch {lam : ℂ} (hlam : 0 < lam.re) (n : ℕ) :
    ContinuousOn ((invBranch lam)^[n]) rhp := fun z hz =>
  (ContinuousAt.comp (g := fun q : ℂ × ℂ => (invBranch q.1)^[n] q.2) (f := fun z => (lam, z))
    (continuousAt_iterate_invBranch hlam hz n) (by fun_prop)).continuousWithinAt

/- A connected set in the half-plane that meets its image under the inverse branch generates a
connected set, together with the fixed point. -/
theorem isConnected_orbit {lam : ℂ} (hlam : 0 < lam.re) {S : Set ℂ} (hS : IsConnected S)
    (hSr : S ⊆ rhp) (hSi : (S ∩ invBranch lam '' S).Nonempty) :
    IsConnected (insert (betaPt lam) (⋃ n : ℕ, (invBranch lam)^[n] '' S)) := by
  have hc : ∀ n : ℕ, IsConnected ((invBranch lam)^[n] '' S) := fun n =>
    hS.image _ ((continuousOn_iterate_invBranch hlam n).mono hSr)
  have hU : IsConnected (⋃ n : ℕ, (invBranch lam)^[n] '' S) := by
    refine IsConnected.iUnion_of_chain hc fun n => ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := hSi
    refine ⟨(invBranch lam)^[n] (invBranch lam y), ⟨_, hx, rfl⟩, y, hy, ?_⟩
    change (invBranch lam)^[n + 1] y = _
    rw [Function.iterate_succ_apply]
  obtain ⟨x, hx⟩ := hS.nonempty
  have hlim : Tendsto (fun n => (invBranch lam)^[n] x) atTop (𝓝 (betaPt lam)) := by
    rw [tendsto_def]
    intro s hs
    obtain ⟨O, hOs, hO, hbO⟩ := _root_.mem_nhds_iff.1 hs
    obtain ⟨N, hN⟩ := eventually_iterate_invBranch_mem hlam hO hbO (isCompact_singleton (x := x))
      (singleton_subset_iff.2 (hSr hx))
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hOs (hN.self_of_nhds n hn x rfl)
  refine hU.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n =>
    mem_iUnion.2 ⟨n, x, hx, rfl⟩)

theorem isConnected_outSeg (lam : ℂ) : IsConnected (outSeg lam) :=
  (convex_segment _ _).isConnected ⟨_, left_mem_segment _ _ _⟩

theorem outR_mem_rhp (lam : ℂ) : (outR lam : ℂ) ∈ rhp := by
  change 0 < _; simpa using outR_pos lam

theorem outSeg_inter {lam : ℂ} (hlam : 0 < lam.re) :
    (outSeg lam ∩ invBranch lam '' outSeg lam).Nonempty := by
  have h1 : cub lam (outR lam) ∈ outSeg lam := right_mem_segment _ _ _
  refine ⟨outR lam, left_mem_segment _ _ _, _, h1, ?_⟩
  exact invBranch_cub hlam (outR_mem_rhp lam) (outSeg_subset hlam h1).1

theorem isConnected_tail {lam : ℂ} (hlam : 0 < lam.re) {t : ℝ} (h0 : 0 < t)
    (h1 : t < rad lam ^ 2) : IsConnected (tail lam t) := by
  have hne := ne_zero_of_re_pos hlam
  have hψ := isInvCoord_psi hne
  have hr0 := rad_pos hne
  have hr1 := rad_le_one hne
  have hst : √t < rad lam := by
    rw [Real.sqrt_lt' hr0]; exact h1
  have htr : t < rad lam := h1.trans_le (by nlinarith)
  have hts : t ≤ √t := by
    have h2 : t ≤ 1 := by nlinarith
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hs0 : 0 < √t := Real.sqrt_pos.2 h0
  set S := (fun t : ℝ => psi lam t) '' Ico t (rad lam) with hS
  have hSc : IsConnected S := (isConnected_Ico htr).image _
    (hψ.diff.continuousOn.comp (by fun_prop) fun s hs => ofReal_mem_ball (h0.le.trans hs.1) hs.2)
  have hSr : S ⊆ rhp := by
    rintro _ ⟨s, hs, rfl⟩; exact psi_mem_rhp hlam (h0.trans_le hs.1) hs.2
  have hSi : (S ∩ invBranch lam '' S).Nonempty := by
    refine ⟨psi lam (√t : ℝ), ⟨√t, ⟨hts, hst⟩, rfl⟩, psi lam t, ⟨t, ⟨le_rfl, htr⟩, rfl⟩, ?_⟩
    have h2 := invBranch_psi hlam hs0 hst
    rwa [← Complex.ofReal_pow, Real.sq_sqrt h0.le] at h2
  have c1 := isConnected_orbit hlam hSc hSr hSi
  have c2 := isConnected_orbit hlam (isConnected_outSeg lam)
    (fun z hz => (outSeg_subset hlam hz).1) (outSeg_inter hlam)
  have c3 : IsConnected (tail lam t) := by
    have h2 : tail lam t = insert (betaPt lam) (⋃ n : ℕ, (invBranch lam)^[n] '' S) ∪
        insert (betaPt lam) (⋃ n : ℕ, (invBranch lam)^[n] '' outSeg lam) := by
      unfold tail
      rw [← insert_union_distrib, ← iUnion_union_distrib]
      simp only [image_union, hS]
    rw [h2]
    exact c1.union ⟨betaPt lam, Or.inl rfl, Or.inl rfl⟩ c2
  exact c3

/- The part of the arc beyond a point of the internal ray, together with the outer part, is
connected. -/
theorem isConnected_tail_union {lam : ℂ} (hlam : 0 < lam.re) {t : ℝ} (h0 : 0 < t)
    (h1 : t < rad lam ^ 2) : IsConnected (tail lam t ∪ outer lam) := by
  refine (isConnected_tail hlam h0 h1).union ⟨outR lam, ?_, ?_⟩ (isConnected_outer lam)
  · exact Or.inr (mem_iUnion.2 ⟨0, _, Or.inr (left_mem_segment _ _ _), rfl⟩)
  · change outR lam ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _

theorem iterate_invBranch_psi {lam : ℂ} (hlam : 0 < lam.re) {t : ℝ} (h0 : 0 < t)
    (h1 : t < rad lam) (k : ℕ) :
    (invBranch lam)^[k] (psi lam ((t ^ 2 ^ k : ℝ) : ℂ)) = psi lam t := by
  have hr1 := rad_le_one (ne_zero_of_re_pos hlam)
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : t ^ 2 ^ k < rad lam :=
      lt_of_le_of_lt (pow_le_of_le_one h0.le (h1.le.trans hr1) (pow_pos two_pos k).ne') h1
    have h3 := invBranch_psi hlam (t := t ^ 2 ^ k) (by positivity) h2
    rw [Function.iterate_succ_apply]
    have h4 : (((t ^ 2 ^ (k + 1) : ℝ)) : ℂ) = ((t ^ 2 ^ k : ℝ) : ℂ) ^ 2 := by
      push_cast; rw [← pow_mul, ← pow_succ]
    rw [h4, h3, ih]

/- Every point of the arc is on a short part of the internal ray or in the backward orbit of a
compact set. -/
theorem arc_cases {lam : ℂ} (hlam : 0 < lam.re) {s : ℝ} (hs0 : 0 < s)
    (hsr : s < rad lam) {z : ℂ} (hz : z ∈ arc lam) :
    z = betaPt lam ∨ (∃ u ∈ Icc (0 : ℝ) s, u < rad lam ∧ z = psi lam u) ∨
      ∃ n : ℕ, (∃ u ∈ Icc (s ^ 2) s, u < rad lam ∧ z = (invBranch lam)^[n] (psi lam u)) ∨
        ∃ w ∈ outSeg lam, z = (invBranch lam)^[n] w := by
  have hr1 := rad_le_one (ne_zero_of_re_pos hlam)
  rcases hz with rfl | hz
  · exact Or.inl rfl
  right
  obtain ⟨n, w, hw, rfl⟩ := mem_iUnion.1 hz
  rcases hw with ⟨t, ht, rfl⟩ | hw
  · have ht1 : t < 1 := ht.2.trans_le hr1
    -- move the parameter into the fundamental interval or below it
    by_cases hts : t ≤ s
    · -- then either the point is on the short part or the orbit passes through the interval
      have key : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ s → t < rad lam →
          (∃ u ∈ Icc (0 : ℝ) s, u < rad lam ∧ (invBranch lam)^[n] (psi lam t) = psi lam u) ∨
          ∃ m, ∃ u ∈ Icc (s ^ 2) s, u < rad lam ∧
            (invBranch lam)^[n] (psi lam t) = (invBranch lam)^[m] (psi lam u) := by
        intro n
        induction n with
        | zero => intro t h0 h1 h2; exact Or.inl ⟨t, ⟨h0.le, h1⟩, h2, rfl⟩
        | succ n ih =>
          intro t h0 h1 h2
          by_cases h3 : s ^ 2 ≤ t
          · exact Or.inr ⟨n + 1, t, ⟨h3, h1⟩, h2, rfl⟩
          · push Not at h3
            have h4 : √t < rad lam ∨ rad lam ≤ √t := lt_or_ge _ _
            rcases h4 with h4 | h4
            · have h5 := invBranch_psi hlam (Real.sqrt_pos.2 h0) h4
              rw [← Complex.ofReal_pow, Real.sq_sqrt h0.le] at h5
              rw [Function.iterate_succ_apply, h5]
              exact ih _ (Real.sqrt_pos.2 h0) (Real.sqrt_le_iff.2 ⟨hs0.le, h3.le⟩) h4
            · have : √t < s := by rw [Real.sqrt_lt' hs0]; exact h3
              linarith
      rcases key n t ht.1 hts ht.2 with h | ⟨m, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨m, Or.inl h⟩
    · push Not at hts
      have hlim : Tendsto (fun k : ℕ => t ^ 2 ^ k) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht1).comp
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have hex : ∃ k : ℕ, t ^ 2 ^ k ≤ s := (hlim.eventually (gt_mem_nhds hs0)).exists.imp
        fun k hk => hk.le
      classical
      set k := Nat.find hex with hk
      have hk1 : t ^ 2 ^ k ≤ s := Nat.find_spec hex
      have hk0 : k ≠ 0 := by
        intro h0; rw [h0] at hk1; simp at hk1; linarith
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hk2 : s < t ^ 2 ^ j := not_le.1 (Nat.find_min hex (by omega))
      have hk3 : s ^ 2 ≤ t ^ 2 ^ k := by
        have h4 : t ^ 2 ^ k = (t ^ 2 ^ j) ^ 2 := by
          rw [hj, Nat.succ_eq_add_one, ← pow_mul, ← pow_succ]
        rw [h4]
        exact pow_le_pow_left₀ hs0.le hk2.le 2
      have hk4 : t ^ 2 ^ k < rad lam :=
        lt_of_le_of_lt (pow_le_of_le_one ht.1.le ht1.le (pow_pos two_pos k).ne') ht.2
      refine Or.inr ⟨n + k, Or.inl ⟨t ^ 2 ^ k, ⟨hk3, hk1⟩, hk4, ?_⟩⟩
      rw [Function.iterate_add_apply, iterate_invBranch_psi hlam ht.1 ht.2]
  · exact Or.inr ⟨n, Or.inr ⟨w, hw, rfl⟩⟩

/- The invariant part of the cut set: the origin, the arc and the outer part. -/
noncomputable def cut (lam : ℂ) : Set ℂ := insert 0 (arc lam ∪ outer lam)

/- The cut set is forward invariant. -/
theorem cub_mem_cut {lam z : ℂ} (hlam : 0 < lam.re) (hz : z ∈ cut lam) : cub lam z ∈ cut lam := by
  rcases hz with rfl | hz | hz
  · left; exact cub_zero lam
  · exact Or.inr (cub_mem_arc hlam hz)
  · exact Or.inr (Or.inr (cub_mem_outer hz))

/- The complement of the cut set is open, jointly in the parameter and the point. -/
theorem eventually_notMem_cut {lam z : ℂ} (hlam : 0 < lam.re) (hz : z ∉ cut lam) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (lam, z), q.2 ∉ cut q.1 := by
  have hne := ne_zero_of_re_pos hlam
  have hz0 : z ≠ 0 := fun h => hz (Or.inl h)
  have hzarc : z ∉ arc lam := fun h => hz (Or.inr (Or.inl h))
  have hzout : z ∉ outer lam := fun h => hz (Or.inr (Or.inr h))
  have hzb : betaPt lam ≠ z := fun h => hzarc (Or.inl h.symm)
  obtain ⟨s, hs0, hsr⟩ := exists_between (rad_pos hne)
  have hs1 : s < 1 := hsr.trans_le (rad_le_one hne)
  -- the fundamental compact pieces as images of intervals
  set c₁ : ℂ × ℝ → ℂ := fun x => psi x.1 x.2 with hc₁
  set c₂ : ℂ × ℝ → ℂ := fun x =>
    (1 - x.2 : ℝ) • (outR x.1 : ℂ) + x.2 • cub x.1 (outR x.1) with hc₂
  have hcub : Continuous fun q : ℂ × ℂ => cub q.1 q.2 := continuous_uncurry_cub
  have hoR : Continuous outR := by unfold outR; fun_prop
  have hc₂c : Continuous c₂ := by
    have h1 : Continuous fun x : ℂ × ℝ => (outR x.1 : ℂ) :=
      Complex.continuous_ofReal.comp (hoR.comp continuous_fst)
    have h2 : Continuous fun x : ℂ × ℝ => cub x.1 (outR x.1) :=
      hcub.comp (continuous_fst.prodMk h1)
    simp only [hc₂]; fun_prop
  have hc₁c : ∀ u ∈ Icc (0 : ℝ) s, ContinuousAt c₁ (lam, u) := fun u hu =>
    ContinuousAt.comp (g := Function.uncurry psi) (f := fun x : ℂ × ℝ => (x.1, (x.2 : ℂ)))
      (continuousAt_uncurry_psi hne (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]; exact hu.2.trans_lt hsr))
      (by fun_prop)
  have hsegm : ∀ μ w, w ∈ outSeg μ ↔ ∃ u ∈ Icc (0 : ℝ) 1, c₂ (μ, u) = w := by
    intro μ w
    unfold outSeg
    rw [segment_eq_image]
    simp [hc₂]
  -- separate the fixed point from `z`
  obtain ⟨O, O', hO, hO', hbO, hzO', hOO⟩ := t2_separation hzb
  -- compact sets that contain the pieces for nearby parameters
  have hK₁ : IsCompact ((fun u : ℝ => psi lam u) '' Icc (s ^ 2) s) :=
    isCompact_Icc.image_of_continuousOn ((isInvCoord_psi hne).diff.continuousOn.comp (by fun_prop)
      fun u hu => ofReal_mem_ball ((sq_nonneg s).trans hu.1) (hu.2.trans_lt hsr))
  have hK₂ : IsCompact (outSeg lam) := by
    have h1 : outSeg lam = (fun u : ℝ => c₂ (lam, u)) '' Icc 0 1 := by
      ext w; rw [hsegm]; rfl
    rw [h1]; exact isCompact_Icc.image (hc₂c.comp (by fun_prop))
  set K₀ := (fun u : ℝ => psi lam u) '' Icc (s ^ 2) s ∪ outSeg lam with hK₀
  have hK₀c : IsCompact K₀ := hK₁.union hK₂
  have hK₀r : K₀ ⊆ rhp := by
    rintro w (⟨u, hu, rfl⟩ | hw)
    · exact psi_mem_rhp hlam ((by positivity : (0 : ℝ) < s ^ 2).trans_le hu.1) (hu.2.trans_lt hsr)
    · exact (outSeg_subset hlam hw).1
  obtain ⟨K, hK, hK₀K, hKr⟩ := exists_compact_between hK₀c isOpen_rhp hK₀r
  obtain ⟨N, hN⟩ := eventually_iterate_invBranch_mem hlam hO hbO hK hKr
  have hin₁ : ∀ᶠ μ in 𝓝 lam, ∀ u ∈ Icc (s ^ 2) s, psi μ u ∈ K :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      (hc₁c u ⟨(sq_nonneg s).trans hu.1, hu.2⟩).eventually
        (mem_interior_iff_mem_nhds.1 (hK₀K (Or.inl ⟨u, hu, rfl⟩)))
  have hin₂ : ∀ᶠ μ in 𝓝 lam, ∀ u ∈ Icc (0 : ℝ) 1, c₂ (μ, u) ∈ K :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      hc₂c.continuousAt.eventually (mem_interior_iff_mem_nhds.1
        (hK₀K (Or.inr ((hsegm _ _).2 ⟨u, hu, rfl⟩))))
  -- finitely many images avoid a neighbourhood of `z`
  have hfin₁ : ∀ n : ℕ, ∀ᶠ q : ℂ × ℂ in 𝓝 (lam, z), ∀ u ∈ Icc (s ^ 2) s,
      (invBranch q.1)^[n] (psi q.1 u) ≠ q.2 := fun n =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => by
      have hu0 : 0 < u := (by positivity : (0 : ℝ) < s ^ 2).trans_le hu.1
      have hur : u < rad lam := hu.2.trans_lt hsr
      have h1 : ContinuousAt (fun x : (ℂ × ℂ) × ℝ => (invBranch x.1.1)^[n] (psi x.1.1 x.2))
          ((lam, z), u) :=
        ContinuousAt.comp (g := fun q : ℂ × ℂ => (invBranch q.1)^[n] q.2)
          (f := fun x : (ℂ × ℂ) × ℝ => (x.1.1, psi x.1.1 x.2))
          (continuousAt_iterate_invBranch hlam (psi_mem_rhp hlam hu0 hur) n)
          ((by fun_prop : ContinuousAt (fun x : (ℂ × ℂ) × ℝ => x.1.1) _).prodMk
            (ContinuousAt.comp (g := c₁) (f := fun x : (ℂ × ℂ) × ℝ => (x.1.1, x.2))
              (hc₁c u ⟨hu0.le, hu.2⟩) (by fun_prop)))
      have h2 : (invBranch lam)^[n] (psi lam u) ≠ z := fun h =>
        hzarc (Or.inr (mem_iUnion.2 ⟨n, _, Or.inl ⟨u, ⟨hu0, hur⟩, rfl⟩, h⟩))
      exact (h1.prodMk (by fun_prop : ContinuousAt (fun x : (ℂ × ℂ) × ℝ => x.1.2) _)).eventually
        ((isClosed_diagonal (X := ℂ)).isOpen_compl.mem_nhds h2)
  have hfin₂ : ∀ n : ℕ, ∀ᶠ q : ℂ × ℂ in 𝓝 (lam, z), ∀ u ∈ Icc (0 : ℝ) 1,
      (invBranch q.1)^[n] (c₂ (q.1, u)) ≠ q.2 := fun n =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => by
      have hw : c₂ (lam, u) ∈ outSeg lam := (hsegm _ _).2 ⟨u, hu, rfl⟩
      have h1 : ContinuousAt (fun x : (ℂ × ℂ) × ℝ => (invBranch x.1.1)^[n] (c₂ (x.1.1, x.2)))
          ((lam, z), u) :=
        ContinuousAt.comp (g := fun q : ℂ × ℂ => (invBranch q.1)^[n] q.2)
          (f := fun x : (ℂ × ℂ) × ℝ => (x.1.1, c₂ (x.1.1, x.2)))
          (continuousAt_iterate_invBranch hlam (outSeg_subset hlam hw).1 n)
          ((by fun_prop : ContinuousAt (fun x : (ℂ × ℂ) × ℝ => x.1.1) _).prodMk
            (hc₂c.comp (by fun_prop : Continuous fun x : (ℂ × ℂ) × ℝ =>
              (x.1.1, x.2))).continuousAt)
      have h2 : (invBranch lam)^[n] (c₂ (lam, u)) ≠ z := fun h =>
        hzarc (Or.inr (mem_iUnion.2 ⟨n, _, Or.inr hw, h⟩))
      exact (h1.prodMk (by fun_prop : ContinuousAt (fun x : (ℂ × ℂ) × ℝ => x.1.2) _)).eventually
        ((isClosed_diagonal (X := ℂ)).isOpen_compl.mem_nhds h2)
  have hshort : ∀ᶠ q : ℂ × ℂ in 𝓝 (lam, z), ∀ u ∈ Icc (0 : ℝ) s, psi q.1 u ≠ q.2 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => by
      have h1 : ContinuousAt (fun x : (ℂ × ℂ) × ℝ => psi x.1.1 x.2) ((lam, z), u) :=
        ContinuousAt.comp (g := c₁) (f := fun x : (ℂ × ℂ) × ℝ => (x.1.1, x.2)) (hc₁c u hu)
          (by fun_prop)
      have h2 : psi lam u ≠ z := by
        rcases hu.1.eq_or_lt with h0 | h0
        · rw [← h0, Complex.ofReal_zero, (isInvCoord_psi hne).zero]; exact hz0.symm
        · exact fun h => hzarc (Or.inr (mem_iUnion.2 ⟨0, _, Or.inl
            ⟨u, ⟨h0, hu.2.trans_lt hsr⟩, rfl⟩, h⟩))
      exact (h1.prodMk (by fun_prop : ContinuousAt (fun x : (ℂ × ℂ) × ℝ => x.1.2) _)).eventually
        ((isClosed_diagonal (X := ℂ)).isOpen_compl.mem_nhds h2)
  have hfst : Tendsto Prod.fst (𝓝 (lam, z)) (𝓝 lam) := continuous_fst.tendsto _
  have hsnd : Tendsto Prod.snd (𝓝 (lam, z)) (𝓝 z) := continuous_snd.tendsto _
  have hout : ∀ᶠ q : ℂ × ℂ in 𝓝 (lam, z), ‖q.2‖ < outR q.1 :=
    (isOpen_lt continuous_snd.norm (hoR.comp continuous_fst)).mem_nhds (not_le.1 hzout)
  have hall₁ : ∀ᶠ q : ℂ × ℂ in 𝓝 (lam, z), ∀ n ∈ Finset.range N, ∀ u ∈ Icc (s ^ 2) s,
      (invBranch q.1)^[n] (psi q.1 u) ≠ q.2 :=
    (Filter.eventually_all_finset _).2 fun n _ => hfin₁ n
  have hall₂ : ∀ᶠ q : ℂ × ℂ in 𝓝 (lam, z), ∀ n ∈ Finset.range N, ∀ u ∈ Icc (0 : ℝ) 1,
      (invBranch q.1)^[n] (c₂ (q.1, u)) ≠ q.2 :=
    (Filter.eventually_all_finset _).2 fun n _ => hfin₂ n
  obtain ⟨-, -, -, -, hev⟩ := exists_trap_beta hlam hO hbO
  have hbev : ∀ᶠ μ in 𝓝 lam, betaPt μ ∈ O :=
    (continuousAt_betaPt hlam).eventually (hO.mem_nhds hbO)
  have hre : ∀ᶠ μ : ℂ in 𝓝 lam, 0 < μ.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hlam
  filter_upwards [hall₁, hall₂, hshort, hout, hfst.eventually hN, hfst.eventually hin₁,
    hfst.eventually hin₂, hfst.eventually hbev, hfst.eventually hre,
    hfst.eventually (eventually_lt_rad hne hsr), hsnd.eventually (hO'.mem_nhds hzO'),
    hsnd.eventually (isOpen_ne.mem_nhds hz0)] with q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  have hnO : ∀ w ∈ O, w ≠ q.2 := fun w hw h => Set.disjoint_left.1 hOO hw (h ▸ a11)
  rintro (h | h | h)
  · exact a12 h
  · rcases arc_cases a9 hs0 a10 h with h | ⟨u, hu, -, h⟩ | ⟨n, ⟨u, hu, -, h⟩ | ⟨w, hw, h⟩⟩
    · exact hnO _ a8 h.symm
    · exact a3 u hu h.symm
    · by_cases hn : n < N
      · exact a1 n (Finset.mem_range.2 hn) u hu h.symm
      · exact hnO _ (a5 n (not_lt.1 hn) _ (a6 u hu)) h.symm
    · obtain ⟨u, hu, rfl⟩ := (hsegm _ _).1 hw
      by_cases hn : n < N
      · exact a2 n (Finset.mem_range.2 hn) u hu h.symm
      · exact hnO _ (a5 n (not_lt.1 hn) _ (a7 u hu)) h.symm
  · exact absurd a4 (not_lt.2 h)

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
