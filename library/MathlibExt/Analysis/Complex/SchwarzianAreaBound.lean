/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Schwarzian
import Mathlib.Analysis.Complex.RemovableSingularity
import MathlibExt.Analysis.Complex.AreaTheoremTwoCoefficients
import MathlibExt.Analysis.Complex.InjectiveHolomorphic

/-!
# A bound for the Schwarzian derivative of an injective function and for its derivative

Let `S` be the Schwarzian derivative of a holomorphic injective function on the open unit disc.
Then, for `|w| < 1`,
`(1 - |w|²)⁴ (|S(w)|² + |(1 - |w|²) S'(w) - 4 conj(w) S(w)|² / 8) ≤ 36`.
-/

@[expose] public section

open Metric Set Filter Topology
open scoped ComplexConjugate
open MathlibExt.Analysis.Ramanujan.Chudnovsky (schwarzian schwarzian_comp)

namespace MathlibExt.Analysis.Complex.SchwarzianAreaBound

private theorem ball_mem_nhds_zero : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos

section AtZero

variable {F : ℂ → ℂ}

/-- The reciprocal of `F - F 0`, for an injective function `F`, near its pole at `0`. -/
private theorem exists_reciprocal (hF : DifferentiableOn ℂ F (ball 0 1))
    (hinj : InjOn F (ball 0 1)) :
    ∃ (b : ℂ) (h : ℂ → ℂ), DifferentiableOn ℂ h (ball 0 1) ∧
      InjOn (fun z => z⁻¹ + z * h z) (ball 0 1 \ {0}) ∧
      ∀ z ∈ ball (0 : ℂ) 1, (F z - F 0) * (1 + b * z + z ^ 2 * h z) = deriv F 0 * z := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hA : deriv F 0 ≠ 0 := Complex.deriv_ne_zero_of_injOn isOpen_ball hF hinj h0
  set φ₁ := dslope F 0 with hφ₁
  set φ₂ := dslope φ₁ 0 with hφ₂
  have d1 : DifferentiableOn ℂ φ₁ (ball 0 1) :=
    (Complex.differentiableOn_dslope ball_mem_nhds_zero).mpr hF
  have d2 : DifferentiableOn ℂ φ₂ (ball 0 1) :=
    (Complex.differentiableOn_dslope ball_mem_nhds_zero).mpr d1
  have e1 : ∀ z, F z - F 0 = z * φ₁ z := fun z => by
    simpa using (sub_smul_dslope F 0 z).symm
  have e2 : ∀ z, φ₁ z - deriv F 0 = z * φ₂ z := fun z => by
    have h1 := sub_smul_dslope φ₁ 0 z
    simp only [sub_zero, smul_eq_mul] at h1
    rw [h1, hφ₁, dslope_same]
  have n1 : ∀ z ∈ ball (0 : ℂ) 1, φ₁ z ≠ 0 := by
    intro z hz hcon
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hφ₁, dslope_same] at hcon
      exact hA hcon
    · refine hz0 (hinj hz h0 ?_)
      rw [← sub_eq_zero, e1, hcon, mul_zero]
  set H : ℂ → ℂ := fun z => -φ₂ z / φ₁ z with hH
  set h := dslope H 0 with hh
  have dh : DifferentiableOn ℂ h (ball 0 1) :=
    (Complex.differentiableOn_dslope ball_mem_nhds_zero).mpr (d2.neg.div d1 n1)
  have e3 : ∀ z, H z = H 0 + z * h z := fun z => by
    have h1 := sub_smul_dslope H 0 z
    simp only [sub_zero, smul_eq_mul] at h1
    rw [h1]
    ring
  have e4 : ∀ z ∈ ball (0 : ℂ) 1, φ₁ z * (1 + z * H z) = deriv F 0 := by
    intro z hz
    have h1 := n1 z hz
    simp only [hH]
    field_simp
    linear_combination e2 z
  refine ⟨H 0, h, dh, ?_, fun z hz => ?_⟩
  · have key : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
        (z⁻¹ + z * h z + H 0) * (F z - F 0) = deriv F 0 := by
      intro z hz hz0
      rw [e1, ← e4 z hz, e3 z]
      field_simp
      ring
    rintro z ⟨hz, hz0⟩ w ⟨hw, hw0⟩ hzw
    simp only [mem_singleton_iff] at hz0 hw0 hzw
    have k1 := key z hz hz0
    have k2 := key w hw hw0
    rw [hzw] at k1
    have hne : w⁻¹ + w * h w + H 0 ≠ 0 := by
      intro hcon
      rw [hcon, zero_mul] at k2
      exact hA k2.symm
    exact hinj hz hw (by linear_combination mul_left_cancel₀ hne (k1.trans k2.symm))
  · rw [e1, ← e4 z hz, e3 z]
    ring

/-- The first derivatives at `0` of `1 + b z + z² h(z)`. -/
private theorem iteratedDeriv_one_add {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) (b : ℂ) :
    iteratedDeriv 1 (fun z => 1 + b * z + z ^ 2 * h z) 0 = b ∧
    iteratedDeriv 2 (fun z => 1 + b * z + z ^ 2 * h z) 0 = 2 * h 0 ∧
    iteratedDeriv 3 (fun z => 1 + b * z + z ^ 2 * h z) 0 = 6 * deriv h 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hh1 : DifferentiableOn ℂ (deriv h) (ball 0 1) := hh.deriv isOpen_ball
  have hh2 : DifferentiableOn ℂ (deriv (deriv h)) (ball 0 1) := hh1.deriv isOpen_ball
  have D : ∀ {k : ℂ → ℂ}, DifferentiableOn ℂ k (ball 0 1) → ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt k (deriv k z) z := fun hk z hz =>
    (hk.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have E1 : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun z => 1 + b * z + z ^ 2 * h z)
      (b + 2 * z * h z + z ^ 2 * deriv h z) z := by
    intro z hz
    refine ((((hasDerivAt_id z).const_mul b).const_add 1).add
      ((hasDerivAt_pow 2 z).mul (D hh z hz))).congr_deriv ?_
    simp only [mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have E2 : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun z => b + 2 * z * h z + z ^ 2 * deriv h z)
      (2 * h z + 4 * z * deriv h z + z ^ 2 * deriv (deriv h) z) z := by
    intro z hz
    refine ((((hasDerivAt_id z).const_mul 2).mul (D hh z hz)).const_add b |>.add
      ((hasDerivAt_pow 2 z).mul (D hh1 z hz))).congr_deriv ?_
    simp only [mul_one, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have E3 : HasDerivAt (fun z => 2 * h z + 4 * z * deriv h z + z ^ 2 * deriv (deriv h) z)
      (6 * deriv h 0) 0 := by
    refine ((((D hh 0 h0).const_mul 2).add (((hasDerivAt_id (0 : ℂ)).const_mul 4).mul
      (D hh1 0 h0))).add ((hasDerivAt_pow 2 (0 : ℂ)).mul (D hh2 0 h0))).congr_deriv ?_
    simp only [mul_one, id_eq, mul_zero, zero_mul, add_zero, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ring
  have F1 : deriv (fun z => 1 + b * z + z ^ 2 * h z) =ᶠ[𝓝 0]
      fun z => b + 2 * z * h z + z ^ 2 * deriv h z :=
    eventuallyEq_of_mem ball_mem_nhds_zero fun z hz => (E1 z hz).deriv
  have F2 : deriv (deriv (fun z => 1 + b * z + z ^ 2 * h z)) =ᶠ[𝓝 0]
      fun z => 2 * h z + 4 * z * deriv h z + z ^ 2 * deriv (deriv h) z :=
    F1.deriv.trans (eventuallyEq_of_mem ball_mem_nhds_zero fun z hz => (E2 z hz).deriv)
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDeriv_one, F1.self_of_nhds]
    simp
  · rw [iteratedDeriv_succ, iteratedDeriv_one, F2.self_of_nhds]
    simp
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, F2.deriv_eq, E3.deriv]

/-- The Schwarzian derivative and its derivative in terms of the first four derivatives. -/
private theorem schwarzian_eq_iteratedDeriv {z : ℂ} (hF : AnalyticAt ℂ F z)
    (hd : deriv F z ≠ 0) :
    schwarzian F z = iteratedDeriv 3 F z / deriv F z -
      3 / 2 * (iteratedDeriv 2 F z / deriv F z) ^ 2 ∧
    deriv (schwarzian F) z = iteratedDeriv 4 F z / deriv F z -
      iteratedDeriv 3 F z * iteratedDeriv 2 F z / deriv F z ^ 2 -
      3 * (iteratedDeriv 2 F z / deriv F z) *
        (iteratedDeriv 3 F z / deriv F z - (iteratedDeriv 2 F z / deriv F z) ^ 2) := by
  have i2 : iteratedDeriv 2 F = deriv (deriv F) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have i3 : iteratedDeriv 3 F = deriv (deriv (deriv F)) := by rw [iteratedDeriv_succ, i2]
  have i4 : iteratedDeriv 4 F = deriv (deriv (deriv (deriv F))) := by rw [iteratedDeriv_succ, i3]
  rw [i2, i3, i4]
  refine ⟨rfl, ?_⟩
  have d1 := hF.deriv.differentiableAt.hasDerivAt
  have d2 := hF.deriv.deriv.differentiableAt.hasDerivAt
  have d3 := hF.deriv.deriv.deriv.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (schwarzian F) _ z :=
    (d3.div d1 hd).sub (((d2.div d1 hd).pow 2).const_mul (3 / 2))
  rw [h2.deriv]
  simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp

/-- The bound at the origin. -/
private theorem schwarzian_zero_bound (hF : DifferentiableOn ℂ F (ball 0 1))
    (hinj : InjOn F (ball 0 1)) :
    ‖schwarzian F 0‖ ^ 2 + 1 / 8 * ‖deriv (schwarzian F) 0‖ ^ 2 ≤ 36 := by
  have hA : deriv F 0 ≠ 0 :=
    Complex.deriv_ne_zero_of_injOn isOpen_ball hF hinj (mem_ball_self one_pos)
  have hFa : AnalyticAt ℂ F 0 := hF.analyticAt ball_mem_nhds_zero
  obtain ⟨b, h, hh, hhinj, hrec⟩ := exists_reciprocal hF hinj
  have hbound := AreaTheoremTwoCoefficients.norm_sq_add_two_mul_norm_deriv_sq_le_one hh hhinj
  obtain ⟨u1, u2, u3⟩ := iteratedDeriv_one_add hh b
  set u : ℂ → ℂ := fun z => 1 + b * z + z ^ 2 * h z with hu
  have hua : AnalyticAt ℂ u 0 := by
    have := hh.analyticAt ball_mem_nhds_zero
    fun_prop
  set K : ℂ → ℂ := fun z => F z - F 0 with hK
  have hKa : AnalyticAt ℂ K 0 := hFa.sub analyticAt_const
  have Ks : ∀ n, iteratedDeriv (n + 1) K 0 = iteratedDeriv (n + 1) F 0 := by
    intro n
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    congr 1
    ext z
    simp [hK]
  -- differentiate `K u = F' 0 • id` two, three and four times at `0`
  have hprod : ∀ n, iteratedDeriv (n + 2) (fun z => K z * u z) 0 = 0 := by
    intro n
    have h1 : (fun z => K z * u z) =ᶠ[𝓝 0] fun z => deriv F 0 * z :=
      eventuallyEq_of_mem ball_mem_nhds_zero hrec
    have h2 : deriv (fun z => deriv F 0 * z) = fun _ => deriv F 0 := by
      ext z
      simp
    rw [h1.iteratedDeriv_eq, iteratedDeriv_succ', iteratedDeriv_succ', h2]
    simp
  have hL : ∀ n, iteratedDeriv n (fun z => K z * u z) 0 =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i K 0 *
        iteratedDeriv (n - i) u 0 := fun n =>
    iteratedDeriv_fun_mul hKa.contDiffAt hua.contDiffAt
  have E2 := (hL 2).symm.trans (hprod 0)
  have E3 := (hL 3).symm.trans (hprod 1)
  have E4 := (hL 4).symm.trans (hprod 2)
  have k1 := Ks 0
  have k2 := Ks 1
  have k3 := Ks 2
  have k4 := Ks 3
  norm_num [Finset.sum_range_succ, Nat.choose] at E2 E3 E4 k1 k2 k3 k4
  have K0 : K 0 = 0 := sub_self _
  have u0 : u 0 = 1 := by simp [hu]
  have u1' : deriv u 0 = b := by rw [← iteratedDeriv_one, u1]
  rw [K0, u0, u1', k1, k2] at E2
  rw [K0, u0, u1', u2, k1, k2, k3] at E3
  rw [K0, u0, u1', u2, u3, k1, k2, k3, k4] at E4
  have r2 : iteratedDeriv 2 F 0 = -2 * deriv F 0 * b := by linear_combination E2
  have r3 : iteratedDeriv 3 F 0 = -6 * deriv F 0 * h 0 + 6 * deriv F 0 * b ^ 2 := by
    rw [r2] at E3
    linear_combination E3
  have r4 : iteratedDeriv 4 F 0 = -24 * deriv F 0 * deriv h 0 + 48 * deriv F 0 * b * h 0 -
      24 * deriv F 0 * b ^ 3 := by
    rw [r2, r3] at E4
    linear_combination E4
  obtain ⟨s0, s1⟩ := schwarzian_eq_iteratedDeriv hFa hA
  have t0 : schwarzian F 0 = -6 * h 0 := by
    rw [s0, r2, r3]
    field_simp
    ring
  have t1 : deriv (schwarzian F) 0 = -24 * deriv h 0 := by
    rw [s1, r2, r3, r4]
    field_simp
    ring
  rw [t0, t1, norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_ofNat, Complex.norm_ofNat]
  linarith

end AtZero

section Moebius

variable {w z : ℂ}

private theorem one_sub_norm_sq_pos (hw : w ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖w‖ ^ 2 := by
  rw [mem_ball_zero_iff] at hw
  nlinarith [norm_nonneg w]

private theorem one_sub_mul_conj (w : ℂ) : 1 - w * conj w = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

private theorem one_sub_mul_conj_ne_zero (hw : w ∈ ball (0 : ℂ) 1) : 1 - w * conj w ≠ 0 := by
  rw [one_sub_mul_conj]
  exact_mod_cast (one_sub_norm_sq_pos hw).ne'

private theorem moebius_den_ne_zero (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    1 + conj w * z ≠ 0 := by
  intro h
  rw [mem_ball_zero_iff] at hw hz
  have h1 : ‖conj w * z‖ = 1 := by
    rw [show conj w * z = -1 by linear_combination h, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg w, norm_nonneg z]

private theorem moebius_mapsTo (hw : w ∈ ball (0 : ℂ) 1) :
    MapsTo (fun z => (z + w) / (1 + conj w * z)) (ball 0 1) (ball 0 1) := by
  intro z hz
  have h1 : ‖1 + conj w * z‖ ^ 2 - ‖z + w‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have h2 := mul_pos (one_sub_norm_sq_pos hw) (one_sub_norm_sq_pos hz)
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr (moebius_den_ne_zero hw hz))]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

private theorem moebius_injOn (hw : w ∈ ball (0 : ℂ) 1) :
    InjOn (fun z => (z + w) / (1 + conj w * z)) (ball 0 1) := by
  intro z hz v hv h
  simp only at h
  rw [div_eq_div_iff (moebius_den_ne_zero hw hz) (moebius_den_ne_zero hw hv)] at h
  have h3 : (z - v) * (1 - w * conj w) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (one_sub_mul_conj_ne_zero hw))

private theorem hasDerivAt_moebius_inv (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun z => (1 + conj w * z)⁻¹) (-conj w * (1 + conj w * z)⁻¹ ^ 2) z := by
  refine ((((hasDerivAt_id z).const_mul (conj w)).const_add 1).inv
    (moebius_den_ne_zero hw hz)).congr_deriv ?_
  simp only [id_eq, mul_one, div_eq_mul_inv, inv_pow]

private theorem hasDerivAt_moebius (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun z => (z + w) / (1 + conj w * z))
      ((1 - w * conj w) * (1 + conj w * z)⁻¹ ^ 2) z := by
  have hd := moebius_den_ne_zero hw hz
  refine (((hasDerivAt_id z).add_const w).mul (hasDerivAt_moebius_inv hw hz)).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

/-- The Schwarzian derivative of a disc automorphism vanishes. -/
private theorem schwarzian_moebius (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    schwarzian (fun z => (z + w) / (1 + conj w * z)) z = 0 := by
  have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have e1 : deriv (fun z => (z + w) / (1 + conj w * z)) =ᶠ[𝓝 z]
      fun z => (1 - w * conj w) * (1 + conj w * z)⁻¹ ^ 2 :=
    eventuallyEq_of_mem hnhds fun v hv => (hasDerivAt_moebius hw hv).deriv
  have e2 : deriv (deriv (fun z => (z + w) / (1 + conj w * z))) =ᶠ[𝓝 z]
      fun z => (1 - w * conj w) * (-2 * conj w * (1 + conj w * z)⁻¹ ^ 3) := by
    refine e1.deriv.trans (eventuallyEq_of_mem hnhds fun v hv => ?_)
    refine HasDerivAt.deriv ((((hasDerivAt_moebius_inv hw hv).pow 2).const_mul
      (1 - w * conj w)).congr_deriv ?_)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have e3 : deriv (deriv (deriv (fun z => (z + w) / (1 + conj w * z)))) z =
      (1 - w * conj w) * (6 * conj w ^ 2 * (1 + conj w * z)⁻¹ ^ 4) := by
    rw [e2.deriv_eq]
    refine HasDerivAt.deriv (((((hasDerivAt_moebius_inv hw hz).pow 3).const_mul
      (-2 * conj w)).const_mul (1 - w * conj w)).congr_deriv ?_)
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    ring
  have h1 := one_sub_mul_conj_ne_zero hw
  have h2 := moebius_den_ne_zero hw hz
  rw [schwarzian, e3, e2.self_of_nhds, e1.self_of_nhds]
  field_simp
  ring

end Moebius

variable {f : ℂ → ℂ}

/-- An injective holomorphic function on the unit disc has a holomorphic Schwarzian derivative. -/
theorem differentiableOn_schwarzian (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) : DifferentiableOn ℂ (schwarzian f) (ball 0 1) := by
  have h1 := hf.deriv isOpen_ball
  have h2 := h1.deriv isOpen_ball
  have h3 := h2.deriv isOpen_ball
  have h0 : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz =>
    Complex.deriv_ne_zero_of_injOn isOpen_ball hf hinj hz
  exact (h3.div h1 h0).sub (((h2.div h1 h0).pow 2).const_mul (3 / 2))

/-- For `f` injective holomorphic on the unit disc with Schwarzian `S`, and `|w| < 1`:
`(1 - |w|²)⁴ (|S(w)|² + |(1 - |w|²) S'(w) - 4 conj(w) S(w)|² / 8) ≤ 36`. -/
theorem schwarzian_area_bound (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (1 - ‖w‖ ^ 2) ^ 4 * (‖schwarzian f w‖ ^ 2 +
      1 / 8 * ‖((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv (schwarzian f) w - 4 * conj w * schwarzian f w‖ ^ 2)
      ≤ 36 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set M : ℂ → ℂ := fun z => (z + w) / (1 + conj w * z) with hM
  have hMd : DifferentiableOn ℂ M (ball 0 1) := fun z hz =>
    (hasDerivAt_moebius hw hz).differentiableAt.differentiableWithinAt
  have hb := schwarzian_zero_bound (hf.comp hMd (moebius_mapsTo hw))
    (hinj.comp (moebius_injOn hw) (moebius_mapsTo hw))
  have hcpos := one_sub_norm_sq_pos hw
  have hc := one_sub_mul_conj w
  set c : ℝ := 1 - ‖w‖ ^ 2 with hcdef
  have hEq : schwarzian (f ∘ M) =ᶠ[𝓝 0]
      fun z => schwarzian f (M z) * ((c : ℂ) * (1 + conj w * z)⁻¹ ^ 2) ^ 2 := by
    refine eventuallyEq_of_mem ball_mem_nhds_zero fun z hz => ?_
    have hMz := moebius_mapsTo hw hz
    have hdM : deriv M z = (c : ℂ) * (1 + conj w * z)⁻¹ ^ 2 := by
      rw [← hc]
      exact (hasDerivAt_moebius hw hz).deriv
    rw [schwarzian_comp (hMd.analyticAt (isOpen_ball.mem_nhds hz))
      (hf.analyticAt (isOpen_ball.mem_nhds hMz))
      (Complex.deriv_ne_zero_of_injOn isOpen_ball hMd (moebius_injOn hw) hz)
      (Complex.deriv_ne_zero_of_injOn isOpen_ball hf hinj hMz), hdM, schwarzian_moebius hw hz,
      add_zero]
  have hM0 : M 0 = w := by simp [hM]
  have v0 : schwarzian (f ∘ M) 0 = (c : ℂ) ^ 2 * schwarzian f w := by
    rw [hEq.self_of_nhds]
    simp only [hM0, mul_zero, add_zero, inv_one, one_pow, mul_one]
    ring
  have hS : HasDerivAt (schwarzian f) (deriv (schwarzian f) w) (M 0) := by
    rw [hM0]
    exact ((differentiableOn_schwarzian hf hinj).differentiableAt
      (isOpen_ball.mem_nhds hw)).hasDerivAt
  have hMder : HasDerivAt M (c : ℂ) 0 := by
    have h1 := hasDerivAt_moebius hw h0
    rw [hc] at h1
    simpa using h1
  have v1 : deriv (schwarzian (f ∘ M)) 0 =
      (c : ℂ) ^ 2 * ((c : ℂ) * deriv (schwarzian f) w - 4 * conj w * schwarzian f w) := by
    rw [hEq.deriv_eq]
    refine (((hS.comp 0 hMder).mul ((((hasDerivAt_moebius_inv hw h0).pow 2).const_mul
      (c : ℂ)).pow 2)).congr_deriv ?_).deriv
    simp only [Function.comp_apply, Pi.pow_apply, hM0, mul_zero, add_zero, inv_one, one_pow,
      mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  rw [v0, v1, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hcpos.le] at hb
  calc _ = (c ^ 2 * ‖schwarzian f w‖) ^ 2 + 1 / 8 * (c ^ 2 *
        ‖(c : ℂ) * deriv (schwarzian f) w - 4 * conj w * schwarzian f w‖) ^ 2 := by ring
    _ ≤ 36 := hb

end MathlibExt.Analysis.Complex.SchwarzianAreaBound
