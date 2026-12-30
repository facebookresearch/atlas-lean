/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomMatrix.TracyWidom.SignedVandermonde

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Polynomial

/-!
# The derivative of a truncated Selberg-type integral

The integral `Z(t)` of `|Δ(y)| ∏ᵢ yᵢ^b e^{-yᵢ/2}` over the cube `(0, t)^N` with even `N`, where `Δ`
is the Vandermonde determinant, satisfies a linear differential equation in `t` whose coefficient
is written through the truncated Laguerre polynomials.

## Main definitions

* `leadCoeff`, `twiceLogDeriv` : the coefficients of the equation.

## Main results

* `hasDerivAt_absVdmInt` : the differential equation for `Z`.
* `hasDerivAt_leadCoeff` : the differential equation for `leadCoeff`.
-/

@[expose] public section

open Polynomial MeasureTheory Set Filter Topology

namespace MathlibExt.Probability.TracyWidom

noncomputable section

variable (b : ℕ)

private lemma halfMeasure_univ_pos {t : ℝ} (ht : 0 < t) : 0 < halfMeasure b t univ := by
  have h1 : 0 < ∫ _x, (1:ℝ) ∂(halfMeasure b t) := by
    rw [integral_halfMeasure b ht.le]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x hx => ?_) ht
    rw [one_mul]; exact halfWeight_pos b hx.1
  rw [integral_const, smul_eq_mul, mul_one] at h1
  exact (ENNReal.toReal_pos_iff.1 h1).1

private lemma ae_prod_pos {N : ℕ} (t : ℝ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin N => halfMeasure b t), 0 < ∏ i, (t - x i) := by
  filter_upwards [ae_pi_mem (N := N) (halfMeasure b t) (ae_halfMeasure_mem b t)] with x hx
  exact Finset.prod_pos fun i _ => by linarith [(hx i).2]

private lemma charPolyInt_nonneg {N : ℕ} (t : ℝ) : 0 ≤ charPolyInt N (halfMeasure b t) t := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_prod_pos b (N := N) t] with x hx
  exact mul_nonneg hx.le (abs_nonneg _)

private lemma integrable_charPolyInt {N : ℕ} (t ζ : ℝ) :
    Integrable (fun x : Fin N → ℝ => (∏ i, (ζ - x i)) * |vdm x|)
        (Measure.pi fun _ => halfMeasure b t) :=
  integrable_pi_of_continuous _ (ae_halfMeasure_mem' b t)
    ((by fun_prop : Continuous fun x : Fin N → ℝ => ∏ i, (ζ - x i)).mul continuous_vdm.abs)

private lemma absVdmInt_succ_eq_halfMeasure {N : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    absVdmInt (N + 1) (halfMeasure b t)
        = ∫ ζ in (0:ℝ)..t, (N + 1) * charPolyInt N (halfMeasure b ζ) ζ * halfWeight b ζ := by
  rw [absVdmInt_succ_eq (halfMeasure b t) (ae_halfMeasure_mem' b t), ← integral_const_mul, ←
      integral_halfMeasure b ht]
  refine integral_congr_ae ?_
  filter_upwards [ae_halfMeasure_mem b t] with ζ hζ
  rw [halfMeasure_restrict b hζ.2.le]

private lemma absVdmInt_pos {N : ℕ} : ∀ {t : ℝ}, 0 < t → 0 < absVdmInt N (halfMeasure b t) := by
  induction N with
  | zero =>
    intro t ht
    have : absVdmInt 0 (halfMeasure b t) = 1 := by simp [absVdmInt, vdm, Measure.real]
    rw [this]; exact one_pos
  | succ N ih =>
    intro t ht
    have hPi : ∀ ζ, 0 < ζ → 0 < charPolyInt N (halfMeasure b ζ) ζ := by
      intro ζ hζ
      refine lt_of_le_of_ne (charPolyInt_nonneg b ζ) fun h0 => ?_
      have h1 := (integral_eq_zero_iff_of_nonneg_ae (by
        filter_upwards [ae_prod_pos b (N := N) ζ] with x hx
        exact mul_nonneg hx.le (abs_nonneg _)) (integrable_charPolyInt b ζ ζ)).1 h0.symm
      have h2 : absVdmInt N (halfMeasure b ζ) = 0 := by
        rw [absVdmInt, integral_congr_ae (g := fun _ => 0), integral_zero]
        filter_upwards [h1, ae_prod_pos b (N := N) ζ] with x hx1 hx2
        simpa [hx2.ne'] using hx1
      exact (ih hζ).ne' h2
    refine lt_of_le_of_ne (integral_nonneg fun _ => abs_nonneg _) fun h0 => ?_
    have h0' : absVdmInt (N + 1) (halfMeasure b t) = 0 := h0.symm
    rw [absVdmInt_succ_eq (halfMeasure b t) (ae_halfMeasure_mem' b t)] at h0'
    have h1 := (mul_eq_zero.1 h0').resolve_left (by positivity)
    have hpos : ∀ᵐ ζ ∂(halfMeasure b t),
        0 < charPolyInt N ((halfMeasure b t).restrict (Iio ζ)) ζ := by
      filter_upwards [ae_halfMeasure_mem b t] with ζ hζ
      rw [halfMeasure_restrict b hζ.2.le]; exact hPi ζ hζ.1
    have h2 := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun ζ h => h.le)
      (integrable_charPolyInt_restrict (halfMeasure b t) (ae_halfMeasure_mem' b t))).1 h1
    have h3 : ∀ᵐ ζ ∂(halfMeasure b t), False := by
      filter_upwards [hpos, h2] with ζ h4 h5
      exact h4.ne' h5
    rw [ae_iff] at h3
    simp only [not_false_eq_true, ofPred_true] at h3
    exact (halfMeasure_univ_pos b ht).ne' h3

/-- The integral `∫ |Δ(y)| ∏ᵢ sign(z - yᵢ) dμ(y₁) ⋯ dμ(y_N)`, where `Δ = vdm` is the Vandermonde
determinant and `μ = halfMeasure b t` is the measure `x^b e^{-x/2} dx` on `(0, t)`. -/
private def signedVdmInt (N : ℕ) (t z : ℝ) : ℝ :=
  ∫ y : Fin N → ℝ, |vdm y| * ∏ i, Real.sign (z - y i) ∂(Measure.pi fun _ => halfMeasure b t)

private lemma signedVdmInt_self {N : ℕ} (t : ℝ) :
    signedVdmInt b N t t = absVdmInt N (halfMeasure b t) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_pi_mem (N := N) (halfMeasure b t) (ae_halfMeasure_mem b t)] with y hy
  rw [Finset.prod_eq_one fun i _ => Real.sign_of_pos (by linarith [(hy i).2]), mul_one]

private lemma signedVdmInt_eq {m : ℕ} (hm : Odd m) {t : ℝ} {p : ℝ[X]}
    (hp : ∀ ζ, charPolyInt m (halfMeasure b t) ζ = p.eval ζ) {z : ℝ} (hz : z ∈ Icc 0 t) :
    signedVdmInt b (m + 1) t z = absVdmInt (m + 1) (halfMeasure b t) + 2 *
        ((m + 1) * polyInt (halfWeight b) z p) := by
  rw [signedVdmInt, integral_abs_vdm_mul_prod_realSign (halfMeasure b t) (ae_halfMeasure_mem' b t)
      z,
      hm.add_one.neg_one_pow, one_mul]
  congr 3
  have h1 : ∀ ζ, (if ζ < z then charPolyInt m (halfMeasure b t) ζ else 0)
      = (Iio z).indicator (fun ζ => p.eval ζ) ζ := by
    intro ζ; simp only [hp, Set.indicator, mem_Iio]
  simp only [h1]
  rw [integral_indicator measurableSet_Iio, halfMeasure_restrict b hz.2,
      integral_halfMeasure b hz.1, polyInt_apply]

-- The logarithmic derivative in terms of orthogonal polynomials.
private lemma exists_lead_coeff {m : ℕ} (hm : Odd m) {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, c * halfMoment b m t = theta b m t - 1 ∧
      2 * ((m + 1) * charPolyInt m (halfMeasure b t) t * halfWeight b t)
          = absVdmInt (m + 1) (halfMeasure b t)
        * (endDensity (2 * b + 1) m t + c * halfWeight b t * endVal (2 * b + 1) m t) := by
  obtain ⟨p, hpd, hp⟩ := charPolyInt_eq_eval (N := m) (halfMeasure b t) (ae_halfMeasure_mem' b t)
  set Z := absVdmInt (m + 1) (halfMeasure b t) with hZ
  have hZ0 : 0 < Z := absVdmInt_pos b ht
  have hm1 : (0:ℝ) < m + 1 := by positivity
  -- total integral of the polynomial vanishes
  have hp0 : polyInt (halfWeight b) t p = 0 := by
    have h1 := signedVdmInt_eq b hm hp (right_mem_Icc.2 ht.le)
    rw [signedVdmInt_self] at h1
    have h2 : (m + 1 : ℝ) * polyInt (halfWeight b) t p = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left hm1.ne'
  -- orthogonality to the weight times low degree polynomials
  have horth : ∀ g : ℝ[X], g.degree < (m : WithBot ℕ) →
      2 * ((m + 1) * polyInt (laguerreWeight (2 * b + 1)) t (p * g)) = Z *
          (t * g.eval t * halfWeight b t) := by
    intro g hg
    set f : ℝ[X] := C (b + 1 : ℝ) * g + X * derivative g - C (1 / 2 : ℝ) * (X * g) with hf
    have hfd : f.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
      have hg' : g.degree < ((m + 1 : ℕ) : WithBot ℕ) :=
          hg.trans (by exact_mod_cast Nat.lt_succ_self m)
      refine mem_degreeLT.1 (Submodule.sub_mem _ (Submodule.add_mem _ (mem_degreeLT.2 ?_)
        (mem_degreeLT.2 ?_)) (mem_degreeLT.2 ?_))
      · exact (degree_C_mul_le' _ _).trans_lt hg'
      · exact degree_X_mul_derivative_lt hg'
      · exact (degree_C_mul_le' _ _).trans_lt (degree_X_mul_lt hg)
    have h1 := integral_signed_orth (N := m + 1) (halfMeasure b t) (ae_halfMeasure_mem' b t) hfd
    rw [integral_halfMeasure b ht.le] at h1
    have h2 : ∫ z in (0:ℝ)..t, (Z + 2 * ((m + 1) * polyInt (halfWeight b) z p)) *
        (f.eval z * halfWeight b z) = 0 := by
      refine Eq.trans (intervalIntegral.integral_congr fun z hz => ?_) h1
      rw [uIcc_of_le ht.le] at hz
      have h3 := signedVdmInt_eq b hm hp hz
      rw [signedVdmInt] at h3
      simp only [h3]; ring
    have hu : ∀ z ∈ uIcc (0:ℝ) t,
        HasDerivAt (fun z => Z + 2 * ((m + 1) * polyInt (halfWeight b) z p))
          (2 * ((m + 1) * (p.eval z * halfWeight b z))) z := fun z _ =>
      (((hasDerivAt_polyInt (halfWeight b) z p).const_mul (m + 1 : ℝ)).const_mul
        (2 : ℝ)).const_add Z
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
      (fun z _ => hasDerivAt_ibp_halfWeight b z g) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hp0] at h2
    have h4 : ∫ z in (0:ℝ)..t, 2 * ((m + 1) * (p.eval z * halfWeight b z)) *
        (z * g.eval z * halfWeight b z)
        = 2 * ((m + 1) * polyInt (laguerreWeight (2 * b + 1)) t (p * g)) := by
      rw [polyInt_apply, ← intervalIntegral.integral_const_mul, ←
          intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => ?_
      simp only [laguerreWeight_eq, eval_mul]; ring
    rw [h4] at h2
    simp only [mul_zero, add_zero, zero_mul, sub_zero] at h2
    linarith
  -- expansion of the polynomial
  set K := Z * (t * halfWeight b t) / (2 * (m + 1)) with hK
  set c' := polyInt (laguerreWeight (2 * b + 1)) t (p * laguerreT (2 * b + 1) t m)
      / normSqT (2 * b + 1) m t with hc'
  have hexp : p = C K * endKernel (2 * b + 1) t m + C c' * laguerreT (2 * b + 1) t m := by
    conv_lhs => rw [laguerreT_expand (2 * b + 1) ht hpd, Finset.sum_range_succ]
    rw [← hc', endKernel, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 := horth (laguerreT (2 * b + 1) t i) ((laguerreT_degree_le (2 * b + 1) t i).trans_lt
      (by exact_mod_cast Finset.mem_range.1 hi))
    have h2 : polyInt (laguerreWeight (2 * b + 1)) t (p * laguerreT (2 * b + 1) t i)
        = K * (laguerreT (2 * b + 1) t i).eval t := by
      rw [hK]; field_simp; linarith
    rw [h2, mul_div_assoc, C_mul, mul_assoc]
  refine ⟨2 * (m + 1) * c' / Z, ?_, ?_⟩
  · have h1 := hp0
    rw [hexp, map_add, polyInt_C_mul, polyInt_C_mul, polyInt_endKernel, halfMoment_def] at h1
    rw [theta]
    have h2 : c' * halfMoment b m t = -(K * kernelMoment b m t) := by linarith
    calc 2 * (m + 1) * c' / Z * halfMoment b m t
        = 2 * (m + 1) / Z * (c' * halfMoment b m t) := by ring
      _ = _ := by rw [h2, hK]; field_simp; ring
  · rw [hp t]
    conv_lhs => rw [hexp]
    rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, endVal_def, ← eval_endKernel,
        laguerreWeight_eq, hK]
    field_simp

private lemma eventually_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hf' : 0 < f') : ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hf')
  have h2 : ∀ᶠ y in 𝓝[>] x, 0 < slope f x y :=
    h1.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
  filter_upwards [h2, self_mem_nhdsWithin] with y h3 h4
  rw [slope_def_field] at h3
  have h5 : 0 < y - x := sub_pos.2 h4
  have h6 : 0 < f y - f x := by
    by_contra hcon
    exact absurd h3 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) h5.le))
  linarith

/-- For odd `m` and `t > 0`, `∫₀ᵗ p_m(x) x^b e^{-x/2} dx < 0`, where
`p_m = laguerreT (2 * b + 1) t m`. -/
lemma halfMoment_neg {m : ℕ} (hm : Odd m) {t : ℝ} (ht : 0 < t) : halfMoment b m t < 0 := by
  obtain ⟨i, rfl⟩ := hm
  obtain ⟨hP, -, hT, -⟩ := tendsto_halfMoment_theta b (2 * i + 1)
  rw [halfMomentLim_odd] at hP
  -- negative near infinity
  obtain ⟨T, hTt, hTneg⟩ : ∃ T, t < T ∧ halfMoment b (2 * i + 1) T < 0 := by
    obtain ⟨T, hT1⟩ := eventually_atTop.1 (hT.eventually (lt_mem_nhds one_pos))
    set T' := max T (t + 1) with hT'
    have hT'0 : 0 < T' := by have := le_max_right T (t + 1); linarith
    have hmono : StrictMonoOn (halfMoment b (2 * i + 1)) (Ici T') := by
      refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
      · intro x hx
        exact (hasDerivAt_halfMoment b (hT'0.trans_le hx) _).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx0 : 0 < x := hT'0.trans hx
        rw [(hasDerivAt_halfMoment b hx0 _).deriv]
        exact mul_pos (mul_pos (halfWeight_pos b hx0) (endVal_pos _ hx0 _))
          (hT1 x ((le_max_left _ _).trans (le_of_lt hx)))
    refine ⟨T', by have := le_max_right T (t + 1); linarith, ?_⟩
    have h1 : halfMoment b (2 * i + 1) T' < halfMoment b (2 * i + 1) (T' + 1) :=
      hmono self_mem_Ici (by simp) (by linarith)
    have h2 : halfMoment b (2 * i + 1) (T' + 1) ≤ 0 := by
      refine ge_of_tendsto hP ?_
      filter_upwards [eventually_ge_atTop (T' + 1)] with x hx
      exact hmono.monotoneOn (by simp) (by simp only [mem_Ici]; linarith) hx
    linarith
  by_contra hcon
  push Not at hcon
  have hcont : ContinuousOn (halfMoment b (2 * i + 1)) (Icc t T) := fun x hx =>
    (hasDerivAt_halfMoment b (ht.trans_le hx.1) _).continuousAt.continuousWithinAt
  have hcl := hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0:ℝ)))
  obtain ⟨s, ⟨hsI, hs0⟩, hsmax⟩ := (isCompact_Icc.of_isClosed_subset hcl
    inter_subset_left).exists_isGreatest ⟨t, left_mem_Icc.2 hTt.le, hcon⟩
  have hs0' : 0 ≤ halfMoment b (2 * i + 1) s := hs0
  have hspos : 0 < s := ht.trans_le hsI.1
  have hsT : s < T := lt_of_le_of_ne hsI.2 fun h => by rw [h] at hs0'; linarith
  have hD := hasDerivAt_halfMoment b hspos (2 * i + 1)
  have hev : ∀ᶠ y in 𝓝[>] s, 0 ≤ halfMoment b (2 * i + 1) y := by
    rcases hs0'.eq_or_lt with h | h
    · obtain ⟨c, hc, -⟩ := exists_lead_coeff b ⟨i, rfl⟩ hspos
      rw [← h, mul_zero] at hc
      have hth : theta b (2 * i + 1) s = 1 := by linarith
      have h1 := eventually_gt_of_hasDerivAt_pos hD (by
        rw [hth, mul_one]; exact mul_pos (halfWeight_pos b hspos) (endVal_pos _ hspos _))
      filter_upwards [h1] with y hy
      linarith
    · exact ((hD.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds).mono
        fun y hy => le_of_lt hy
  obtain ⟨y, hy1, hy2⟩ := (hev.and (Ioo_mem_nhdsGT hsT)).exists
  exact absurd (hsmax ⟨⟨hsI.1.trans hy2.1.le, hy2.2.le⟩, hy1⟩) (not_le.2 hy2.1)

/-- The quotient `c_m(t) = (θ_m(t) - 1) / Ψ_m(t)`, where `θ_m = theta b m` and
`Ψ_m = halfMoment b m`. -/
def leadCoeff (m : ℕ) (t : ℝ) : ℝ := (theta b m t - 1) / halfMoment b m t

/-- For odd `j + 1` and `t > 0`, the function `c = leadCoeff b (j + 1)` satisfies
`c'(t) = (w / 2) (E_j / h_j - c(t)² E_{j+1})`, where `w = t^b e^{-t/2}`,
`E_i = endVal (2 * b + 1) i t` and `h_j = normSqT (2 * b + 1) j t`. -/
lemma hasDerivAt_leadCoeff {j : ℕ} (hj : Odd (j + 1)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (leadCoeff b (j + 1))
      (halfWeight b t / 2 * (endVal (2 * b + 1) j t / normSqT (2 * b + 1) j t
        - leadCoeff b (j + 1) t ^ 2 * endVal (2 * b + 1) (j + 1) t)) t := by
  have h0 := (halfMoment_neg b hj ht).ne
  have hh0 := (normSqT_pos (2 * b + 1) ht j).ne'
  have h1 := ((hasDerivAt_theta b ht j).sub_const 1).fun_div (hasDerivAt_halfMoment b ht (j + 1)) h0
  refine h1.congr_deriv ?_
  have h2 := theta_sq b ht j
  rw [leadCoeff]
  field_simp
  rw [eq_comm, ← sub_eq_zero] at h2
  field_simp at h2
  linear_combination (halfWeight b t * endVal (2 * b + 1) (j + 1) t) * h2

/-- The sum `ρ_m(t) + c_m(t) t^b e^{-t/2} E_m(t)`, where `ρ_m = endDensity (2 * b + 1) m`,
`c_m = leadCoeff b m` and `E_m = endVal (2 * b + 1) m`. -/
def twiceLogDeriv (m : ℕ) (t : ℝ) : ℝ :=
  endDensity (2 * b + 1) m t + leadCoeff b m t * halfWeight b t * endVal (2 * b + 1) m t

private lemma continuousAt_endDensity (α j : ℕ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (endDensity α j) t := by
  have : endDensity α j = fun t => ∑ i ∈ Finset.range j, laguerreWeight α t * endVal α i t ^ 2 /
      normSqT α i t := rfl
  rw [this]
  refine tendsto_finsetSum _ fun i _ => ?_
  have h1 : ContinuousAt (endVal α i) t := by
    rcases i with _ | i
    · have : endVal α 0 = fun _ => 1 := funext fun s => endVal_zero α s
      rw [this]; exact continuousAt_const
    · exact (hasDerivAt_endVal α ht i).continuousAt
  exact ((laguerreWeight α).continuous.continuousAt.mul (h1.pow 2)).div
    (hasDerivAt_normSqT α ht i).continuousAt (normSqT_pos α ht i).ne'

/-- For odd `j + 1` and `t > 0`, the integral `Z(t)` of `|Δ(y)| ∏ᵢ yᵢ^b e^{-yᵢ/2}` over
`y ∈ (0, t)^{j+2}`, where `Δ = vdm` is the Vandermonde determinant, satisfies
`Z'(t) = (1/2) R(t) Z(t)` with `R = twiceLogDeriv b (j + 1)`. -/
lemma hasDerivAt_absVdmInt {j : ℕ} (hj : Odd (j + 1)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => absVdmInt (j + 1 + 1) (halfMeasure b t))
      (1 / 2 * twiceLogDeriv b (j + 1) t * absVdmInt (j + 1 + 1) (halfMeasure b t)) t := by
  set f : ℝ → ℝ := fun ζ => ((j + 1 : ℕ) + 1) * charPolyInt (j + 1) (halfMeasure b ζ) ζ
      * halfWeight b ζ with hf
  have hZf : ∀ s, 0 ≤ s → absVdmInt (j + 1 + 1) (halfMeasure b s) = ∫ ζ in (0:ℝ)..s, f ζ := fun s hs
      =>
    absVdmInt_succ_eq_halfMeasure b hs
  have hfR : ∀ s, 0 < s
      → f s = 1 / 2 * twiceLogDeriv b (j + 1) s * absVdmInt (j + 1 + 1) (halfMeasure b s) := by
    intro s hs
    obtain ⟨c, hc1, hc2⟩ := exists_lead_coeff b hj hs
    have hc : c = leadCoeff b (j + 1) s := by
      rw [leadCoeff, ← hc1, mul_div_cancel_right₀ _ (halfMoment_neg b hj hs).ne]
    rw [hc] at hc2
    simp only [hf, twiceLogDeriv]
    linarith
  have hint : ∀ s, 0 < s → IntervalIntegrable f volume 0 s := by
    intro s hs
    by_contra hcon
    have h1 := intervalIntegral.integral_undef hcon
    rw [← hZf s hs.le] at h1
    exact (absVdmInt_pos b hs).ne' h1
  have hZc : ∀ s, 0 < s → ContinuousAt (fun t => absVdmInt (j + 1 + 1) (halfMeasure b t)) s := by
    intro s hs
    have hs1 : (0:ℝ) ≤ s + 1 := by linarith
    have h0 : IntegrableOn f (uIcc 0 (s + 1)) := by
      rw [uIcc_of_le hs1]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs1).1 (hint (s + 1) (by linarith))
    have h1 := intervalIntegral.continuousOn_primitive_interval h0
    rw [uIcc_of_le hs1] at h1
    have h2 : ContinuousAt (fun x => ∫ ζ in (0:ℝ)..x, f ζ) s :=
      h1.continuousAt (Icc_mem_nhds hs (by linarith))
    refine h2.congr ?_
    filter_upwards [lt_mem_nhds hs] with x hx using (hZf x hx.le).symm
  have hRc : ∀ s, 0 < s → ContinuousAt (twiceLogDeriv b (j + 1)) s := by
    intro s hs
    exact (continuousAt_endDensity _ _ hs).add (((hasDerivAt_leadCoeff b hj hs).continuousAt.mul
      (halfWeight b).continuous.continuousAt).mul (hasDerivAt_endVal _ hs j).continuousAt)
  have hfc : ∀ s, 0 < s → ContinuousAt f s := by
    intro s hs
    have h1 : ContinuousAt
        (fun s => 1 / 2 * twiceLogDeriv b (j + 1) s * absVdmInt (j + 1 + 1) (halfMeasure b s)) s :=
      (continuousAt_const.mul (hRc s hs)).mul (hZc s hs)
    refine h1.congr ?_
    filter_upwards [lt_mem_nhds hs] with x hx using (hfR x hx).symm
  have hcont : ContinuousOn f (Ioi 0) := fun s hs => (hfc s hs).continuousWithinAt
  have h1 := intervalIntegral.integral_hasDerivAt_right (hint t ht)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hfc t ht)
  rw [← hfR t ht]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with x hx using hZf x hx.le

end

end MathlibExt.Probability.TracyWidom
