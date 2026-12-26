/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Distance from one under complex powers

This file copies Theorem 1 from a prior formalization of Radoš Bakić's paper
*On inequality |zⁿ − 1| ≥ |z − 1|*, arXiv:1406.1166v1 (4 June 2014),
in `FormalizedPapers/Analysis/Bakic2014/PowerInequality/Main.lean`.
-/

public section

open Complex Metric Real Set Filter Topology

namespace Complex

set_option maxHeartbeats 800000 in
-- The boundary comparison and maximum modulus argument require a local heartbeat budget.
/-- On the closed disc centered at `1 / 2` with radius `1 / 2`, the principal complex power
with real exponent `n ≥ 1` does not decrease distance from `1`.
The inequality is strict when `n > 1` and `z` is neither `0` nor `1`. -/
theorem norm_sub_one_le_norm_cpow_sub_one (n : ℝ) (hn : 1 ≤ n) :
    (∀ z : ℂ, ‖z - (1 / 2 : ℂ)‖ ≤ 1 / 2 → ‖z - 1‖ ≤ ‖z ^ (n : ℂ) - 1‖) ∧
      (1 < n → ∀ z : ℂ, ‖z - (1 / 2 : ℂ)‖ ≤ 1 / 2 → z ≠ 0 → z ≠ 1 →
        ‖z - 1‖ < ‖z ^ (n : ℂ) - 1‖) := by
  let c : ℂ := 1 / 2
  let U : Set ℂ := ball c (1 / 2)
  let p : ℂ → ℂ := fun z => z ^ (n : ℂ)
  let f : ℂ → ℂ := dslope p 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hclosure : closure U = closedBall c (1 / 2) := by
    exact closure_ball c (by norm_num)
  have hmem_re_nonneg : ∀ z : ℂ, z ∈ closure U → 0 ≤ z.re := by
    intro z hz
    rw [hclosure] at hz
    have hd := hz
    rw [mem_closedBall, Complex.dist_eq, Complex.norm_def] at hd
    have hsqrt : Real.sqrt (Complex.normSq (z - c)) ≤ 1 / 2 := by
      simpa [c] using hd
    have hsq : (z.re - 1 / 2) * (z.re - 1 / 2) ≤ (1 / 2 : ℝ) * (1 / 2) := by
      have hsq' := (sq_le_sq₀ (Real.sqrt_nonneg _) hhalf.le).2 hsqrt
      rw [Real.sq_sqrt (Complex.normSq_nonneg _)] at hsq'
      rw [Complex.normSq_apply] at hsq'
      dsimp [c] at hsq'
      norm_num at hsq' ⊢
      nlinarith [sq_nonneg z.im]
    nlinarith [sq_nonneg (z.re - 1 / 2)]
  have hp_diff : DifferentiableOn ℂ p U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.cpow_const differentiableAt_id
    have hzre : 0 < z.re := by
      have hzdist : ‖z - c‖ < 1 / 2 := by simpa [U, mem_ball, Complex.dist_eq] using hz
      have hzrele : |z.re - 1 / 2| < 1 / 2 :=
        lt_of_le_of_lt (by simpa [c] using Complex.abs_re_le_norm (z - c)) hzdist
      have : -(1 / 2 : ℝ) < z.re - 1 / 2 :=
        (abs_lt.mp hzrele).1
      linarith
    exact (Complex.mem_slitPlane_iff_not_le_zero.mpr (by
      rw [Complex.nonpos_iff]
      intro h
      exact (not_lt_of_ge h.1) hzre))
  have hp_cont : ContinuousOn p (closure U) := by
    intro z hz
    have hzre := hmem_re_nonneg z hz
    apply ContinuousAt.continuousWithinAt
    exact Complex.continuousAt_cpow_const_of_re_pos (Or.inl hzre) (lt_of_lt_of_le zero_lt_one hn)
  have hp_dc : DiffContOnCl ℂ p U := ⟨hp_diff, hp_cont⟩
  have hp_diff_one : DifferentiableAt ℂ p 1 := by
    apply DifferentiableAt.cpow_const differentiableAt_id
    exact Complex.one_mem_slitPlane
  have h1not : (1 : ℂ) ∉ U := by
    intro h
    have hlt : ‖(1 : ℂ) - c‖ < 1 / 2 := by simpa [U, mem_ball, Complex.dist_eq] using h
    have heq : (1 : ℂ) - c = (1 / 2 : ℝ) := by norm_num [c]
    rw [heq] at hlt
    norm_num [Complex.norm_def, Complex.normSq_apply] at hlt
  have hf_diff : DifferentiableOn ℂ f U := by
    simpa [f] using (differentiableOn_dslope_of_notMem h1not).2 hp_diff
  have hf_cont : ContinuousOn f (closure U) := by
    intro z hz
    by_cases hz1 : z = 1
    · subst z
      exact (continuousAt_dslope_same.2 hp_diff_one).continuousWithinAt
    · change ContinuousWithinAt (dslope p 1) (closure U) z
      exact (continuousWithinAt_dslope_of_ne hz1).2 (hp_cont z hz)
  have hf_dc : DiffContOnCl ℂ f U := ⟨hf_diff, hf_cont⟩
  have hf_ne : ∀ z ∈ closure U, f z ≠ 0 := by
    intro z hz
    by_cases hz1 : z = 1
    · subst z
      simp [f, p, dslope_same, Complex.deriv_cpow_const,
        (lt_of_lt_of_le zero_lt_one hn).ne']
    · change dslope p 1 z ≠ 0
      rw [dslope_of_ne p hz1]
      rw [slope_def_field]
      apply div_ne_zero
      · intro heq
        have hpow : p z = 1 := by simpa [p] using sub_eq_zero.mp heq
        have hzre := hmem_re_nonneg z hz
        have hznorm_le : ‖z‖ ≤ 1 := by
          rw [hclosure] at hz
          calc
            ‖z‖ = dist z 0 := (dist_zero_right z).symm
            _ ≤ dist z c + dist c 0 := dist_triangle _ _ _
            _ ≤ 1 / 2 + 1 / 2 := add_le_add hz (by norm_num [c, Complex.dist_eq])
            _ = 1 := by norm_num
        have hnormpow : ‖p z‖ = ‖z‖ ^ n := by simp [p, Complex.norm_cpow_real]
        have hnormeq : ‖z‖ ^ n = 1 := by simpa [p] using congrArg norm hpow
        have hznorm : ‖z‖ = 1 := by
          by_contra hne
          have hzlt : ‖z‖ < 1 := lt_of_le_of_ne hznorm_le hne
          have := Real.rpow_lt_one (norm_nonneg z) hzlt (lt_of_lt_of_le zero_lt_one hn)
          nlinarith
        have hzreone : z.re = 1 := by
          have hzmem : ‖z - c‖ ≤ 1 / 2 := by
            rw [hclosure, mem_closedBall, Complex.dist_eq] at hz
            exact hz
          have hzsq : ‖z - c‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) hhalf.le).2 hzmem
          rw [Complex.sq_norm, Complex.normSq_sub] at hzsq
          have hsqnorm : Complex.normSq z = 1 := by
            rw [Complex.normSq_eq_norm_sq, hznorm]
            norm_num
          rw [hsqnorm] at hzsq
          simp [c] at hzsq
          have hzrele : z.re ≤ ‖z‖ := Complex.re_le_norm z
          rw [hznorm] at hzrele
          linarith
        have hzimzero : z.im = 0 := by
          have hs := Complex.sq_norm_sub_sq_re z
          rw [hznorm, hzreone] at hs
          nlinarith
        exact hz1 (Complex.ext hzreone (by simpa using hzimzero))
      · exact sub_ne_zero.mpr hz1
  have hfinv_dc : DiffContOnCl ℂ f⁻¹ U := hf_dc.inv hf_ne
  have hboundary_both : ∀ z ∈ frontier U,
      ‖z - 1‖ ≤ ‖p z - 1‖ ∧
        (1 < n → z ≠ 0 → z ≠ 1 → ‖z - 1‖ < ‖p z - 1‖) := by
    intro z hz
    have hzsphere : z ∈ sphere c (1 / 2) := by
      change z ∈ frontier (ball c (1 / 2)) at hz
      rw [frontier_ball c (by norm_num)] at hz
      exact hz
    have hzdist : ‖z - c‖ = 1 / 2 := by
      simpa [mem_sphere, Complex.dist_eq] using hzsphere
    have hznorm_sq : ‖z‖ ^ 2 = z.re := by
      have hzdist_sq : ‖z - c‖ ^ 2 = (1 / 2 : ℝ) ^ 2 :=
        congrArg (fun x : ℝ => x ^ 2) hzdist
      rw [Complex.sq_norm, Complex.normSq_apply] at hzdist_sq ⊢
      dsimp [c] at hzdist_sq
      norm_num at hzdist_sq ⊢
      nlinarith
    by_cases hz0 : z = 0
    · subst z
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn).ne'
      constructor
      · change ‖(0 : ℂ) - 1‖ ≤ ‖(0 : ℂ) ^ (n : ℂ) - 1‖
        rw [Complex.zero_cpow hn0]
      · simp
    by_cases hz1 : z = 1
    · subst z
      constructor
      · simp [p]
      · simp
    have hzre : 0 < z.re := by
      have hzre_nonneg := hmem_re_nonneg z (frontier_subset_closure hz)
      by_contra h
      have hre0 : z.re = 0 := le_antisymm (le_of_not_gt h) hzre_nonneg
      have him0 : z.im = 0 := by
        have hs := Complex.sq_norm_sub_sq_re z
        rw [hznorm_sq, hre0] at hs
        nlinarith
      exact hz0 (Complex.ext hre0 him0)
    have harg : |z.arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hzre)
    have hnorm_eq_cos : ‖z‖ = Real.cos |z.arg| := by
      rw [Real.cos_abs, Complex.cos_arg hz0]
      field_simp
      nlinarith [hznorm_sq]
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnorm_lt_one : ‖z‖ < 1 := by
      rw [hnorm_eq_cos]
      have hargne : |z.arg| ≠ 0 := abs_ne_zero.mpr fun ha => hz1 (Complex.ext (by
          have hc := Complex.norm_mul_cos_arg z
          rw [ha, Real.cos_zero, mul_one] at hc
          have hzre_eq : z.re = 1 := by
            have hs : ‖z‖ * ‖z‖ = z.re := by simpa [pow_two] using hznorm_sq
            nlinarith [hnorm_pos]
          exact hzre_eq.trans Complex.one_re.symm) (by
          have hs := Complex.norm_mul_sin_arg z
          rw [ha, Real.sin_zero, mul_zero] at hs
          simpa using hs.symm))
      have hcosne : Real.cos |z.arg| ≠ 1 := by
        intro hc
        have hlo : -(2 * Real.pi) < |z.arg| := by
          nlinarith [Real.pi_pos, abs_nonneg z.arg]
        have hhi : |z.arg| < 2 * Real.pi := by nlinarith [Real.pi_pos]
        have hzero := (Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).mp hc
        exact hargne hzero
      exact lt_of_le_of_ne (Real.cos_le_one _) hcosne
    have hnpos : 0 < n := lt_of_lt_of_le zero_lt_one hn
    have hpowpos : 0 < ‖z‖ ^ n := Real.rpow_pos_of_pos hnorm_pos n
    have hp_re : (p z).re = ‖z‖ ^ n * Real.cos (z.arg * n) := by
      change (z ^ (n : ℂ)).re = _
      exact Complex.cpow_ofReal_re z n
    by_cases hsmall : n * |z.arg| ≤ 2 * Real.pi - |z.arg|
    · have hcoscomp : Real.cos (z.arg * n) ≤ Real.cos |z.arg| := by
        rw [← Real.cos_abs]
        have habsmul : |z.arg * n| = |z.arg| * n := by
          rw [abs_mul, abs_of_pos hnpos]
        by_cases hnp : |z.arg * n| ≤ Real.pi
        · exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hnp (by
            rw [habsmul]
            simpa using mul_le_mul_of_nonneg_left hn (abs_nonneg z.arg))
        · have hlow : Real.pi ≤ n * |z.arg| := by
            rw [mul_comm]
            exact habsmul ▸ le_of_not_ge hnp
          rw [← Real.cos_two_pi_sub]
          apply Real.cos_le_cos_of_nonneg_of_le_pi
          · exact abs_nonneg _
          · rw [habsmul]
            nlinarith
          · rw [habsmul]
            nlinarith [abs_nonneg z.arg]
      have hpowle : ‖z‖ ^ n ≤ ‖z‖ :=
        Real.rpow_le_self_of_le_one (norm_nonneg z) hnorm_lt_one.le hn
      have hweak : ‖z - 1‖ ≤ ‖p z - 1‖ := by
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [Complex.sq_norm, Complex.normSq_sub, Complex.sq_norm, Complex.normSq_sub]
        have hpnorm : Complex.normSq (p z) = (‖z‖ ^ n) ^ 2 := by
          rw [Complex.normSq_eq_norm_sq, Complex.norm_cpow_real]
        have hre_p : (p z * starRingEnd ℂ 1).re = (p z).re := by simp
        have hre_z : (z * starRingEnd ℂ 1).re = z.re := by simp
        rw [hpnorm, hre_p, hre_z, hp_re, Complex.normSq_eq_norm_sq, hznorm_sq]
        rw [← hnorm_eq_cos] at hcoscomp
        have hmul : ‖z‖ ^ n * Real.cos (z.arg * n) ≤ ‖z‖ ^ n * ‖z‖ :=
          mul_le_mul_of_nonneg_left hcoscomp hpowpos.le
        nlinarith [sq_nonneg (‖z‖ - ‖z‖ ^ n)]
      refine ⟨hweak, fun hn1 _ _ => ?_⟩
      have hpowlt : ‖z‖ ^ n < ‖z‖ :=
        Real.rpow_lt_self_of_lt_one hnorm_pos hnorm_lt_one hn1
      by_contra hnot
      have heqnorm : ‖z - 1‖ = ‖p z - 1‖ :=
        le_antisymm hweak (le_of_not_gt hnot)
      have heqsq := congrArg (fun t : ℝ => t ^ 2) heqnorm
      change ‖z - 1‖ ^ 2 = ‖p z - 1‖ ^ 2 at heqsq
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.sq_norm, Complex.normSq_sub] at heqsq
      have hpnorm : Complex.normSq (p z) = (‖z‖ ^ n) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, Complex.norm_cpow_real]
      have hre_p : (p z * starRingEnd ℂ 1).re = (p z).re := by simp
      have hre_z : (z * starRingEnd ℂ 1).re = z.re := by simp
      rw [hpnorm, hre_p, hre_z, Complex.normSq_eq_norm_sq, hznorm_sq] at heqsq
      rw [hp_re] at heqsq
      rw [← hnorm_eq_cos] at hcoscomp
      have hmul : ‖z‖ ^ n * Real.cos (z.arg * n) ≤ ‖z‖ ^ n * ‖z‖ :=
        mul_le_mul_of_nonneg_left hcoscomp hpowpos.le
      nlinarith [sq_nonneg (‖z‖ - ‖z‖ ^ n)]
    · have hlarge : 2 * Real.pi / (n + 1) < |z.arg| := by
        have hn1pos : 0 < n + 1 := by linarith
        rw [div_lt_iff₀ hn1pos]
        nlinarith
      have hn3 : 3 < n := by
        have hn1pos : 0 < n + 1 := by linarith
        have hmul := (div_lt_iff₀ hn1pos).mp hlarge
        have hargupper := harg
        nlinarith [Real.pi_pos]
      have hlemma : Real.cos |z.arg| ^ n < 1 - Real.sin |z.arg| := by
        let x := |z.arg|
        let s := Real.sin x
        have hx0 : 0 < x := by
          dsimp [x]
          exact abs_pos.mpr fun ha => hz1 (Complex.ext (by
            have hc := Complex.norm_mul_cos_arg z
            rw [ha, Real.cos_zero, mul_one] at hc
            have hs : ‖z‖ * ‖z‖ = z.re := by simpa [pow_two] using hznorm_sq
            nlinarith [hnorm_pos]) (by
            have hs := Complex.norm_mul_sin_arg z
            rw [ha, Real.sin_zero, mul_zero] at hs
            simpa using hs.symm))
        have hxp : x < Real.pi / 2 := by simpa [x] using harg
        have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
        have hs1 : s < 1 := by
          rw [← Real.sin_pi_div_two]
          exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hxp
        have hsinlower : 2 / Real.pi * x < s := Real.mul_lt_sin hx0 hxp
        have hnminus : 0 < n - 1 := by linarith
        have hsinbound : 2 / (n - 1) < s := by
          have hn1pos : 0 < n + 1 := by linarith
          have hmul := (div_lt_iff₀ hn1pos).mp hlarge
          have hlin : 4 / (n + 1) < s := by
            calc
              4 / (n + 1) = 2 / Real.pi * (2 * Real.pi / (n + 1)) := by
                field_simp
                ring
              _ < 2 / Real.pi * x :=
                mul_lt_mul_of_pos_left hlarge (div_pos (by norm_num) Real.pi_pos)
              _ < s := hsinlower
          have : 2 / (n - 1) < 4 / (n + 1) := by
            rw [div_lt_div_iff₀ hnminus (by linarith)]
            nlinarith
          linarith
        have hkey : n * Real.log (Real.cos x) < Real.log (1 - s) := by
          have hcospos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by
            linarith [Real.pi_pos], hxp⟩
          have hone_s_pos : 0 < 1 - s := by linarith
          have hcos_sq : Real.cos x ^ 2 = 1 - s ^ 2 := by
            dsimp [s]
            nlinarith [Real.sin_sq_add_cos_sq x]
          have hratio_pos : 0 < (1 + s) / (1 - s) := div_pos (by linarith) hone_s_pos
          have hlogratio := Real.log_lt_sub_one_of_pos hratio_pos (by
            intro heq
            have := (div_eq_one_iff_eq hone_s_pos.ne').mp heq
            linarith)
          rw [div_sub_one hone_s_pos.ne'] at hlogratio
          have hlog_ratio_eq : Real.log ((1 + s) / (1 - s)) =
              Real.log (1 + s) - Real.log (1 - s) :=
            Real.log_div (by linarith) (by linarith)
          rw [hlog_ratio_eq] at hlogratio
          have hsumlog : Real.log (1 - s ^ 2) = Real.log (1 - s) + Real.log (1 + s) := by
            rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring,
              Real.log_mul (by linarith) (by linarith)]
          have hco : Real.log (Real.cos x) = Real.log (1 - s ^ 2) / 2 := by
            have hlogpow := Real.log_pow (Real.cos x) 2
            change Real.log (Real.cos x ^ 2) = (2 : ℝ) * Real.log (Real.cos x) at hlogpow
            rw [hcos_sq] at hlogpow
            linarith
          rw [hco, hsumlog]
          have hmul := (div_lt_iff₀ hnminus).mp hsinbound
          have hlogstep : Real.log (1 + s) - Real.log (1 - s) <
              2 * s / (1 - s) := by
            convert hlogratio using 1
            ring
          have hlogsneg : Real.log (1 - s) < 0 := Real.log_neg hone_s_pos (by linarith)
          have hdenpos : 0 < 1 - s := by linarith
          have hmulineq := (lt_div_iff₀ hdenpos).mp hlogstep
          have hseries : n / 2 * Real.log (1 - s ^ 2) < Real.log (1 - s) := by
            have habs : |s| < 1 := by rwa [abs_of_pos hs0]
            let a : ℕ → ℝ := fun m => s ^ (m + 1) / (m + 1)
            have ha : HasSum a (-Real.log (1 - s)) := Real.hasSum_pow_div_log_of_abs_lt_one habs
            have hs2 : |s^2| < 1 := by rw [abs_of_nonneg (sq_nonneg s)]; nlinarith
            have haeven : HasSum (fun k => a (2*k+1)) (-Real.log (1 - s^2) / 2) := by
              have he2 := Real.hasSum_pow_div_log_of_abs_lt_one hs2
              have hh := he2.mul_left (1/2)
              convert hh using 1
              · ext k
                dsimp [a]
                push_cast
                rw [show 2 * (k:ℕ) + 1 + 1 = 2 * (k+1) by omega, pow_mul]
                field_simp
                ring
              · ring
            have haodd : HasSum (fun k => a (2*k))
                (-Real.log (1-s) + Real.log (1-s^2)/2) := by
              have hsumae : Summable (fun k => a (2*k)) :=
                ha.summable.comp_injective (fun _ _ h => by omega)
              have h := HasSum.even_add_odd hsumae.hasSum haeven
              have heq : (∑' k, a (2*k)) + (-Real.log (1-s^2)/2) = -Real.log (1-s) :=
                (ha.unique h).symm
              convert hsumae.hasSum using 1
              linarith
            have hA := haeven.mul_left (n-1)
            have hB := haodd
            have hdif := hA.sub hB
            have hterms : ∀ k : ℕ, 0 < (n - 1) * a (2*k+1) - a (2*k) := by
              intro k
              dsimp [a]
              push_cast
              have hpow : 0 < s ^ (2*k+1) := pow_pos hs0 _
              have hnpos : 0 < n-1 := by linarith
              have hk : 0 < (2*(k:ℝ)+1) := by positivity
              have hrat : (2 * (k:ℝ)+2) / ((n-1)*(2*k+1)) < s := by
                have hfrac : (2*(k:ℝ)+2)/(2*k+1) ≤ 2 := by
                  rw [div_le_iff₀ hk]
                  nlinarith
                calc
                  _ = ((2*k+2)/(2*k+1))/(n-1) := by field_simp
                  _ ≤ 2/(n-1) := div_le_div_of_nonneg_right hfrac hnpos.le
                  _ < s := hsinbound
              have hrat' : 2 * (k:ℝ)+2 < s * ((n-1)*(2*k+1)) :=
                (div_lt_iff₀ (mul_pos hnpos hk)).mp hrat
              rw [show s ^ (2 * k + 1 + 1) = s^(2*k+1)*s by rw [pow_succ]]
              field_simp
              have hbracket : 0 < (n - 1) * s * (2 * (k:ℝ) + 1) - (2*k+2) := by
                nlinarith [hrat']
              convert mul_pos hpow hbracket using 1 <;> ring
            have hp := lt_hasSum hdif 0 (fun j hj => (hterms j).le) 1 (by norm_num) (hterms 1)
            dsimp [a] at hp
            norm_num at hp
            have ht0 := hterms 0
            dsimp [a] at ht0
            norm_num at ht0
            have hsumpos0 := lt_hasSum hdif 0 (fun j hj => (hterms j).le) 1 (by norm_num) (hterms 1)
            have hzero := hterms 0
            dsimp [a] at hsumpos0 hzero
            norm_num at hsumpos0 hzero
            ring_nf at hsumpos0 ⊢
            nlinarith
          rw [hsumlog] at hseries
          ring_nf at hseries ⊢
          exact hseries
        dsimp [x, s] at hkey
        have hcospos : 0 < Real.cos |z.arg| := Real.cos_pos_of_mem_Ioo ⟨by
          nlinarith [Real.pi_pos, abs_nonneg z.arg], harg⟩
        have honepos : 0 < 1 - Real.sin |z.arg| := by
          dsimp [s, x] at hs1
          linarith
        apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hcospos n) honepos).mp
        rw [Real.log_rpow hcospos]
        exact hkey
      have hpre_lt : (p z).re < 1 - Real.sin |z.arg| := by
        rw [hp_re]
        calc
          ‖z‖ ^ n * Real.cos (z.arg * n) ≤ ‖z‖ ^ n :=
            mul_le_of_le_one_right hpowpos.le (Real.cos_le_one _)
          _ = Real.cos |z.arg| ^ n := by rw [hnorm_eq_cos]
          _ < 1 - Real.sin |z.arg| := hlemma
      have hsin_nonneg : 0 ≤ Real.sin |z.arg| :=
        Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [Real.pi_pos, harg])
      have hboundary_radius : ‖z - 1‖ = Real.sin |z.arg| := by
        apply (sq_eq_sq₀ (norm_nonneg _) hsin_nonneg).mp
        rw [Complex.sq_norm, Complex.normSq_sub]
        have hre_z : (z * starRingEnd ℂ 1).re = z.re := by simp
        rw [hre_z, Complex.normSq_eq_norm_sq, hznorm_sq]
        simp only [Complex.normSq_one]
        rw [Real.sin_sq]
        rw [← hnorm_eq_cos]
        have hs : ‖z‖ * ‖z‖ = z.re := by simpa [pow_two] using hznorm_sq
        linarith
      rw [hboundary_radius]
      have habs : |(p z - 1).re| = 1 - (p z).re := by
        rw [Complex.sub_re, Complex.one_re]
        have hpone : (p z).re - 1 ≤ 0 := by nlinarith [hsin_nonneg]
        rw [abs_of_nonpos hpone]
        ring
      have hstrict : ‖z - 1‖ < ‖p z - 1‖ := by
        rw [hboundary_radius]
        exact calc
          Real.sin |z.arg| < 1 - (p z).re := by linarith
          _ = |(p z - 1).re| := habs.symm
          _ ≤ ‖p z - 1‖ := Complex.abs_re_le_norm _
      rw [← hboundary_radius]
      exact ⟨hstrict.le, fun _ _ _ => hstrict⟩
  have hboundary_main : ∀ z ∈ frontier U, ‖z - 1‖ ≤ ‖p z - 1‖ :=
    fun z hz => (hboundary_both z hz).1
  have hboundary_strict : 1 < n → ∀ z ∈ frontier U, z ≠ 0 → z ≠ 1 →
      ‖z - 1‖ < ‖p z - 1‖ := by
    intro hn1 z hz hz0 hz1
    exact (hboundary_both z hz).2 hn1 hz0 hz1
  have hboundary : ∀ z ∈ frontier U, ‖f⁻¹ z‖ ≤ 1 := by
    intro z hz
    by_cases hz1 : z = 1
    · subst z
      change ‖(dslope p 1 1)⁻¹‖ ≤ 1
      rw [dslope_same]
      rw [show deriv p 1 = n by simp [p, Complex.deriv_cpow_const,
        Complex.one_mem_slitPlane]]
      rw [norm_inv]
      have hnormn : ‖(n : ℂ)‖ = n := by simpa using Complex.norm_of_nonneg (by linarith : 0 ≤ n)
      rw [hnormn]
      exact (inv_le_one₀ (by linarith)).2 hn
    · change ‖(dslope p 1 z)⁻¹‖ ≤ 1
      rw [dslope_of_ne p hz1, slope_def_field, norm_inv]
      rw [inv_le_one₀ (norm_pos_iff.mpr (by
        have hpne := hf_ne z (frontier_subset_closure hz)
        change dslope p 1 z ≠ 0 at hpne
        simpa [dslope_of_ne p hz1, slope_def_field] using hpne))]
      rw [norm_div]
      have hden : ‖p z - p 1‖ = ‖p z - 1‖ := by simp [p]
      rw [hden]
      exact (one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hz1))).2
        (hboundary_main z hz)
  have hf_inv_le : ∀ z ∈ closure U, ‖f⁻¹ z‖ ≤ 1 := by
    intro z hz
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hfinv_dc
      hboundary hz
  have hmain : ∀ z : ℂ, z ∈ closure U → ‖z - 1‖ ≤ ‖p z - 1‖ := by
    intro z hz
    by_cases hz1 : z = 1
    · subst z
      simp [p]
    · have hfactor := sub_smul_dslope p 1 z
      have hfle : ‖(f z)⁻¹‖ ≤ 1 := hf_inv_le z hz
      change ‖(dslope p 1 z)⁻¹‖ ≤ 1 at hfle
      rw [norm_inv, dslope_of_ne p hz1, slope_def_field, norm_div,
        inv_div] at hfle
      have hnum : ‖p z - p 1‖ = ‖p z - 1‖ := by simp [p]
      rw [hnum] at hfle
      exact (div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr (by
        intro heq
        have : p z = 1 := by simpa [p] using heq
        exact hf_ne z hz (by
          change dslope p 1 z = 0
          rw [dslope_of_ne p hz1, slope_def_field]
          simp [this, p]))))).mp hfle
  have hinterior_strict : 1 < n → ∀ z ∈ U, z ≠ 0 → z ≠ 1 →
      ‖z - 1‖ < ‖p z - 1‖ := by
    intro hn1 z hz hz0 hz1
    have hzcl : z ∈ closure U := subset_closure hz
    have hpne : p z - 1 ≠ 0 := by
      intro heq
      have hle := hmain z hzcl
      rw [heq, norm_zero] at hle
      have : z = 1 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
      exact hz1 this
    have hgle : ‖(f z)⁻¹‖ ≤ 1 := hf_inv_le z hzcl
    have hgnorm : ‖(f z)⁻¹‖ = ‖z - 1‖ / ‖p z - 1‖ := by
      change ‖(dslope p 1 z)⁻¹‖ = _
      rw [dslope_of_ne p hz1, slope_def_field, norm_inv, norm_div, inv_div]
      simp [p]
    by_contra hnot
    have heqnorm : ‖z - 1‖ = ‖p z - 1‖ :=
      le_antisymm (hmain z hzcl) (le_of_not_gt hnot)
    have hgz : ‖(f z)⁻¹‖ = 1 := by
      rw [hgnorm, heqnorm, div_self (norm_ne_zero_iff.mpr hpne)]
    have hm : IsMaxOn (norm ∘ f⁻¹) U z := by
      intro w hw
      change ‖(f w)⁻¹‖ ≤ ‖(f z)⁻¹‖
      rw [hgz]
      exact hf_inv_le w (subset_closure hw)
    have hconst := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
      (convex_ball c (1 / 2)).isPreconnected isOpen_ball hfinv_dc hz hm
    have h1cl : (1 : ℂ) ∈ closure U := by
      rw [hclosure, mem_closedBall, Complex.dist_eq]
      have heq : (1 : ℂ) - c = (1 / 2 : ℝ) := by norm_num [c]
      rw [heq]
      norm_num [Complex.norm_def, Complex.normSq_apply]
    have hconst1 := hconst h1cl
    have hderiv : deriv p 1 = (n : ℂ) := by
      simp [p, Complex.deriv_cpow_const, Complex.one_mem_slitPlane]
    have hnormn : ‖(n : ℂ)‖ = n := by
      simpa using Complex.norm_of_nonneg (by linarith : 0 ≤ n)
    have hgone : ‖(f 1)⁻¹‖ < 1 := by
      change ‖(dslope p 1 1)⁻¹‖ < 1
      rw [dslope_same, hderiv, norm_inv, hnormn]
      exact inv_lt_one_of_one_lt₀ hn1
    have : ‖(f 1)⁻¹‖ = 1 := by
      change ‖f⁻¹ 1‖ = 1
      rw [hconst1, Function.const_apply]
      exact hgz
    linarith
  constructor
  · intro z hz
    apply hmain z
    rw [hclosure, mem_closedBall, Complex.dist_eq]
    simpa [c] using hz
  · intro hn1 z hz hz0 hz1
    by_cases hi : ‖z - (1 / 2 : ℂ)‖ < 1 / 2
    · apply hinterior_strict hn1 z
      · simpa [U, c, mem_ball, Complex.dist_eq] using hi
      · exact hz0
      · exact hz1
    · apply hboundary_strict hn1 z
      · change z ∈ frontier (ball c (1 / 2))
        rw [frontier_ball c (by norm_num), mem_sphere, Complex.dist_eq]
        exact le_antisymm hz (le_of_not_gt hi)
      · exact hz0
      · exact hz1

end Complex
