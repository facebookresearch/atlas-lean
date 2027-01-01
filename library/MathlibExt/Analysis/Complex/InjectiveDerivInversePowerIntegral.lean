/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import MathlibExt.Analysis.Complex.CircleMeanSquare
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.LogOnBall
import MathlibExt.Analysis.Complex.SchwarzianAreaBound

/-!
# Area integrals of negative powers of the derivative of an injective function

For every holomorphic injective function `f` on the open unit disc, the area integral of
`|f'| ^ (-36 / 25)` over the disc is finite.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology Real
open scoped ENNReal ComplexConjugate
open MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted (taylorCoeff)
open MathlibExt.Analysis.Ramanujan.Chudnovsky (schwarzian schwarzian_comp_const_mul)

namespace MathlibExt.Analysis.Complex.InjectiveDerivInversePowerIntegral

open CircleMeanSquare SchwarzianAreaBound

private theorem one_sub_sq_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < 1 - r ^ 2 := by
  nlinarith [hr.1, hr.2]

private theorem one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  rw [mem_ball_zero_iff] at hz
  nlinarith [norm_nonneg z]

/-! ### The inverse square root of the derivative -/

/-- A holomorphic function `g` with `g² f' = 1`. It satisfies `g'' = -S g / 2`, where `S` is the
Schwarzian derivative of `f`. -/
private theorem exists_inv_sqrt_deriv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, g z ^ 2 * deriv f z = 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, deriv (deriv g) z = -(1 / 2) * schwarzian f z * g z := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hv0 : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz =>
    Complex.deriv_ne_zero_of_injOn isOpen_ball hf hinj hz
  have hd1 := hf.deriv isOpen_ball
  have hd2 := hd1.deriv isOpen_ball
  obtain ⟨L, hL, -, hexp⟩ := exists_log_of_ne_zero_on_ball 0 1 (deriv f) hd1 hv0
    (Complex.log (deriv f 0)) (Complex.exp_log (hv0 0 h0)) h0
  set g : ℂ → ℂ := fun z => Complex.exp (-(L z) / 2) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := (hL.neg.div_const 2).cexp
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, g z ^ 2 * deriv f z = 1 := by
    intro z hz
    rw [← hexp z hz, hg, ← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_ofNat,
      show 2 * (-L z / 2) + L z = 0 by ring, Complex.exp_zero]
  have hg0 : ∀ z, g z ≠ 0 := fun z => Complex.exp_ne_zero _
  have D : ∀ {k : ℂ → ℂ}, DifferentiableOn ℂ k (ball 0 1) → ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt k (deriv k z) z := fun hk z hz =>
    (hk.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hg1 : ∀ z ∈ ball (0 : ℂ) 1,
      deriv g z = -(1 / 2) * (deriv (deriv f) z / deriv f z) * g z := by
    intro z hz
    have h2 : (fun z => g z ^ 2) * deriv f =ᶠ[𝓝 z] fun _ => 1 :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hsq
    have h3 := (((D hgd z hz).pow 2).mul (D hd1 z hz)).unique
      (h2.symm.hasDerivAt_iff.mp (hasDerivAt_const z 1))
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply] at h3
    have h4 : g z * (2 * deriv f z * deriv g z + deriv (deriv f) z * g z) = 0 := by
      linear_combination h3
    have hv := hv0 z hz
    field_simp
    linear_combination (mul_eq_zero.mp h4).resolve_left (hg0 z)
  refine ⟨g, hgd, hsq, fun z hz => ?_⟩
  have h1 : deriv g =ᶠ[𝓝 z] fun z => -(1 / 2) * (deriv (deriv f) z / deriv f z) * g z :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hg1
  have h3 : HasDerivAt (fun z => -(1 / 2) * (deriv (deriv f) z / deriv f z) * g z) _ z :=
    (((D hd2 z hz).div (D hd1 z hz) (hv0 z hz)).const_mul (-(1 / 2))).mul (D hgd z hz)
  have hv := hv0 z hz
  rw [h1.deriv_eq, h3.deriv, hg1 z hz, schwarzian]
  simp only [Pi.div_apply]
  field_simp
  ring

/-! ### Growth of solutions of `g'' = q g` with `(1 - |z|²)² |q| ≤ 3` -/

section Growth

open scoped RealInnerProductSpace

/-- If `u' = v`, `v' = k`, `P = (1 - r²) v + r u` and `(1 - r²)² |k| ≤ 3 |u|`, then the derivative
of `(|P|² + 4 |u|²) (1 - r) / (1 + r)³` is nonpositive. -/
private theorem energy_inequality {P u v k : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hP : P = (1 - r ^ 2) • v + r • u) (hk : (1 - r ^ 2) ^ 2 * ‖k‖ ≤ 3 * ‖u‖) :
    (2 * ⟪P, (1 - r ^ 2) • k + u - r • v⟫ + 4 * (2 * ⟪u, v⟫)) * ((1 - r) / (1 + r) ^ 3) +
      (‖P‖ ^ 2 + 4 * ‖u‖ ^ 2) * ((2 * r - 4) / (1 + r) ^ 4) ≤ 0 := by
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  have hv : (1 - r ^ 2) • v = P - r • u := by rw [hP, add_sub_cancel_right]
  have h2 : (1 - r ^ 2) * ⟪P, (1 - r ^ 2) • k + u - r • v⟫ =
      ⟪P, (1 - r ^ 2) ^ 2 • k⟫ + ⟪P, u⟫ - r * ‖P‖ ^ 2 := by
    have h3 : (1 - r ^ 2) • ((1 - r ^ 2) • k + u - r • v) =
        (1 - r ^ 2) ^ 2 • k + u - r • P := by
      have h4 : (1 - r ^ 2) • (r • v) = r • (P - r • u) := by rw [smul_comm, hv]
      rw [smul_sub, smul_add, h4, smul_smul]
      module
    rw [← real_inner_smul_right, h3, inner_sub_right, inner_add_right,
      real_inner_smul_right P P r, real_inner_self_eq_norm_sq]
  have h3 : (1 - r ^ 2) * ⟪u, v⟫ = ⟪P, u⟫ - r * ‖u‖ ^ 2 := by
    rw [← real_inner_smul_right, hv, inner_sub_right, real_inner_smul_right u u r,
      real_inner_self_eq_norm_sq, real_inner_comm]
  have h4 : ⟪P, (1 - r ^ 2) ^ 2 • k⟫ ≤ ‖P‖ * (3 * ‖u‖) := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_smul, norm_of_nonneg (by positivity)]
    gcongr
  have h5 : ⟪P, u⟫ ≤ ‖P‖ * ‖u‖ := real_inner_le_norm _ _
  have h6 : (1 - r ^ 2) * (2 * ⟪P, (1 - r ^ 2) • k + u - r • v⟫ + 4 * (2 * ⟪u, v⟫)) ≤
      (4 - 2 * r) * (‖P‖ ^ 2 + 4 * ‖u‖ ^ 2) := by
    nlinarith [sq_nonneg (‖P‖ - 2 * ‖u‖)]
  have h7 : (2 * ⟪P, (1 - r ^ 2) • k + u - r • v⟫ + 4 * (2 * ⟪u, v⟫)) * ((1 - r) / (1 + r) ^ 3) +
      (‖P‖ ^ 2 + 4 * ‖u‖ ^ 2) * ((2 * r - 4) / (1 + r) ^ 4) =
      ((1 - r ^ 2) * (2 * ⟪P, (1 - r ^ 2) • k + u - r • v⟫ + 4 * (2 * ⟪u, v⟫)) -
        (4 - 2 * r) * (‖P‖ ^ 2 + 4 * ‖u‖ ^ 2)) / (1 + r) ^ 4 := by
    have h8 : 1 + r ≠ 0 := by linarith
    field_simp
    ring
  rw [h7]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- Growth of `u` on a real interval if `u' = v`, `v' = k` and `(1 - r²)² |k| ≤ 3 |u|`. -/
private theorem growth_ray {u v k : ℝ → ℂ} {r₀ : ℝ} (hr0 : 0 ≤ r₀) (hr1 : r₀ < 1)
    (hu : ∀ r ∈ Icc 0 r₀, HasDerivAt u (v r) r) (hv : ∀ r ∈ Icc 0 r₀, HasDerivAt v (k r) r)
    (hk : ∀ r ∈ Icc 0 r₀, (1 - r ^ 2) ^ 2 * ‖k r‖ ≤ 3 * ‖u r‖) :
    4 * ‖u r₀‖ ^ 2 * ((1 - r₀) / (1 + r₀) ^ 3) ≤ ‖v 0‖ ^ 2 + 4 * ‖u 0‖ ^ 2 := by
  set P : ℝ → ℂ := fun r => (1 - r ^ 2) • v r + r • u r with hP
  have hP' : ∀ r ∈ Icc 0 r₀, HasDerivAt P ((1 - r ^ 2) • k r + u r - r • v r) r := by
    intro r hr
    refine ((((hasDerivAt_pow 2 r).const_sub 1).smul (hv r hr)).add
      ((hasDerivAt_id r).smul (hu r hr))).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_smul]
    module
  have hω : ∀ r ∈ Icc 0 r₀, HasDerivAt (fun r : ℝ => (1 - r) / (1 + r) ^ 3)
      ((2 * r - 4) / (1 + r) ^ 4) r := by
    intro r hr
    have h0 : 1 + r ≠ 0 := by linarith [hr.1]
    refine (((hasDerivAt_id r).const_sub 1).div (((hasDerivAt_id r).const_add 1).pow 3)
      (pow_ne_zero 3 h0)).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply]
    field_simp
    ring
  have hΦ : ∀ r ∈ Icc 0 r₀, HasDerivAt
      (fun r => (‖P r‖ ^ 2 + 4 * ‖u r‖ ^ 2) * ((1 - r) / (1 + r) ^ 3)) _ r := fun r hr =>
    (((hP' r hr).norm_sq).add (((hu r hr).norm_sq).const_mul 4)).mul (hω r hr)
  have hanti : AntitoneOn (fun r => (‖P r‖ ^ 2 + 4 * ‖u r‖ ^ 2) * ((1 - r) / (1 + r) ^ 3))
      (Icc 0 r₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r₀)
      (fun r hr => (hΦ r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hΦ r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr => ?_
    have hr' := interior_subset hr
    rw [(hΦ r hr').deriv]
    exact energy_inequality hr'.1 (hr'.2.trans_lt hr1) rfl (hk r hr')
  have h1 : (‖P r₀‖ ^ 2 + 4 * ‖u r₀‖ ^ 2) * ((1 - r₀) / (1 + r₀) ^ 3) ≤
      (‖P 0‖ ^ 2 + 4 * ‖u 0‖ ^ 2) * ((1 - 0) / (1 + 0) ^ 3) :=
    hanti (left_mem_Icc.mpr hr0) (right_mem_Icc.mpr hr0) hr0
  have h2 : 0 ≤ ‖P r₀‖ ^ 2 * ((1 - r₀) / (1 + r₀) ^ 3) := by
    have : 0 ≤ 1 - r₀ := by linarith
    positivity
  have h3 : P 0 = v 0 := by simp [hP]
  rw [h3] at h1
  linarith

/-- A solution of `g'' = q g` on the disc with `(1 - |z|²)² |q| ≤ 3` has `|g|² (1 - |z|)`
bounded. -/
private theorem exists_growth_bound {g q : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hode : ∀ z ∈ ball (0 : ℂ) 1, deriv (deriv g) z = q z * g z)
    (hq : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ 2 * ‖q z‖ ≤ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ^ 2 * (1 - ‖z‖) ≤ C := by
  have hg1 := hg.deriv isOpen_ball
  refine ⟨2 * (‖deriv g 0‖ ^ 2 + 4 * ‖g 0‖ ^ 2) + 1, by positivity, fun z hz => ?_⟩
  rw [mem_ball_zero_iff] at hz
  obtain ⟨e, hen, hze⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ (‖z‖ : ℂ) * e = z := by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨1, norm_one, by simp⟩
    · refine ⟨z / ‖z‖, ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz0)]
      · have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz0
        field_simp
  have hnorm : ∀ r ∈ Icc 0 ‖z‖, ‖(r : ℂ) * e‖ = r := by
    intro r hr
    rw [norm_mul, hen, mul_one, Complex.norm_real, norm_of_nonneg hr.1]
  have hmem : ∀ r ∈ Icc 0 ‖z‖, (r : ℂ) * e ∈ ball (0 : ℂ) 1 := by
    intro r hr
    rw [mem_ball_zero_iff, hnorm r hr]
    exact hr.2.trans_lt hz
  have hray : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (r : ℂ) * e) e r := by
    intro r
    simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const e
  have key := growth_ray (u := fun r => g (r * e)) (v := fun r => e * deriv g (r * e))
    (k := fun r => e * (e * (q (r * e) * g (r * e)))) (norm_nonneg z) hz ?_ ?_ ?_
  · simp only [hze, Complex.ofReal_zero, zero_mul, norm_mul, hen, one_mul] at key
    have h2 : (1 + ‖z‖) ^ 3 ≤ 8 := by
      calc (1 + ‖z‖) ^ 3 ≤ (1 + 1) ^ 3 := by gcongr
        _ = 8 := by norm_num
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at key
    have h5 : (‖deriv g 0‖ ^ 2 + 4 * ‖g 0‖ ^ 2) * (1 + ‖z‖) ^ 3 ≤
        (‖deriv g 0‖ ^ 2 + 4 * ‖g 0‖ ^ 2) * 8 := by gcongr
    linarith
  · intro r hr
    have h1 := (hg.differentiableAt (isOpen_ball.mem_nhds (hmem r hr))).hasDerivAt
    simpa only [smul_eq_mul, Function.comp_def] using h1.scomp r (hray r)
  · intro r hr
    have h1 := (hg1.differentiableAt (isOpen_ball.mem_nhds (hmem r hr))).hasDerivAt
    have h2 := (h1.scomp r (hray r)).const_mul e
    rw [hode _ (hmem r hr)] at h2
    simpa only [smul_eq_mul, Function.comp_def] using h2
  · intro r hr
    have h1 := hq _ (hmem r hr)
    rw [hnorm r hr] at h1
    simp only [norm_mul, hen, one_mul, ← mul_assoc]
    gcongr

end Growth

/-! ### Radial weights -/

section Weights

variable {γ : ℝ}

/-- The radial weight `∫₀¹ 2 r²ⁿ⁺¹ (1 - r²)^γ dr`. -/
private noncomputable def W (γ : ℝ) (n : ℕ) : ℝ :=
  ∫ r in (0 : ℝ)..1, 2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ γ

private theorem hasDerivAt_one_sub_sq_rpow {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ => (1 - r ^ 2) ^ (γ + 1)) (-(2 * r * ((γ + 1) * (1 - r ^ 2) ^ γ))) r := by
  refine (((hasDerivAt_pow 2 r).const_sub 1).rpow_const (p := γ + 1)
    (Or.inl (one_sub_sq_pos hr).ne')).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, add_sub_cancel_right]
  ring

private theorem continuous_one_sub_sq_rpow (hγ : -1 < γ) :
    Continuous fun r : ℝ => (1 - r ^ 2) ^ (γ + 1) :=
  (by fun_prop : Continuous fun r : ℝ => 1 - r ^ 2).rpow_const fun _ => Or.inr (by linarith)

private theorem intervalIntegrable_weight (hγ : -1 < γ) (n : ℕ) :
    IntervalIntegrable (fun r : ℝ => 2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ γ) volume 0 1 := by
  have hIoo : Ioo (min (0 : ℝ) 1) (max 0 1) = Ioo 0 1 := by
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
  have hγ1 : 0 < γ + 1 := by linarith
  have h1 : IntervalIntegrable (fun r : ℝ => 2 * r * ((γ + 1) * (1 - r ^ 2) ^ γ)) volume 0 1 := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (continuous_one_sub_sq_rpow hγ).neg.continuousOn (fun r hr => ?_) fun r hr => ?_
    · rw [hIoo] at hr
      exact (hasDerivAt_one_sub_sq_rpow (γ := γ) hr).neg.congr_deriv (neg_neg _)
    · rw [hIoo] at hr
      have h2 := (one_sub_sq_pos hr).le
      have h3 := hr.1.le
      positivity
  have h4 : (fun r : ℝ => 2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ γ) =
      fun r => (γ + 1)⁻¹ * r ^ (2 * n) * (2 * r * ((γ + 1) * (1 - r ^ 2) ^ γ)) := by
    ext r
    field_simp
    ring
  rw [h4]
  exact h1.continuousOn_mul (by fun_prop)

private theorem W_pos (hγ : -1 < γ) (n : ℕ) : 0 < W γ n := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_weight hγ n) ?_ one_pos
  intro r hr
  have h1 := one_sub_sq_pos hr
  have h2 := hr.1
  positivity

private theorem ofReal_W (hγ : -1 < γ) (n : ℕ) :
    ENNReal.ofReal (W γ n) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ γ) := by
  rw [W, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_weight hγ n)
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
    have h1 := (one_sub_sq_pos hr).le
    have h2 := hr.1.le
    simp only [Pi.zero_apply]
    positivity

private theorem W_add_one (hγ : -1 < γ) (n : ℕ) : W (γ + 1) n = W γ n - W γ (n + 1) := by
  rw [W, W, W, ← intervalIntegral.integral_sub (intervalIntegrable_weight hγ n)
    (intervalIntegrable_weight hγ (n + 1))]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le zero_le_one] at hr
  have h1 : (0 : ℝ) ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rw [rpow_add_one' h1 (by linarith)]
  ring

private theorem succ_mul_W (hγ : -1 < γ) (n : ℕ) :
    (n + 1) * W (γ + 1) n = (γ + 1) * W γ (n + 1) := by
  have hF : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r : ℝ => r ^ (2 * n + 2) * (1 - r ^ 2) ^ (γ + 1))
      ((n + 1) * (2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ (γ + 1)) -
        (γ + 1) * (2 * r ^ (2 * (n + 1) + 1) * (1 - r ^ 2) ^ γ)) r := by
    intro r hr
    refine ((hasDerivAt_pow (2 * n + 2) r).mul (hasDerivAt_one_sub_sq_rpow hr)).congr_deriv ?_
    push_cast
    ring_nf
  have hi1 := (intervalIntegrable_weight (γ := γ + 1) (by linarith) n).const_mul (n + 1 : ℝ)
  have hi2 := (intervalIntegrable_weight hγ (n + 1)).const_mul (γ + 1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    ((continuous_pow (2 * n + 2)).mul (continuous_one_sub_sq_rpow hγ)).continuousOn hF
    (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have h0 : (0 : ℝ) ^ (γ + 1) = 0 := zero_rpow (by linarith)
  simp only [Pi.mul_apply, one_pow, sub_self, h0, mul_zero, zero_pow (Nat.succ_ne_zero _),
    zero_mul] at h
  rw [W, W]
  linarith

private theorem add_mul_W_succ (hγ : -1 < γ) (n : ℕ) :
    (n + γ + 2) * W γ (n + 1) = (n + 1) * W γ n := by
  have h1 := succ_mul_W hγ n
  rw [W_add_one hγ] at h1
  linarith

private theorem add_mul_W_add_one (hγ : -1 < γ) (n : ℕ) :
    (n + γ + 2) * W (γ + 1) n = (γ + 1) * W γ n := by
  have h1 := add_mul_W_succ hγ n
  rw [W_add_one hγ]
  linarith

private theorem W_antitone (hγ : -1 < γ) (n : ℕ) : W γ n ≤ W γ 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h1 := W_add_one hγ n
    have h2 := W_pos (γ := γ + 1) (by linarith) n
    linarith

private theorem sq_mul_W_add_four (hγ : -1 < γ) (n : ℕ) :
    ((n + 2) * (n + 1) : ℝ) ^ 2 * W (γ + 4) n =
      (n + 2) * (n + 1) * ((γ + 1) * (γ + 2) * (γ + 3) * (γ + 4)) /
        ((n + γ + 5) * (n + γ + 4)) * W γ (n + 2) := by
  have h1 := succ_mul_W (γ := γ + 3) (by linarith) n
  have h2 := succ_mul_W (γ := γ + 2) (by linarith) (n + 1)
  have h3 := add_mul_W_add_one (γ := γ + 1) (by linarith) (n + 2)
  have h4 := add_mul_W_add_one hγ (n + 2)
  push_cast at h1 h2 h3 h4
  rw [show γ + 3 + 1 = γ + 4 by ring] at h1
  rw [show γ + 2 + 1 = γ + 3 by ring] at h2
  rw [show γ + 1 + 1 = γ + 2 by ring] at h3
  have p1 : (0 : ℝ) < n + γ + 5 := by have := n.cast_nonneg (α := ℝ); linarith
  have p2 : (0 : ℝ) < n + γ + 4 := by have := n.cast_nonneg (α := ℝ); linarith
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linear_combination (n + 2) ^ 2 * (n + 1) * (n + γ + 5) * (n + γ + 4) * h1 +
    (n + 2) * (n + 1) * (γ + 4) * (n + γ + 5) * (n + γ + 4) * h2 +
    (n + 2) * (n + 1) * (γ + 4) * (γ + 3) * (n + γ + 4) * h3 +
    (n + 2) * (n + 1) * (γ + 4) * (γ + 3) * (γ + 2) * h4

private theorem norm_sub_sq_ofReal (x y : ℝ) (e d : ℂ) :
    ‖(x : ℂ) * e - (y : ℂ) * d‖ ^ 2 =
      x ^ 2 * ‖e‖ ^ 2 - 2 * (x * y) * (e * conj d).re + y ^ 2 * ‖d‖ ^ 2 := by
  have h : ((x : ℂ) * e * conj ((y : ℂ) * d)).re = x * y * (e * conj d).re := by
    rw [map_mul, Complex.conj_ofReal, show (x : ℂ) * e * ((y : ℂ) * conj d) =
      ((x * y : ℝ) : ℂ) * (e * conj d) by push_cast; ring, Complex.re_ofReal_mul]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, h, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  ring

/-- A quadratic inequality in `e` and `d`: the right side minus the left side is
`W (γ + 2) m * |e - 2 (m + 1) d / (γ + 2)|²`. -/
private theorem W_quadratic (hγ : -1 < γ) (m : ℕ) (e d : ℂ) :
    4 / (γ + 2) * ‖d‖ ^ 2 * W γ (m + 1) ≤ ‖e‖ ^ 2 * W (γ + 2) m -
      4 * (e * conj d).re * W (γ + 1) (m + 1) + 4 * ‖d‖ ^ 2 * W γ (m + 2) := by
  have hγ2 : 0 < γ + 2 := by linarith
  have w1 := succ_mul_W (γ := γ + 1) (by linarith) m
  have w2 := add_mul_W_add_one hγ (m + 1)
  have w3 := add_mul_W_succ hγ (m + 1)
  rw [show γ + 1 + 1 = γ + 2 by ring] at w1
  push_cast at w2 w3
  have h5 : 0 ≤ W (γ + 2) m * ‖((1 : ℝ) : ℂ) * e - ((2 * (m + 1) / (γ + 2) : ℝ) : ℂ) * d‖ ^ 2 :=
    mul_nonneg (W_pos (by linarith) m).le (sq_nonneg _)
  rw [norm_sub_sq_ofReal] at h5
  have h6 : W (γ + 2) m * (2 * (1 * (2 * (m + 1) / (γ + 2))) * (e * conj d).re) =
      4 * (e * conj d).re * W (γ + 1) (m + 1) := by
    field_simp
    linear_combination 4 * (e * conj d).re * w1
  have h8 : (m + 1) * W (γ + 1) (m + 1) = (γ + 2) * W γ (m + 2) - W γ (m + 1) := by
    have h9 : (m + 1 + γ + 2) * ((m + 1) * W (γ + 1) (m + 1)) =
        (m + 1 + γ + 2) * ((γ + 2) * W γ (m + 2) - W γ (m + 1)) := by
      linear_combination (m + 1) * w2 - (γ + 2) * w3
    have h10 : (0 : ℝ) < m + 1 + γ + 2 := by have := m.cast_nonneg (α := ℝ); linarith
    exact mul_left_cancel₀ h10.ne' h9
  have h7 : W (γ + 2) m * ((2 * (m + 1) / (γ + 2)) ^ 2 * ‖d‖ ^ 2) =
      4 * ‖d‖ ^ 2 * W γ (m + 2) - 4 / (γ + 2) * ‖d‖ ^ 2 * W γ (m + 1) := by
    field_simp
    linear_combination 4 * (m + 1) * ‖d‖ ^ 2 * w1 + 4 * (γ + 2) * ‖d‖ ^ 2 * h8
  linarith

/-- Whatever `e` is, the weighted integral of `|(1 - r²) e - 2 r² d|² r²ⁿ⁻²` is at least
`4 / (γ + 2)` times that of `|d|² r²ⁿ`. -/
private theorem le_lintegral_quadratic (hγ : -1 < γ) (n : ℕ) (e d : ℂ) (he : n = 0 → e = 0) :
    ENNReal.ofReal (4 / (γ + 2) * ‖d‖ ^ 2 * W γ n) ≤
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ γ * (r ^ 2)⁻¹ *
        (‖((1 - r ^ 2 : ℝ) : ℂ) * e - ((2 * r ^ 2 : ℝ) : ℂ) * d‖ ^ 2 * r ^ (2 * n))) := by
  have hγ2 : 0 < γ + 2 := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- the constant coefficient
    have h1 := add_mul_W_succ hγ 0
    have h2 : 4 / (γ + 2) * ‖d‖ ^ 2 * W γ 0 = 4 * ‖d‖ ^ 2 * W γ (0 + 1) := by
      push_cast at h1
      field_simp
      linear_combination (-‖d‖ ^ 2) * h1
    rw [he rfl, h2, ENNReal.ofReal_mul (by positivity), ofReal_W hγ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
    have hr0 := hr.1.ne'
    rw [← ENNReal.ofReal_mul (by positivity), norm_sub_sq_ofReal]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [norm_zero, zero_mul, Complex.zero_re]
    field_simp
    ring
  · -- expand the square and integrate term by term
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have i1 := (intervalIntegrable_weight (γ := γ + 2) (by linarith) m).const_mul (‖e‖ ^ 2)
    have i2 := (intervalIntegrable_weight (γ := γ + 1) (by linarith) (m + 1)).const_mul
      (4 * (e * conj d).re)
    have i3 := (intervalIntegrable_weight hγ (m + 2)).const_mul (4 * ‖d‖ ^ 2)
    have hint : ∫ r in (0 : ℝ)..1, (‖e‖ ^ 2 * (2 * r ^ (2 * m + 1) * (1 - r ^ 2) ^ (γ + 2)) -
        4 * (e * conj d).re * (2 * r ^ (2 * (m + 1) + 1) * (1 - r ^ 2) ^ (γ + 1)) +
        4 * ‖d‖ ^ 2 * (2 * r ^ (2 * (m + 2) + 1) * (1 - r ^ 2) ^ γ)) =
        ‖e‖ ^ 2 * W (γ + 2) m - 4 * (e * conj d).re * W (γ + 1) (m + 1) +
          4 * ‖d‖ ^ 2 * W γ (m + 2) := by
      rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, W, W, W]
    have hfun : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ γ * (r ^ 2)⁻¹ *
        (‖((1 - r ^ 2 : ℝ) : ℂ) * e - ((2 * r ^ 2 : ℝ) : ℂ) * d‖ ^ 2 * r ^ (2 * (m + 1))) =
        ‖e‖ ^ 2 * (2 * r ^ (2 * m + 1) * (1 - r ^ 2) ^ (γ + 2)) -
        4 * (e * conj d).re * (2 * r ^ (2 * (m + 1) + 1) * (1 - r ^ 2) ^ (γ + 1)) +
        4 * ‖d‖ ^ 2 * (2 * r ^ (2 * (m + 2) + 1) * (1 - r ^ 2) ^ γ) := by
      intro r hr
      have h1 := (one_sub_sq_pos hr).ne'
      have hr0 := hr.1.ne'
      rw [norm_sub_sq_ofReal, rpow_add_one h1, show γ + 2 = γ + 1 + 1 by ring, rpow_add_one h1,
        rpow_add_one h1]
      field_simp
      ring
    refine (ENNReal.ofReal_le_ofReal (W_quadratic hγ m e d)).trans ?_
    rw [← hint, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal]
    · refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_)
      rw [hfun r hr]
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp ((i1.sub i2).add i3)
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
      have h1 := (one_sub_sq_pos hr).le
      have hr0 := hr.1.le
      simp only [Pi.zero_apply]
      rw [← hfun r hr]
      positivity

/-- `le_lintegral_quadratic` together with the weighted integral of `|d|² r²ⁿ`. -/
private theorem le_lintegral_add_quadratic (hγ : -1 < γ) (n : ℕ) (e d : ℂ) (he : n = 0 → e = 0) :
    ENNReal.ofReal ((1 + 2 / (γ + 2)) * (‖d‖ ^ 2 * W γ n)) ≤
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ γ *
        (‖d‖ ^ 2 * r ^ (2 * n) + 1 / 2 * (r ^ 2)⁻¹ *
          (‖((1 - r ^ 2 : ℝ) : ℂ) * e - ((2 * r ^ 2 : ℝ) : ℂ) * d‖ ^ 2 * r ^ (2 * n)))) := by
  have hγ2 : 0 < γ + 2 := by linarith
  have hW := (W_pos hγ n).le
  have h1 : ENNReal.ofReal ((1 + 2 / (γ + 2)) * (‖d‖ ^ 2 * W γ n)) =
      ENNReal.ofReal (‖d‖ ^ 2) * ENNReal.ofReal (W γ n) +
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (4 / (γ + 2) * ‖d‖ ^ 2 * W γ n) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [h1, ofReal_W hγ n, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add_right (mul_le_mul_right (le_lintegral_quadratic hγ n e d he) _) _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
  have h3 := one_sub_sq_pos hr
  have h4 := hr.1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

end Weights

/-! ### The weighted estimate -/

section Estimate

variable {a : ℝ} {g : ℂ → ℂ}

/-- A radial integral of a sum of nonnegative functions, term by term. -/
private theorem lintegral_hasSum {F : ℕ → ℝ → ℝ} {Φ : ℝ → ℝ} (hm : ∀ n, Measurable (F n))
    (h0 : ∀ n, ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ F n r)
    (hs : ∀ r ∈ Ioo (0 : ℝ) 1, HasSum (fun n => F n r) (Φ r)) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (Φ r) =
      ∑' n, ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (F n r) := by
  rw [← lintegral_tsum fun n => (hm n).ennreal_ofReal.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [← (hs r hr).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => h0 n r hr) (hs r hr).summable]

private theorem taylorCoeff_deriv_deriv (g : ℂ → ℂ) (n : ℕ) :
    taylorCoeff (deriv (deriv g)) n = (n + 2) * (n + 1) * taylorCoeff g (n + 2) := by
  have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h3 : (n + 1 + 1 : ℂ) ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
  rw [taylorCoeff, taylorCoeff, ← iteratedDeriv_succ', ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

private theorem taylorCoeff_congr {k l : ℂ → ℂ} (h : ∀ z ∈ ball (0 : ℂ) 1, k z = l z) (n : ℕ) :
    taylorCoeff k n = taylorCoeff l n := by
  have h1 : k =ᶠ[𝓝 0] l := eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) h
  rw [taylorCoeff, taylorCoeff, h1.iteratedDeriv_eq]

private theorem taylorCoeff_const_mul (c : ℂ) (k : ℂ → ℂ) (n : ℕ) :
    taylorCoeff (fun z => c * k z) n = c * taylorCoeff k n := by
  rw [taylorCoeff, taylorCoeff, iteratedDeriv_const_mul_field]
  ring

private theorem taylorCoeff_sub {k l : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball 0 1))
    (hl : DifferentiableOn ℂ l (ball 0 1)) (n : ℕ) :
    taylorCoeff (fun z => k z - l z) n = taylorCoeff k n - taylorCoeff l n := by
  have h1 := (hk.analyticAt (ball_mem_nhds (0 : ℂ) one_pos)).contDiffAt (n := n)
  have h2 := (hl.analyticAt (ball_mem_nhds (0 : ℂ) one_pos)).contDiffAt (n := n)
  rw [taylorCoeff, taylorCoeff, taylorCoeff, iteratedDeriv_fun_sub h1 h2, sub_div]

/-- The pointwise bound for a Schwarzian derivative, times `|g|²`, in terms of holomorphic
functions of `z`. -/
private theorem pointwise_bound {S G T z : ℂ} {r : ℝ} (hr0 : 0 < r) (hz : ‖z‖ = r)
    (hP : (1 - ‖z‖ ^ 2) ^ 4 * (‖S‖ ^ 2 +
      1 / 8 * ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * T - 4 * conj z * S‖ ^ 2) ≤ 36) :
    (1 - r ^ 2) ^ 4 * (‖1 / 6 * (S * G)‖ ^ 2 + 1 / 2 * (r ^ 2)⁻¹ *
      ‖((1 - r ^ 2 : ℝ) : ℂ) * (1 / 12 * (z * T * G)) -
        ((2 * r ^ 2 : ℝ) : ℂ) * (1 / 6 * (S * G))‖ ^ 2) ≤ ‖G‖ ^ 2 := by
  rw [hz] at hP
  have h1 : ((1 - r ^ 2 : ℝ) : ℂ) * (1 / 12 * (z * T * G)) -
      ((2 * r ^ 2 : ℝ) : ℂ) * (1 / 6 * (S * G)) =
      1 / 12 * z * (((1 - r ^ 2 : ℝ) : ℂ) * T - 4 * conj z * S) * G := by
    have h2 : ((r ^ 2 : ℝ) : ℂ) = z * conj z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    push_cast at h2 ⊢
    rw [h2]
    ring
  rw [h1]
  simp only [norm_mul, hz, norm_div, norm_one, Complex.norm_ofNat]
  calc _ = (1 - r ^ 2) ^ 4 * (‖S‖ ^ 2 +
        1 / 8 * ‖((1 - r ^ 2 : ℝ) : ℂ) * T - 4 * conj z * S‖ ^ 2) * (‖G‖ ^ 2 / 36) := by
        field_simp
        ring
    _ ≤ 36 * (‖G‖ ^ 2 / 36) := by gcongr
    _ = ‖G‖ ^ 2 := by ring

private theorem circleAverage_mul_add {u v : ℂ → ℝ} {r : ℝ} (hu : ContinuousOn u (sphere 0 |r|))
    (hv : ContinuousOn v (sphere 0 |r|)) (p q : ℝ) :
    circleAverage (fun z => p * (u z + q * v z)) 0 r =
      p * (circleAverage u 0 r + q * circleAverage v 0 r) := by
  have h1 := circleAverage_fun_smul (a := p) (f := fun z => u z + q * v z) (c := 0) (R := r)
  have h2 := circleAverage_affine hu hv 0 q
  simp only [zero_add, smul_eq_mul] at h1 h2
  rw [h1, h2]

/-- If `g'' = -S g / 2` and `S` satisfies the pointwise bound, then a weighted sum over the Taylor
coefficients of `g''` is bounded by one over the Taylor coefficients of `g`. -/
private theorem tsum_weighted_le (ha : -1 < a) {S : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hS : DifferentiableOn ℂ S (ball 0 1))
    (hode : ∀ z ∈ ball (0 : ℂ) 1, deriv (deriv g) z = -(1 / 2) * S z * g z)
    (hP : ∀ w ∈ ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ 4 * (‖S w‖ ^ 2 +
      1 / 8 * ‖((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv S w - 4 * conj w * S w‖ ^ 2) ≤ 36) :
    ∑' n : ℕ, ENNReal.ofReal ((a + 8) / (a + 6) *
        (((n + 2) * (n + 1) : ℝ) ^ 2 * W (a + 4) n * ‖taylorCoeff g (n + 2)‖ ^ 2)) ≤
      9 * ∑' n : ℕ, ENNReal.ofReal (W a n * ‖taylorCoeff g n‖ ^ 2) := by
  have ha4 : -1 < a + 4 := by linarith
  set G : ℂ → ℂ := fun z => 1 / 6 * (S z * g z) with hG
  set K : ℂ → ℂ := fun z => 1 / 12 * (z * deriv S z * g z) with hK
  have hGd : DifferentiableOn ℂ G (ball 0 1) := (hS.mul hg).const_mul _
  have hKd : DifferentiableOn ℂ K (ball 0 1) :=
    ((differentiableOn_id.mul (hS.deriv isOpen_ball)).mul hg).const_mul _
  have hK0 : ∀ n : ℕ, n = 0 → taylorCoeff K n = 0 := by
    rintro n rfl
    simp [taylorCoeff, hK]
  -- the Taylor coefficients of `G` are those of `-g'' / 3`
  have hcoef : ∀ n : ℕ,
      ((n + 2) * (n + 1) : ℝ) ^ 2 * ‖taylorCoeff g (n + 2)‖ ^ 2 = 9 * ‖taylorCoeff G n‖ ^ 2 := by
    intro n
    have h1 : ((n + 2) * (n + 1) : ℂ) * taylorCoeff g (n + 2) = -3 * taylorCoeff G n := by
      rw [← taylorCoeff_deriv_deriv, ← taylorCoeff_const_mul]
      refine taylorCoeff_congr (fun z hz => ?_) n
      rw [hode z hz, hG]
      ring
    have h2 := congrArg (fun x => ‖x‖ ^ 2) h1
    have h3 : ‖(n + 2 : ℂ)‖ = n + 2 := by exact_mod_cast Complex.norm_natCast (n + 2)
    have h4 : ‖(n + 1 : ℂ)‖ = n + 1 := by exact_mod_cast Complex.norm_natCast (n + 1)
    simp only [norm_mul, norm_neg, Complex.norm_ofNat, h3, h4] at h2
    linear_combination h2
  -- the combination of `K` and `G` at a fixed radius
  have hQd : ∀ r : ℝ, DifferentiableOn ℂ (fun z => ((1 - r ^ 2 : ℝ) : ℂ) * K z -
      ((2 * r ^ 2 : ℝ) : ℂ) * G z) (ball 0 1) := fun r =>
    (hKd.const_mul _).sub (hGd.const_mul _)
  have hQs : ∀ r ∈ Ioo (0 : ℝ) 1, HasSum (fun n => ‖((1 - r ^ 2 : ℝ) : ℂ) * taylorCoeff K n -
      ((2 * r ^ 2 : ℝ) : ℂ) * taylorCoeff G n‖ ^ 2 * r ^ (2 * n))
      (circleAverage (fun z => ‖((1 - r ^ 2 : ℝ) : ℂ) * K z -
        ((2 * r ^ 2 : ℝ) : ℂ) * G z‖ ^ 2) 0 r) := by
    intro r hr
    refine (hasSum_circleAverage_norm_sq (hQd r) hr.1 hr.2).congr_fun fun n => ?_
    rw [taylorCoeff_sub (hKd.const_mul _) (hGd.const_mul _), taylorCoeff_const_mul _ K,
      taylorCoeff_const_mul _ G]
  -- the pointwise bound, averaged over a circle
  have hcirc : ∀ r ∈ Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ 4 * (circleAverage (fun z => ‖G z‖ ^ 2) 0 r +
      1 / 2 * (r ^ 2)⁻¹ * circleAverage (fun z => ‖((1 - r ^ 2 : ℝ) : ℂ) * K z -
        ((2 * r ^ 2 : ℝ) : ℂ) * G z‖ ^ 2) 0 r) ≤ circleAverage (fun z => ‖g z‖ ^ 2) 0 r := by
    intro r hr
    have hsub : sphere (0 : ℂ) |r| ⊆ ball 0 1 := by
      rw [abs_of_pos hr.1]
      exact sphere_subset_closedBall.trans (closedBall_subset_ball hr.2)
    have c1 : ContinuousOn (fun z => ‖G z‖ ^ 2) (sphere 0 |r|) :=
      (hGd.continuousOn.mono hsub).norm.pow 2
    have c2 : ContinuousOn (fun z => ‖((1 - r ^ 2 : ℝ) : ℂ) * K z -
        ((2 * r ^ 2 : ℝ) : ℂ) * G z‖ ^ 2) (sphere 0 |r|) :=
      ((hQd r).continuousOn.mono hsub).norm.pow 2
    have c3 : ContinuousOn (fun z => ‖g z‖ ^ 2) (sphere 0 |r|) :=
      (hg.continuousOn.mono hsub).norm.pow 2
    rw [← circleAverage_mul_add c1 c2]
    refine circleAverage_mono (ContinuousOn.circleIntegrable' ?_) c3.circleIntegrable'
      fun z hz => ?_
    · exact continuousOn_const.mul (c1.add (continuousOn_const.mul c2))
    · have hz' : ‖z‖ = r := by rwa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] at hz
      exact pointwise_bound hr.1 hz' (hP z (hsub hz))
  -- integrate against the weight and compare coefficients
  have hleft := lintegral_hasSum
    (F := fun n r => 2 * r * (1 - r ^ 2) ^ (a + 4) *
        (‖taylorCoeff G n‖ ^ 2 * r ^ (2 * n) + 1 / 2 * (r ^ 2)⁻¹ *
          (‖((1 - r ^ 2 : ℝ) : ℂ) * taylorCoeff K n -
            ((2 * r ^ 2 : ℝ) : ℂ) * taylorCoeff G n‖ ^ 2 * r ^ (2 * n))))
    (Φ := fun r => 2 * r * (1 - r ^ 2) ^ (a + 4) * (circleAverage (fun z => ‖G z‖ ^ 2) 0 r +
      1 / 2 * (r ^ 2)⁻¹ * circleAverage (fun z => ‖((1 - r ^ 2 : ℝ) : ℂ) * K z -
        ((2 * r ^ 2 : ℝ) : ℂ) * G z‖ ^ 2) 0 r))
    (fun n => by fun_prop)
    (fun n r hr => by
      have h1 := (one_sub_sq_pos hr).le
      have h2 := hr.1.le
      positivity)
    (fun r hr => ((hasSum_circleAverage_norm_sq hGd hr.1 hr.2).add
      ((hQs r hr).mul_left _)).mul_left _)
  have hright := lintegral_hasSum
    (F := fun n r => ‖taylorCoeff g n‖ ^ 2 * (2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ a))
    (Φ := fun r => 2 * r * (1 - r ^ 2) ^ a * circleAverage (fun z => ‖g z‖ ^ 2) 0 r)
    (fun n => by fun_prop)
    (fun n r hr => by
      have h1 := (one_sub_sq_pos hr).le
      have h2 := hr.1.le
      positivity)
    (fun r hr => by
      convert (hasSum_circleAverage_norm_sq hg hr.1 hr.2).mul_left
        (2 * r * (1 - r ^ 2) ^ a) using 2
      ring)
  have hmid : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ (a + 4) *
      (circleAverage (fun z => ‖G z‖ ^ 2) 0 r +
      1 / 2 * (r ^ 2)⁻¹ * circleAverage (fun z => ‖((1 - r ^ 2 : ℝ) : ℂ) * K z -
        ((2 * r ^ 2 : ℝ) : ℂ) * G z‖ ^ 2) 0 r)) ≤
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal
        (2 * r * (1 - r ^ 2) ^ a * circleAverage (fun z => ‖g z‖ ^ 2) 0 r) := by
    refine setLIntegral_mono' measurableSet_Ioo fun r hr => ENNReal.ofReal_le_ofReal ?_
    have h1 := one_sub_sq_pos hr
    have h2 := hr.1
    have h3 : (1 - r ^ 2) ^ (a + 4) = (1 - r ^ 2) ^ a * (1 - r ^ 2) ^ 4 := by
      rw [rpow_add h1]
      norm_cast
    calc _ = 2 * r * (1 - r ^ 2) ^ a * ((1 - r ^ 2) ^ 4 *
          (circleAverage (fun z => ‖G z‖ ^ 2) 0 r +
          1 / 2 * (r ^ 2)⁻¹ * circleAverage (fun z => ‖((1 - r ^ 2 : ℝ) : ℂ) * K z -
            ((2 * r ^ 2 : ℝ) : ℂ) * G z‖ ^ 2) 0 r)) := by
          rw [h3]
          ring
      _ ≤ _ := by
          have := hcirc r hr
          gcongr
  have hA : ∀ n : ℕ, ENNReal.ofReal ((a + 8) / (a + 6) *
      (((n + 2) * (n + 1) : ℝ) ^ 2 * W (a + 4) n * ‖taylorCoeff g (n + 2)‖ ^ 2)) =
      9 * ENNReal.ofReal ((1 + 2 / (a + 4 + 2)) * (‖taylorCoeff G n‖ ^ 2 * W (a + 4) n)) := by
    intro n
    have h6 : a + 6 ≠ 0 := by linarith
    have h7 : a + 4 + 2 ≠ 0 := by linarith
    have h8 : (a + 8) / (a + 6) = 1 + 2 / (a + 4 + 2) := by
      field_simp
      ring
    rw [show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num, ← ENNReal.ofReal_mul (by norm_num), h8]
    congr 1
    linear_combination (1 + 2 / (a + 4 + 2)) * W (a + 4) n * hcoef n
  have hB : ∀ n : ℕ, ENNReal.ofReal (W a n * ‖taylorCoeff g n‖ ^ 2) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal
        (‖taylorCoeff g n‖ ^ 2 * (2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ a)) := by
    intro n
    rw [mul_comm, ENNReal.ofReal_mul (by positivity), ofReal_W ha,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun r => (ENNReal.ofReal_mul (sq_nonneg _)).symm
  simp only [hA, hB]
  rw [ENNReal.tsum_mul_left, ← hright]
  gcongr
  refine le_trans ?_ hmid
  rw [hleft]
  exact tsum_le_tsum fun n => le_lintegral_add_quadratic ha4 n _ _ (hK0 n)

end Estimate

/-! ### Dilation and summability -/

section Summability

variable {a : ℝ} {f g : ℂ → ℂ}

private theorem iteratedDeriv_dilate (g : ℂ → ℂ) (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => g (c * z)) = fun z => c ^ n * iteratedDeriv n g (c * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    ext z
    rw [deriv_const_mul_field, deriv_comp_mul_left c (iteratedDeriv n g) z, smul_eq_mul]
    ring

/-- A nonnegative sequence is summable if its dilates `Aₙ t²ⁿ` satisfy
`∑ cₙ Aₙ t²ⁿ ≤ M ∑ Aₙ t²ⁿ` with `lim cₙ > M`. -/
private theorem summable_of_dilates {A c : ℕ → ℝ} {M L : ℝ} (hA : ∀ n, 0 ≤ A n)
    (hc : ∀ n, 0 ≤ c n) (hcL : Tendsto c atTop (𝓝 L)) (hML : M < L) (hM : 0 ≤ M)
    (hsum : ∀ t ∈ Ioo (0 : ℝ) 1, Summable fun n => A n * t ^ (2 * n))
    (hle : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ N, ∑ n ∈ Finset.range N, c n * (A n * t ^ (2 * n)) ≤
      M * ∑' n, A n * t ^ (2 * n)) : Summable A := by
  obtain ⟨N₀, hN₀⟩ :=
    (hcL.eventually (lt_mem_nhds (show (M + L) / 2 < L by linarith))).exists_forall_of_atTop
  set δ := (L - M) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set B := ∑ n ∈ Finset.range N₀, A n with hB
  -- the bound at a fixed dilation parameter
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ K,
      δ * ∑ n ∈ Finset.range K, A n * t ^ (2 * n) ≤ (M + δ) * B := by
    intro t ht K
    have hterm : ∀ n, 0 ≤ A n * t ^ (2 * n) := fun n => mul_nonneg (hA n) (pow_nonneg ht.1.le _)
    have hS := hsum t ht
    set S := ∑' n, A n * t ^ (2 * n) with hSdef
    have h2 : ∀ N, (M + δ) * ∑ n ∈ Finset.range N, A n * t ^ (2 * n) ≤ M * S + (M + δ) * B := by
      intro N
      have h3 : ∀ n ∈ Finset.range N, (M + δ) * (A n * t ^ (2 * n)) ≤
          c n * (A n * t ^ (2 * n)) + if n < N₀ then (M + δ) * A n else 0 := by
        intro n _
        split_ifs with hn
        · have h4 : A n * t ^ (2 * n) ≤ A n :=
            mul_le_of_le_one_right (hA n) (pow_le_one₀ ht.1.le ht.2.le)
          have h5 : 0 ≤ c n * (A n * t ^ (2 * n)) := mul_nonneg (hc n) (hterm n)
          have h6 : (M + δ) * (A n * t ^ (2 * n)) ≤ (M + δ) * A n := by gcongr
          linarith
        · have h5 : M + δ ≤ c n := by
            rw [hδ]
            linarith [hN₀ n (not_lt.mp hn)]
          linarith [mul_le_mul_of_nonneg_right h5 (hterm n)]
      have h7 : ∑ n ∈ Finset.range N, (if n < N₀ then (M + δ) * A n else 0) ≤ (M + δ) * B := by
        rw [hB, Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)
          fun n _ _ => mul_nonneg (by linarith) (hA n)
      calc _ = ∑ n ∈ Finset.range N, (M + δ) * (A n * t ^ (2 * n)) := Finset.mul_sum _ _ _
        _ ≤ ∑ n ∈ Finset.range N, (c n * (A n * t ^ (2 * n)) +
            if n < N₀ then (M + δ) * A n else 0) := Finset.sum_le_sum h3
        _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (hle t ht N) h7
    have h8 : (M + δ) * S ≤ M * S + (M + δ) * B :=
      le_of_tendsto' (hS.hasSum.tendsto_sum_nat.const_mul (M + δ)) h2
    calc δ * ∑ n ∈ Finset.range K, A n * t ^ (2 * n) ≤ δ * S := by
          gcongr
          exact hS.sum_le_tsum _ fun n _ => hterm n
      _ ≤ (M + δ) * B := by linarith
  -- the dilation parameter tends to `1`
  refine summable_of_sum_range_le hA (c := (M + δ) * B / δ) fun K => ?_
  have h3 : Tendsto (fun t : ℝ => δ * ∑ n ∈ Finset.range K, A n * t ^ (2 * n)) (𝓝[<] 1)
      (𝓝 (δ * ∑ n ∈ Finset.range K, A n * 1 ^ (2 * n))) :=
    (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  have h4 := le_of_tendsto h3
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => h1 t ht K)
  simp only [one_pow, mul_one] at h4
  rwa [le_div_iff₀ hδ0, mul_comm]

private theorem summable_dilate (ha : -1 < a) (hg : DifferentiableOn ℂ g (ball 0 1)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    Summable fun n => W a n * ‖taylorCoeff g n‖ ^ 2 * t ^ (2 * n) := by
  have ht0 := ht.1.le
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((hasSum_circleAverage_norm_sq hg ht.1 ht.2).summable.mul_left (W a 0))
  · have := (W_pos ha n).le
    positivity
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (W_antitone ha n) (by positivity)

/-- The ratio of the weight on the left of `tsum_weighted_le` to the one on its right. -/
private noncomputable def ratio (a : ℝ) (n : ℕ) : ℝ :=
  n * (n - 1) * ((a + 1) * (a + 2) * (a + 3) * (a + 4)) / ((n + a + 3) * (n + a + 2))

private theorem ratio_nonneg (ha : -1 < a) (n : ℕ) : 0 ≤ ratio a n := by
  have hn := n.cast_nonneg (α := ℝ)
  have h0 : (0 : ℝ) ≤ n * (n - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact mul_nonneg (by positivity) (by linarith)
  have h1 : 0 < a + 1 := by linarith
  have h2 : 0 < a + 2 := by linarith
  have h3 : 0 < a + 3 := by linarith
  have h4 : 0 < a + 4 := by linarith
  have h5 : 0 < n + a + 3 := by linarith
  have h6 : 0 < n + a + 2 := by linarith
  rw [ratio]
  positivity

private theorem ratio_tendsto (a : ℝ) :
    Tendsto (ratio a) atTop (𝓝 ((a + 1) * (a + 2) * (a + 3) * (a + 4))) := by
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / (n + (a + 2))) atTop (𝓝 1) := by
    have h3 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + (a + 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [sub_div] using (tendsto_natCast_div_add_atTop (a + 2)).sub h3
  have h4 := ((tendsto_natCast_div_add_atTop (𝕜 := ℝ) (a + 3)).mul h2).mul_const
    ((a + 1) * (a + 2) * (a + 3) * (a + 4))
  rw [mul_one, one_mul] at h4
  refine h4.congr fun n => ?_
  rw [ratio, div_mul_div_comm, div_mul_eq_mul_div, ← add_assoc, ← add_assoc]

/-- If `g'' = -S g / 2` for the Schwarzian derivative `S` of an injective function, and the weight
exponent `a` satisfies `hM`, then the weighted sum over the Taylor coefficients of `g` is finite. -/
private theorem summable_weighted (ha : -1 < a)
    (hM : 9 * (a + 6) / (a + 8) < (a + 1) * (a + 2) * (a + 3) * (a + 4))
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hode : ∀ z ∈ ball (0 : ℂ) 1, deriv (deriv g) z = -(1 / 2) * schwarzian f z * g z) :
    Summable fun n => W a n * ‖taylorCoeff g n‖ ^ 2 := by
  have h6 : 0 < a + 6 := by linarith
  have h8 : 0 < a + 8 := by linarith
  refine summable_of_dilates (M := 9 * (a + 6) / (a + 8))
    (fun n => mul_nonneg (W_pos ha n).le (sq_nonneg _)) (ratio_nonneg ha) (ratio_tendsto a) hM
    (by positivity) (fun t ht => summable_dilate ha hg ht) fun t ht N => ?_
  -- the weighted estimate for the dilated functions
  have hmaps : MapsTo (fun z : ℂ => (t : ℂ) * z) (ball 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, norm_of_nonneg ht.1.le]
    nlinarith [norm_nonneg z, ht.1, ht.2]
  have hmd : DifferentiableOn ℂ (fun z : ℂ => (t : ℂ) * z) (ball 0 1) :=
    (differentiable_id.const_mul _).differentiableOn
  have hft : DifferentiableOn ℂ (fun z => f (t * z)) (ball 0 1) := hf.comp hmd hmaps
  have hfti : InjOn (fun z => f (t * z)) (ball 0 1) := by
    intro z hz w hw h
    exact mul_left_cancel₀ (by exact_mod_cast ht.1.ne') (hinj (hmaps hz) (hmaps hw) h)
  have hodet : ∀ z ∈ ball (0 : ℂ) 1, deriv (deriv (fun z => g (t * z))) z =
      -(1 / 2) * schwarzian (fun z => f (t * z)) z * g (t * z) := by
    intro z hz
    have h1 := congrFun (iteratedDeriv_dilate g t 2) z
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      hode _ (hmaps hz)] at h1
    rw [h1, schwarzian_comp_const_mul (t : ℂ) z]
    ring
  have key := tsum_weighted_le ha (hg.comp hmd hmaps) (differentiableOn_schwarzian hft hfti) hodet
    (fun w hw => schwarzian_area_bound hft hfti hw)
  -- rewrite both sides in terms of the coefficients of `g`
  set B : ℕ → ℝ := fun n => W a n * ‖taylorCoeff g n‖ ^ 2 * t ^ (2 * n) with hB
  have hB0 : ∀ n, 0 ≤ B n := fun n => by
    have h1 := (W_pos ha n).le
    have h2 := ht.1.le
    positivity
  have hnorm : ∀ n, ‖taylorCoeff (g ∘ fun z => t * z) n‖ ^ 2 =
      ‖taylorCoeff g n‖ ^ 2 * t ^ (2 * n) := by
    intro n
    have h1 : taylorCoeff (g ∘ fun z => t * z) n = (t : ℂ) ^ n * taylorCoeff g n := by
      rw [taylorCoeff, taylorCoeff, Function.comp_def, iteratedDeriv_dilate]
      simp only [mul_zero]
      ring
    rw [h1, norm_mul, norm_pow, Complex.norm_real, norm_of_nonneg ht.1.le]
    ring
  have hright : ∀ n, W a n * ‖taylorCoeff (g ∘ fun z => t * z) n‖ ^ 2 = B n := fun n => by
    rw [hnorm]
    exact (mul_assoc _ _ _).symm
  have hleft : ∀ n : ℕ, ((n + 2) * (n + 1) : ℝ) ^ 2 * W (a + 4) n *
      ‖taylorCoeff (g ∘ fun z => t * z) (n + 2)‖ ^ 2 = ratio a (n + 2) * B (n + 2) := by
    intro n
    rw [sq_mul_W_add_four ha, hnorm]
    simp only [ratio, hB]
    push_cast
    ring_nf
  simp only [hright, hleft] at key
  have h1 : ENNReal.ofReal (∑ n ∈ Finset.range N,
      (a + 8) / (a + 6) * (ratio a (n + 2) * B (n + 2))) ≤ ENNReal.ofReal (9 * ∑' n, B n) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (by positivity)
      (mul_nonneg (ratio_nonneg ha _) (hB0 _)), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_tsum_of_nonneg hB0 (summable_dilate ha hg ht)]
    refine (sum_le_tsum _).trans (key.trans (le_of_eq ?_))
    norm_num
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (tsum_nonneg hB0)),
    ← Finset.mul_sum] at h1
  calc _ ≤ ∑ n ∈ Finset.range (N + 1 + 1), ratio a n * B n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun n _ _ => mul_nonneg (ratio_nonneg ha n) (hB0 n)
    _ = ∑ n ∈ Finset.range N, ratio a (n + 2) * B (n + 2) := by
        have hc1 : ratio a (0 + 1) = 0 := by simp [ratio]
        have hc2 : ratio a 0 = 0 := by simp [ratio]
        rw [Finset.sum_range_succ', Finset.sum_range_succ', hc1, hc2, zero_mul, zero_mul,
          add_zero, add_zero]
    _ = (a + 6) / (a + 8) * ((a + 8) / (a + 6) *
        ∑ n ∈ Finset.range N, ratio a (n + 2) * B (n + 2)) := by field_simp
    _ ≤ (a + 6) / (a + 8) * (9 * ∑' n, B n) := by gcongr
    _ = _ := by ring

end Summability

/-! ### The area integral -/

/-- A weighted area integral of `|g|²` is finite if the weighted sum over the Taylor coefficients of
`g` is. -/
private theorem lintegral_weighted_lt_top {a : ℝ} (ha : -1 < a) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hs : Summable fun n => W a n * ‖taylorCoeff g n‖ ^ 2) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ a * ‖g z‖ ^ 2) < ∞ := by
  have hsub : ball (0 : ℂ) 1 ⊆ {0} ∪ {z : ℂ | ‖z‖ ∈ Ioo (0 : ℝ) 1} := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Or.inl rfl
    · exact Or.inr ⟨norm_pos_iff.mpr hz0, by simpa using hz⟩
  have hball : {z : ℂ | ‖z‖ ∈ Ioo (0 : ℝ) 1} ⊆ ball (0 : ℂ) 1 := fun z hz => by simpa using hz.2
  have hc : ContinuousOn (fun z => ‖g z‖ ^ 2) {z : ℂ | ‖z‖ ∈ Ioo (0 : ℝ) 1} :=
    (hg.continuousOn.mono hball).norm.pow 2
  have hw : Measurable fun r : ℝ => (1 - r ^ 2) ^ a := by fun_prop
  have h2 := lintegral_hasSum
    (F := fun n r => π * (‖taylorCoeff g n‖ ^ 2 * (2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ a)))
    (Φ := fun r => 2 * π * r * (1 - r ^ 2) ^ a * circleAverage (fun z => ‖g z‖ ^ 2) 0 r)
    (fun n => by fun_prop)
    (fun n r hr => by
      have h1 := (one_sub_sq_pos hr).le
      have h2 := hr.1.le
      positivity)
    (fun r hr => by
      convert (hasSum_circleAverage_norm_sq hg hr.1 hr.2).mul_left
        (2 * π * r * (1 - r ^ 2) ^ a) using 2
      ring)
  have h3 : ∀ n : ℕ, ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal
      (π * (‖taylorCoeff g n‖ ^ 2 * (2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ a))) =
      ENNReal.ofReal (π * (W a n * ‖taylorCoeff g n‖ ^ 2)) := by
    intro n
    rw [show π * (W a n * ‖taylorCoeff g n‖ ^ 2) = π * ‖taylorCoeff g n‖ ^ 2 * W a n by ring,
      ENNReal.ofReal_mul (by positivity), ofReal_W ha,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun r => ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc π]
  refine (lintegral_mono_set hsub).trans_lt ((lintegral_union_le _ _ _).trans_lt ?_)
  rw [setLIntegral_measure_zero _ _ (measure_singleton 0), zero_add,
    lintegral_norm_mem_eq measurableSet_Ioo (fun r hr => hr.1) hc (fun z _ => sq_nonneg _) hw
      (fun r hr => (rpow_pos_of_pos (one_sub_sq_pos hr) a).le), h2]
  simp only [h3]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg pi_pos.le (mul_nonneg (W_pos ha n).le (sq_nonneg _))) (hs.mul_left π)]
  exact ENNReal.ofReal_lt_top

/-- The area integral of `|f'| ^ (-(1 + s))` for the exponents `s` that the weighted estimate
allows. -/
private theorem lintegral_norm_deriv_rpow_lt_top_aux {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 9 * (-s + 6) / (-s + 8) < (-s + 1) * (-s + 2) * (-s + 3) * (-s + 4))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1)) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv f z‖ ^ (-(1 + s))) < ∞ := by
  obtain ⟨g, hg, hsq, hode⟩ := exists_inv_sqrt_deriv hf hinj
  have ha : -1 < -s := by linarith
  obtain ⟨C, hC0, hC⟩ := exists_growth_bound (q := fun z => -(1 / 2) * schwarzian f z) hg hode
    fun z hz => by
      have h1 := schwarzian_area_bound hf hinj hz
      have h3 : ((1 - ‖z‖ ^ 2) ^ 2 * ‖schwarzian f z‖) ^ 2 ≤ 6 ^ 2 := by
        have h4 : 0 ≤ (1 - ‖z‖ ^ 2) ^ 4 * (1 / 8 * ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
            deriv (schwarzian f) z - 4 * conj z * schwarzian f z‖ ^ 2) := by positivity
        linarith
      have h5 := (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp h3
      rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
      linarith
  have hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv f z‖ ^ (-(1 + s)) ≤
      (2 * C) ^ s * ((1 - ‖z‖ ^ 2) ^ (-s) * ‖g z‖ ^ 2) := by
    intro z hz
    have h1 := one_sub_norm_sq_pos hz
    have h2 := congrArg norm (hsq z hz)
    rw [norm_mul, norm_pow, norm_one] at h2
    have h3 : 0 < ‖g z‖ ^ 2 := by
      refine (sq_nonneg ‖g z‖).lt_of_ne fun h => ?_
      rw [← h, zero_mul] at h2
      exact zero_ne_one h2
    have h5 : ‖g z‖ ^ 2 ≤ 2 * C * (1 - ‖z‖ ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ h1]
      have h6 := hC z hz
      rw [mem_ball_zero_iff] at hz
      nlinarith [norm_nonneg z]
    rw [eq_inv_of_mul_eq_one_right h2, rpow_neg (by positivity), inv_rpow h3.le, inv_inv,
      rpow_add h3, rpow_one]
    calc ‖g z‖ ^ 2 * (‖g z‖ ^ 2) ^ s ≤ ‖g z‖ ^ 2 * (2 * C * (1 - ‖z‖ ^ 2)⁻¹) ^ s := by gcongr
      _ = _ := by
        rw [mul_rpow (by positivity) (by positivity), inv_rpow h1.le, ← rpow_neg h1.le]
        ring
  calc _ ≤ ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((2 * C) ^ s) *
        ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-s) * ‖g z‖ ^ 2) := by
        refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hbound z hz)
    _ < ∞ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lintegral_weighted_lt_top ha hg (summable_weighted ha hM hf hinj hg hode))

/-- If `f` is injective holomorphic on the unit disc, `∫ |f'| ^ (-36 / 25)` over it is finite. -/
theorem lintegral_norm_deriv_rpow_lt_top {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv f z‖ ^ (-(36 / 25) : ℝ)) < ∞ := by
  have h := lintegral_norm_deriv_rpow_lt_top_aux (s := 11 / 25) (by norm_num) (by norm_num)
    (by norm_num) hf hinj
  rwa [show -(1 + 11 / 25 : ℝ) = -(36 / 25) by norm_num] at h

end MathlibExt.Analysis.Complex.InjectiveDerivInversePowerIntegral
