/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import MathlibExt.NumberTheory.PrimeClusters.LogTriangle
import MathlibExt.NumberTheory.LSeries.RiemannZetaLogDeriv
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.MonotoneCharacterSums
import MathlibExt.NumberTheory.LSeries.AbelContinuation
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
import MathlibExt.NumberTheory.TotientSigmaDistribution
import MathlibExt.NumberTheory.SumsOfCyclicNumbers
import MathlibExt.NumberTheory.DirichletCharacter.PrimitiveUniqueness
import Mathlib.Tactic

/-!
# Small conductor estimates for the prime cluster sieve

Normalize away the pole of the principal character, then interpolate between a polynomial
bound on the half plane and the absolute convergence bound just to the right of one.
-/

namespace MathlibExt.NumberTheory.PrimeClusters

open Complex Finset Filter Asymptotics MeasureTheory DirichletCharacter
open MetaMathlibExt.card_totient_sigma_ge_div_isBigO

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ}

private lemma partialSum_le (hχ : χ ≠ 1) (n : ℕ) : ‖abelPartialSum (χ ·) n‖ ≤ q := by
  cases n with
  | zero => simp [abelPartialSum]
  | succ n =>
    have h := norm_sum_monotone_weights hχ (fun _ ↦ 1) 1 n (Or.inl monotoneOn_const)
    rw [abelPartialSum, ← Ico_add_one_right_eq_Icc,
      ← sum_Ico_add' (fun k : ℕ ↦ χ k) 0 (n+1) (c := 1), ← range_eq_Ico]
    simpa [Nat.add_comm] using h

private lemma abel_eq (hχ : χ ≠ 1) (hs : 0 < s.re) :
    abelContinuation (χ ·) s = χ.LFunction s := by
  have hO : (fun n ↦ abelPartialSum (χ ·) n) =O[atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) := by
    exact IsBigO.of_bound (q : ℝ) (Eventually.of_forall fun n ↦ by simpa using partialSum_le hχ n)
  have ho := isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re
  have ha := ho.analyticOn_iff_analyticOnNhd.mp (analyticOn_abelContinuation _ hO)
  refine ha.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ ↦ (differentiable_LFunction hχ).analyticAt z)
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by norm_num) ?_ hs
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
  rw [χ.LFunction_eq_LSeries hz]
  exact abelContinuation_eq_LSeries _ le_rfl (zero_lt_one.trans hz)
    (χ.LSeriesSummable_of_one_lt_re hz) hO

private lemma norm_nonprincipal_le (hχ : χ ≠ 1) (hs : 1 / 2 ≤ s.re) :
    ‖χ.LFunction s‖ ≤ 2 * q * ‖s‖ := by
  have hs' : 0 < s.re := by linarith
  rw [← abel_eq hχ hs', abelContinuation, norm_mul]
  have hi := (integrableOn_Ioi_rpow_of_lt (show -(s.re + 1) < -1 by linarith)
    (show (0 : ℝ) < 1 by norm_num)).const_mul (q : ℝ)
  have he := norm_integral_le_of_norm_le (f := fun t : ℝ ↦
    abelSummatory (χ ·) t * (t : ℂ) ^ (-(s + 1))) hi
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun t ht ↦ by
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), neg_re, add_re, one_re]
      exact mul_le_mul_of_nonneg_right (partialSum_le hχ _)
        (Real.rpow_nonneg (zero_lt_one.trans ht).le _))
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
      show -(s.re + 1) + 1 = -s.re by ring, neg_div_neg_eq] at he
  rw [mul_comm (2 * q : ℝ)]
  refine mul_le_mul_of_nonneg_left (he.trans ?_) (norm_nonneg _)
  rw [mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hs').mpr (by linarith)) (by positivity)

private lemma norm_absolute_le (χ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    ‖χ.LFunction s‖ ≤ 1 + (s.re - 1)⁻¹ := by
  rw [χ.LFunction_eq_LSeries hs, LSeries]
  refine (norm_tsum_le_tsum_norm (χ.LSeriesSummable_of_one_lt_re hs).norm).trans
    ((Summable.tsum_le_tsum ?_ (χ.LSeriesSummable_of_one_lt_re hs).norm
      (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1))).trans (zeta_sum_bounds hs).2)
  intro n
  rw [LSeries.norm_term_eq, Real.rpow_neg (Nat.cast_nonneg _)]
  split
  · positivity
  · rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)

private noncomputable def factors (q : ℕ) (z : ℂ) :=
  ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))

private lemma factors_le (q : ℕ) [NeZero q] (hs : 0 < s.re) : ‖factors q s‖ ≤ q := by
  rw [factors, norm_prod]
  refine le_trans (b := ∏ p ∈ q.primeFactors, (p : ℝ))
    (Finset.prod_le_prod₀ (by intros; positivity) ?_) ?_
  · intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_natCast_cpow_of_pos h.pos, neg_re]
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le
    have h1 : (1 : ℝ) ≤ p := by linarith
    linarith [Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hs.le)]
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)

open Classical in
private noncomputable def regular (χ : DirichletCharacter ℂ q) (s : ℂ) :=
  if χ = 1 then factors q s * (riemannZeta₁ s / (s + 1)) else χ.LFunction s

private lemma normDen (hs : 0 ≤ s.re) : 1 ≤ ‖s + 1‖ ∧ ‖s - 1‖ ≤ ‖s + 1‖ := by
  constructor
  · simpa using (le_trans (show 1 ≤ (s + 1).re by simp [hs]) (re_le_norm _))
  have h1 := sq_norm_sub_sq_re (s - 1)
  have h2 := sq_norm_sub_sq_re (s + 1)
  simp only [sub_re, add_re, one_re, sub_im, add_im, one_im, sub_zero, add_zero] at h1 h2
  nlinarith [norm_nonneg (s + 1)]

private lemma regular_one (hs : s ≠ 1) :
    regular (1 : DirichletCharacter ℂ q) s =
      (s - 1) / (s + 1) * LFunctionTrivChar q s := by
  rw [regular, ite_eq_left rfl, LFunctionTrivChar_eq_mul_riemannZeta hs,
    riemannZeta_eq_inv_sub_mul hs]
  unfold factors
  have h : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  simp only [div_eq_mul_inv]
  field_simp

private lemma regular_poly (χ : DirichletCharacter ℂ q) (hs : 1 / 2 ≤ s.re) :
    ‖regular χ s‖ ≤ 4 * q * (1 + ‖s‖) := by
  have hp : 0 < s.re := by linarith
  by_cases hχ : χ = 1
  · subst χ
    simp only [regular, ite_true, norm_mul]
    rw [mul_comm 4, mul_assoc]
    refine mul_le_mul (factors_le _ hp) ?_ (norm_nonneg _) (Nat.cast_nonneg _)
    by_cases hn : s = 1
    · subst s; norm_num
    obtain ⟨ha,hb⟩ := normDen hp.le
    have hc : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    have hd := MetaMathlibExt.norm_riemannZeta_le_of_re_pos hp hn
    have he : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hn, mul_inv_cancel_left₀ (sub_ne_zero.mpr hn)]
    rw [he, norm_div, norm_mul, div_le_iff₀ (by linarith : 0 < ‖s + 1‖)]
    have hh : ‖s‖ / s.re ≤ 2 * ‖s‖ := (div_le_iff₀ hp).mpr (by nlinarith [norm_nonneg s])
    have h := mul_le_mul_of_nonneg_left (hd.trans (add_le_add_right hh _)) hc.le
    rw [mul_add, mul_add, mul_one_div_cancel hc.ne'] at h
    nlinarith [mul_le_mul_of_nonneg_right hb (norm_nonneg s), norm_nonneg s]
  rw [regular, ite_eq_right hχ]
  refine (norm_nonprincipal_le hχ hs).trans ?_
  have hq : 0 ≤ (q : ℝ) := by positivity
  nlinarith [mul_nonneg hq (norm_nonneg s)]

private lemma regular_diff (χ : DirichletCharacter ℂ q) (hs : 0 < s.re) :
    DifferentiableAt ℂ (regular χ) s := by
  by_cases hχ : χ = 1
  · subst χ
    unfold regular
    simp only [ite_true]
    have hd : s + 1 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (normDen hs.le).1)
    refine DifferentiableAt.mul ?_ ((differentiable_riemannZeta₁ s).div (by fun_prop) hd)
    unfold factors
    refine DifferentiableAt.fun_finsetProd fun p hp ↦ ?_
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact (differentiableAt_const (1 : ℂ)).sub
      (differentiableAt_id.neg.const_cpow (Or.inl hp'))
  unfold regular
  simp only [ite_eq_right hχ]
  exact differentiable_LFunction hχ s

private lemma regular_absolute (χ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    ‖regular χ s‖ ≤ 1 + (s.re - 1)⁻¹ := by
  refine le_trans ?_ (norm_absolute_le χ hs)
  by_cases hχ : χ = 1
  · subst χ
    rw [regular_one (by rintro rfl; simp at hs), norm_mul, norm_div]
    obtain ⟨ha,hb⟩ := normDen (zero_lt_one.trans hs).le
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by linarith)).mpr hb)
  simp [regular, hχ]

open Complex.HadamardThreeLines

private lemma regular_strip (χ : DirichletCharacter ℂ q) {J : ℝ} (hJ : 16 ≤ J)
    (hq : (q : ℝ) ≤ Real.exp J) (ht : |s.im| ≤ Real.exp J) (hs : |s.re - 1| ≤ 1 / J) :
    ‖regular χ s‖ ≤ 6 * Real.exp 12 * J := by
  have hj : 0 < J := by linarith
  have hsmall : 1 / J ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hu : 0 < 1 / J := by positivity
  let b := 1 + 1 / J
  have hb : 1 / 2 < b := by unfold b; linarith
  obtain ⟨h₁, h₂⟩ := abs_le.mp hs
  have hl : 1 / 2 ≤ s.re := by linarith
  have hr : s.re ≤ b := by unfold b; linarith
  let d (z : ℂ) := z + 1 - (s.im : ℂ) * I
  let F (z : ℂ) := regular χ z / d z
  have hd (z : ℂ) (hz : 1 / 2 ≤ z.re) : 1 ≤ ‖d z‖ := by
    apply le_trans _ (re_le_norm _)
    simp [d]; linarith
  have hdif : DiffContOnCl ℂ F (verticalStrip (1/2) b) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hz' : 1 / 2 ≤ z.re := closure_minimal
      (show verticalStrip (1/2) b ⊆ {x : ℂ | 1 / 2 ≤ x.re} from fun _ h ↦ h.1.le)
      (isClosed_le continuous_const continuous_re) hz
    exact ((regular_diff χ (by linarith : 0 < z.re)).div
      (show DifferentiableAt ℂ d z by unfold d; fun_prop)
      (norm_pos_iff.mp (zero_lt_one.trans_le (hd z hz')))).differentiableWithinAt
  have coarse (z : ℂ) (hz : 1 / 2 ≤ z.re) : ‖F z‖ ≤ Real.exp (3 * J) := by
    have hd' := hd z hz
    have hco : 1 + ‖z‖ ≤ (3 + |s.im|) * ‖d z‖ := by
      have he : z = d z + ((s.im : ℂ) * I - 1) := by unfold d; ring
      have ha := norm_add_le (d z) ((s.im : ℂ) * I - 1)
      rw [← he] at ha
      have hc := norm_sub_le ((s.im : ℂ) * I) 1
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, norm_one] at hc
      nlinarith [mul_le_mul_of_nonneg_left hd' (abs_nonneg s.im)]
    have hj' : 16 ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
    rw [show F z = _ from rfl, norm_div, div_le_iff₀ (by linarith : 0 < ‖d z‖)]
    refine (regular_poly χ hz).trans ?_
    calc
      _ ≤ 4 * Real.exp J * ((3 + |s.im|) * ‖d z‖) := by gcongr
      _ = 4 * (3 + |s.im|) * Real.exp J * ‖d z‖ := by ring
      _ ≤ (Real.exp J * Real.exp J) * Real.exp J * ‖d z‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos J).le
        nlinarith
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have fine (z : ℂ) (hz : z.re = b) : ‖F z‖ ≤ 2 * J := by
    have hz' : 1 < z.re := by rw [hz]; unfold b; linarith
    rw [show F z = _ from rfl, norm_div]
    refine (div_le_self (norm_nonneg _) (hd z (by linarith))).trans
      ((regular_absolute χ hz').trans ?_)
    rw [hz, show b - 1 = 1 / J by unfold b; ring, one_div, inv_inv]
    linarith
  have h := norm_le_interp_of_mem_verticalClosedStrip' (f := F) (a := Real.exp (3 * J))
    (b := 2 * J) (z := s) hb ⟨hl,hr⟩ hdif
    ⟨_, by rintro _ ⟨z,hz,rfl⟩; exact coarse z hz.1⟩
    (fun z hz ↦ coarse z (le_of_eq (show z.re = 1 / 2 from hz).symm)) fine
  have hpow : 3 * J * (1 - (s.re - 1 / 2) / (b - 1 / 2)) ≤ 12 := by
    rw [show 1 - (s.re - 1 / 2) / (b - 1 / 2) = (b - s.re) / (b - 1 / 2) by
      rw [one_sub_div (sub_pos.mpr hb).ne']; ring,
      ← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hb)]
    have hh : J * (b - s.re) ≤ 2 := by
      calc
        _ ≤ J * (2 / J) := by
          apply mul_le_mul_of_nonneg_left _ hj.le
          rw [show (2 : ℝ) / J = 2 * (1 / J) by ring]
          unfold b
          linarith
        _ = 2 := by field_simp
    unfold b at *
    linarith
  rw [← Real.exp_mul] at h
  have hF : ‖F s‖ ≤ Real.exp 12 * (2 * J) := by
    refine h.trans (mul_le_mul (Real.exp_le_exp.mpr hpow) ?_ (by positivity) (by positivity))
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 2 * J by linarith)
      ((div_le_one (sub_pos.mpr hb)).mpr (by linarith : s.re - 1 / 2 ≤ b - 1 / 2))
  have hds : ‖d s‖ ≤ 3 := by
    have he : d s = ((s.re + 1 : ℝ) : ℂ) := by apply Complex.ext <;> simp [d]
    rw [he, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  unfold F at hF
  rw [norm_div, div_le_iff₀ (zero_lt_one.trans_le (hd _ hl))] at hF
  refine hF.trans ?_
  exact (mul_le_mul_of_nonneg_left hds (by positivity : 0 ≤ Real.exp 12 * (2 * J))).trans_eq
    (by ring)

/-- For `J ≥ 16` and a nonprincipal character `χ` of modulus `0 < q ≤ exp J`, the norm
of `Lχ(s)` is at most `6 exp(12) J` if `|Im s| ≤ exp J` and `|Re s - 1| ≤ 1/J`. -/
public theorem norm_LFunction_strip (hχ : χ ≠ 1) {J : ℝ} (hJ : 16 ≤ J)
    (hq : (q : ℝ) ≤ Real.exp J) (ht : |s.im| ≤ Real.exp J) (hs : |s.re - 1| ≤ 1 / J) :
    ‖χ.LFunction s‖ ≤ 6 * Real.exp 12 * J := by
  simpa [regular, hχ] using regular_strip χ hJ hq ht hs

private lemma exceptional_product {r : ℕ} [NeZero r] {ψ : DirichletCharacter ℂ r}
    (hc : χ.IsPrimitive) (hd : ψ.IsPrimitive) (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic)
    (hne : q ≠ r) {J u : ℝ} (hJ : 16 ≤ J) (hC : 6 * Real.exp 12 ≤ J)
    (hm : (q : ℝ) * r ≤ Real.exp J) (hu : 1 < u) (hu' : u - 1 ≤ 1 / J) :
    1 ≤ (1 + (u - 1)⁻¹) * ‖χ.LFunction u‖ * ‖ψ.LFunction u‖ * J ^ 2 := by
  let ρ := changeLevel (q.dvd_mul_right r) χ * changeLevel (r.dvd_mul_left q) ψ
  have hρ : ρ ≠ 1 := by
    intro h
    have he := eq_inv_of_mul_eq_one_left h
    rw [← map_inv, hψ.inv] at he
    exact hne ((conductor_eq_of_isPrimitive_changeLevel _ hc _ he).trans
      (conductor_changeLevel _ _ |>.trans hd))
  have hu₀ : 1 < (u : ℂ).re := hu
  have h := MetaMathlibExt.CyclicPowerSums.pair_prod χ ψ hχ hψ hu
  rw [← χ.LFunction_eq_LSeries hu₀, ← ψ.LFunction_eq_LSeries hu₀,
    ← ρ.LFunction_eq_LSeries hu₀] at h
  have hz : ‖riemannZeta u‖ ≤ 1 + (u - 1)⁻¹ := by
    rw [← LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))]
    exact norm_absolute_le _ hu₀
  have hr : ‖ρ.LFunction u‖ ≤ J ^ 2 := by
    refine (norm_LFunction_strip hρ hJ (by simpa using hm)
      (by simp [le_of_lt (Real.exp_pos J)]) ?_).trans ?_
    · rwa [ofReal_re, abs_of_pos (sub_pos.mpr hu)]
    rw [sq]
    exact mul_le_mul_of_nonneg_right hC (by linarith)
  exact h.trans (by gcongr)

/-- Let `J ≥ 16` and `J ≥ 6 exp(12)`. If two primitive quadratic characters have positive
moduli `q` and `r` at most `exp (J/2)` and both L-functions have norm strictly below
`J⁻⁸` at `1 + J⁻¹²`, then `q = r`. -/
public theorem exceptional_level_unique {r : ℕ} [NeZero r] {ψ : DirichletCharacter ℂ r}
    (hc : χ.IsPrimitive) (hd : ψ.IsPrimitive) (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic)
    {J : ℝ} (hJ : 16 ≤ J) (hC : 6 * Real.exp 12 ≤ J)
    (hq : (q : ℝ) ≤ Real.exp (J / 2)) (hr : (r : ℝ) ≤ Real.exp (J / 2))
    (hx : ‖χ.LFunction ((1 + 1 / J ^ 12 : ℝ) : ℂ)‖ < 1 / J ^ 8)
    (hy : ‖ψ.LFunction ((1 + 1 / J ^ 12 : ℝ) : ℂ)‖ < 1 / J ^ 8) : q = r := by
  by_contra hne
  have hj : 0 < J := by linarith
  have hj' : 1 ≤ J := by linarith
  have hm : (q : ℝ) * r ≤ Real.exp J := by
    have h := mul_le_mul hq hr (by positivity) (by positivity)
    rwa [← Real.exp_add, add_halves] at h
  have hu : 1 < 1 + 1 / J ^ 12 := lt_add_of_pos_right _ (by positivity)
  have hu' : 1 + 1 / J ^ 12 - 1 ≤ 1 / J := by
    rw [add_sub_cancel_left]
    exact one_div_le_one_div_of_le hj (le_self_pow₀ hj' (by decide))
  have h := exceptional_product hc hd hχ hψ hne hJ hC hm hu hu'
  rw [add_sub_cancel_left, show (1 / J ^ 12)⁻¹ = J ^ 12 by simp] at h
  have hh : 1 ≤ (1 + J ^ 12) * (1 / J ^ 8) * (1 / J ^ 8) * J ^ 2 := by
    exact h.trans (by gcongr)
  have h1 := one_le_pow₀ hj' (n := 12)
  have h2 : 2 * J ^ 12 < J ^ 14 := by
    rw [show (14 : ℕ) = 2 + 12 by decide, pow_add]
    exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  field_simp at hh
  linarith

private lemma deriv_strip (hχ : χ ≠ 1) {J : ℝ} (hJ : 16 ≤ J)
    (hC : 12 * Real.exp 12 ≤ J) (hq : (q : ℝ) ≤ Real.exp J)
    (ht : |s.im| + 1 ≤ Real.exp J) (hs : |s.re - 1| ≤ 1 / (2 * J)) :
    ‖deriv χ.LFunction s‖ ≤ J ^ 3 := by
  have hj : 0 < J := by linarith
  have hhalf : 1 / (2 * J) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine (norm_deriv_le_of_forall_mem_sphere_norm_le (C := 6 * Real.exp 12 * J)
    (by positivity : 0 < 1 / (2 * J)) (differentiable_LFunction hχ).diffContOnCl ?_).trans ?_
  · intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hi := (abs_im_le_norm (z - s)).trans hz.le
    have hr := (abs_re_le_norm (z - s)).trans hz.le
    rw [sub_im] at hi
    rw [sub_re] at hr
    refine norm_LFunction_strip hχ hJ hq ?_ ?_
    · rw [← sub_add_cancel z.im s.im]
      exact (abs_add_le ..).trans (by linarith)
    rw [show z.re - 1 = z.re - s.re + (s.re - 1) by ring]
    refine (abs_add_le ..).trans ((add_le_add hr hs).trans_eq ?_)
    field_simp
    ring
  rw [one_div, div_inv_eq_mul]
  calc
    _ = 12 * Real.exp 12 * J ^ 2 := by ring
    _ ≤ J * J ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    _ = _ := by ring

private lemma aux_strip (χ : DirichletCharacter ℂ q) {J : ℝ} (hJ : 16 ≤ J)
    (hC : 12 * Real.exp 12 ≤ J) (hq : (q : ℝ) ≤ Real.exp J)
    (ht : |s.im| ≤ Real.exp J) (hs : |s.re - 1| ≤ 1 / J)
    (h : χ = 1 → 1 / J ^ 28 ≤ |s.im|) : ‖χ.LFunction s‖ ≤ J ^ 32 := by
  have hj : 0 < J := by linarith
  have hj' : 1 ≤ J := by linarith
  have hreg : ‖regular χ s‖ ≤ J ^ 2 := by
    refine (regular_strip χ hJ hq ht hs).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos 12]) hj.le
  by_cases he : χ = 1
  · subst χ
    have hh : 1 / J ^ 28 ≤ ‖s - 1‖ := (h rfl).trans (by simpa using abs_im_le_norm (s - 1))
    have hp := lt_of_lt_of_le (by positivity : 0 < 1 / J ^ 28) hh
    have hne := sub_ne_zero.mp (norm_pos_iff.mp hp)
    have hsp : 0 < ‖s + 1‖ := by
      have ht := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hj'
      exact zero_lt_one.trans_le (normDen (by linarith [(abs_le.mp hs).1])).1
    rw [regular_one hne, norm_mul, norm_div, div_mul_eq_mul_div₀, div_le_iff₀ hsp] at hreg
    have hadd : ‖s + 1‖ ≤ ‖s - 1‖ + 2 := by
      simpa [show s + 1 - (s - 1) = 2 by ring, add_comm] using norm_le_norm_sub_add (s + 1) (s - 1)
    have hstep : ‖s - 1‖ + 2 ≤ J ^ 30 * ‖s - 1‖ := by
      have h1 := (div_le_iff₀ (by positivity : 0 < J ^ 28)).mp hh
      have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ hj' (n := 28)) hp.le
      rw [show (30 : ℕ) = 2 + 28 by decide, pow_add, mul_assoc]
      nlinarith [mul_le_mul_of_nonneg_right (show 3 ≤ J ^ 2 by nlinarith)
        (show 0 ≤ J ^ 28 * ‖s - 1‖ by positivity)]
    apply le_of_mul_le_mul_left _ hp
    refine hreg.trans ((mul_le_mul_of_nonneg_left (hadd.trans hstep) (sq_nonneg J)).trans_eq ?_)
    ring
  rw [regular, ite_eq_right he] at hreg
  exact hreg.trans (pow_le_pow_right₀ hj' (by decide))

private lemma right_line (χ : DirichletCharacter ℂ q) {J t : ℝ} (hJ : 16 ≤ J)
    (hC : 12 * Real.exp 12 ≤ J) (hq : (q : ℝ) ≤ Real.exp J) (ht : 2 * |t| ≤ Real.exp J)
    (he : χ.IsQuadratic → 1 / J ^ 28 ≤ |t|) :
    1 / J ^ 69 ≤ ‖χ.LFunction (1 + ((1 / J ^ 80 : ℝ) : ℂ) + I * t)‖ := by
  have hj : 0 < J := by linarith
  have hj' : 1 ≤ J := by linarith
  let x := 1 / J ^ 80
  have hx : 0 < x := by unfold x; positivity
  have hxp : x ≤ 1 / J := one_div_le_one_div_of_le hj (le_self_pow₀ hj' (by decide))
  have hu : ‖LFunctionTrivChar q (1 + (x : ℂ))‖ ≤ J ^ 81 := by
    refine (norm_absolute_le _ (by simpa using hx : 1 < (1 + (x : ℂ)).re)).trans ?_
    rw [add_re, one_re, ofReal_re, add_sub_cancel_left, show x⁻¹ = J ^ 80 by simp [x], pow_succ]
    nlinarith [one_le_pow₀ hj' (n := 80)]
  have hv : ‖(χ ^ 2).LFunction (1 + (x : ℂ) + 2 * I * t)‖ ≤ J ^ 32 := by
    apply aux_strip _ hJ hC hq
    · simpa [abs_mul] using ht
    · simpa [abs_of_pos hx] using hxp
    intro he'
    have hh := he (MulChar.isQuadratic_iff_sq_eq_one.mpr he')
    simpa [abs_mul] using (show 1 / J ^ 28 ≤ 2 * |t| by linarith [abs_nonneg t])
  have hp := χ.norm_LFunction_product_ge_one hx t
  simp only [norm_mul, norm_pow] at hp
  by_contra! hbad
  have h : 1 ≤ (J ^ 81) ^ 3 * (1 / J ^ 69) ^ 4 * J ^ 32 := by
    exact hp.trans (by gcongr)
  have heq : (J ^ 81) ^ 3 * (1 / J ^ 69) ^ 4 * J ^ 32 = 1 / J := by field_simp
  rw [heq] at h
  exact (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) (by linarith : 1 < J)).not_ge
    (by simpa using h)

private lemma move_bound (hχ : χ ≠ 1) {J : ℝ} (hJ : 16 ≤ J) (hC : 12 * Real.exp 12 ≤ J)
    (hq : (q : ℝ) ≤ Real.exp J) (ht : 2 * |s.im| ≤ Real.exp J)
    (hs : |s.re - 1| ≤ 1 / J ^ 80) {w : ℂ} (hw : ‖w - s‖ ≤ 1 / (4 * J)) :
    ‖χ.LFunction w‖ ≤ J ^ 3 * ‖w - s‖ + ‖χ.LFunction s‖ := by
  have hj : 0 < J := by linarith
  have hm : 4 * J ≤ J ^ 80 := le_trans (b := J ^ 2) (by nlinarith)
    (pow_le_pow_right₀ (by linarith) (by decide))
  have hn : 1 / (4 * J) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hb (z : ℂ) (hz : z ∈ Metric.closedBall s (1 / (4 * J))) :
      ‖deriv χ.LFunction z‖ ≤ J ^ 3 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre := (abs_re_le_norm _).trans hz
    have him := (abs_im_le_norm _).trans hz
    rw [sub_re] at hre
    rw [sub_im] at him
    refine deriv_strip hχ hJ hC hq ?_ ?_
    · have ha : |z.im| ≤ |z.im - s.im| + |s.im| := by
        simpa using abs_add_le (z.im - s.im) s.im
      linarith [Real.add_one_le_exp J]
    rw [show z.re - 1 = z.re - s.re + (s.re - 1) by ring]
    refine (abs_add_le ..).trans ((add_le_add hre
      (hs.trans (one_div_le_one_div_of_le (by positivity) hm))).trans_eq ?_)
    ring
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left
    ((convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ differentiable_LFunction hχ z) hb (Metric.mem_closedBall_self (by positivity))
      (by rwa [Metric.mem_closedBall, dist_eq_norm])) _)

/-- Let `χ ≠ 1` have modulus `0 < q ≤ exp J`, with `J ≥ 16` and `J ≥ 12 exp(12)`.
If `χ` is quadratic, assume `‖Lχ(1 + J⁻¹²)‖ ≥ J⁻⁸`. Then `‖Lχ(s)‖ ≥ J⁻⁷⁰` whenever
`2 |Im s| ≤ exp J` and `|Re s − 1| ≤ J⁻⁸⁰`. -/
public theorem norm_LFunction_lower (hχ : χ ≠ 1) {J : ℝ} (hJ : 16 ≤ J)
    (hC : 12 * Real.exp 12 ≤ J) (hq : (q : ℝ) ≤ Real.exp J)
    (ht : 2 * |s.im| ≤ Real.exp J) (hs : |s.re - 1| ≤ 1 / J ^ 80)
    (he : χ.IsQuadratic → 1 / J ^ 8 ≤ ‖χ.LFunction ((1 + 1 / J ^ 12 : ℝ) : ℂ)‖) :
    1 / J ^ 70 ≤ ‖χ.LFunction s‖ := by
  have hj : 0 < J := by linarith
  have hj' : 1 ≤ J := by linarith
  have hsmall : 3 * (1 / J ^ 12) ≤ 1 / (4 * J) := by
    rw [← mul_div_assoc, mul_one]
    have hh : 12 * J ≤ J ^ 12 := le_trans (b := J ^ 2) (by nlinarith)
      (pow_le_pow_right₀ hj' (by decide))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h80 := one_div_le_one_div_of_le (show 0 < J ^ 12 by positivity)
    (pow_le_pow_right₀ hj' (by decide : 12 ≤ 80))
  by_cases h : χ.IsQuadratic → 1 / J ^ 28 ≤ |s.im|
  · let w := 1 + ((1 / J ^ 80 : ℝ) : ℂ) + I * s.im
    have hw : ‖w - s‖ ≤ 2 * (1 / J ^ 80) := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      simp only [w, sub_re, sub_im, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im,
        mul_re, mul_im, I_re, I_im]
      simp only [mul_zero, zero_mul, zero_add, one_mul, sub_self, abs_zero, add_zero]
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2, abs_nonneg (s.re - 1)]
    have hm := move_bound hχ hJ hC hq ht hs
      (hw.trans (by linarith [show 0 ≤ 1 / J ^ 12 by positivity]))
    have hg : J ^ 3 * (2 * (1 / J ^ 80)) = 2 * (1 / J ^ 77) := by field_simp
    have h69 : 1 / J ^ 69 = J * (1 / J ^ 70) := by field_simp
    have hl := one_div_le_one_div_of_le (show 0 < J ^ 70 by positivity)
      (pow_le_pow_right₀ hj' (by decide : 70 ≤ 77))
    have hh := (right_line χ hJ hC hq ht h).trans hm
    have hm' := (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ J ^ 3)).trans_eq hg
    have hn : 0 ≤ 1 / J ^ 70 := by positivity
    linarith only [hl, hh, h69, hm', hn, mul_le_mul_of_nonneg_right hJ hn]
  push Not at h
  have hl := one_div_le_one_div_of_le (show 0 < J ^ 12 by positivity)
    (pow_le_pow_right₀ hj' (by decide : 12 ≤ 28))
  have hw : ‖((1 + 1 / J ^ 12 : ℝ) : ℂ) - s‖ ≤ 3 * (1 / J ^ 12) := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re, sub_im, ofReal_re, ofReal_im, zero_sub, abs_neg]
    have hh : |1 + 1 / J ^ 12 - s.re| ≤ 2 * (1 / J ^ 12) := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2, abs_nonneg (s.re - 1)]
    linarith [h.2]
  have hm := (he h.1).trans (move_bound hχ hJ hC hq ht hs (hw.trans hsmall))
  have hg : J ^ 3 * (3 * (1 / J ^ 12)) = 3 * (1 / J ^ 9) := by field_simp
  have h8 : 1 / J ^ 8 = J * (1 / J ^ 9) := by field_simp
  have h9 := one_div_le_one_div_of_le (show 0 < J ^ 9 by positivity)
    (pow_le_pow_right₀ hj' (by decide : 9 ≤ 70))
  have hm' := (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ J ^ 3)).trans_eq hg
  have hn : 0 ≤ 1 / J ^ 9 := by positivity
  linarith only [h9, hm, h8, hm', hn, mul_le_mul_of_nonneg_right hJ hn]

/-- Let `χ ≠ 1` have modulus `0 < q ≤ exp J`, with `J ≥ 16` and `J ≥ 12 exp(12)`.
If `χ` is quadratic, assume `‖Lχ(1 + J⁻¹²)‖ ≥ J⁻⁸`. For `2 |Im s| ≤ exp J` and
`|Re s − 1| ≤ J⁻⁸⁰`, the logarithmic derivative of `Lχ` at `s` has norm at most `J⁷³`. -/
public theorem logDerivative_strip (hχ : χ ≠ 1) {J : ℝ} (hJ : 16 ≤ J)
    (hC : 12 * Real.exp 12 ≤ J) (hq : (q : ℝ) ≤ Real.exp J)
    (ht : 2 * |s.im| ≤ Real.exp J) (hs : |s.re - 1| ≤ 1 / J ^ 80)
    (he : χ.IsQuadratic → 1 / J ^ 8 ≤ ‖χ.LFunction ((1 + 1 / J ^ 12 : ℝ) : ℂ)‖) :
    ‖-deriv χ.LFunction s / χ.LFunction s‖ ≤ J ^ 73 := by
  have hj : 0 < J := by linarith
  have hm : 2 * J ≤ J ^ 80 := le_trans (b := J ^ 2) (by nlinarith)
    (pow_le_pow_right₀ (by linarith) (by decide))
  have hd := deriv_strip hχ hJ hC hq (s := s) (by linarith [Real.add_one_le_exp J])
    (hs.trans (one_div_le_one_div_of_le (by positivity) hm))
  rw [norm_div, norm_neg]
  refine (div_le_div₀ (by positivity) hd (by positivity)
    (norm_LFunction_lower hχ hJ hC hq ht hs he)).trans_eq ?_
  field_simp

open scoped Topology

private lemma good_fixed (N : ℕ) :
    ∀ᶠ J : ℝ in atTop, ∀ q ∈ Icc 1 N, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      1 / J ^ 8 ≤ ‖χ.LFunction ((1 + 1 / J ^ 12 : ℝ) : ℂ)‖ := by
  refine (eventually_all_finset _).mpr fun q _ ↦ ?_
  refine eventually_all.mpr fun hq ↦ ?_
  refine eventually_all.mpr fun χ ↦ ?_
  by_cases hc : χ = 1
  · exact Eventually.of_forall fun _ h ↦ (h hc).elim
  have hs (k : ℕ) (hk : k ≠ 0) : Tendsto (fun J : ℝ ↦ 1 / J ^ k) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_pow_atTop hk).inv_tendsto_atTop
  have ht : Tendsto (fun J : ℝ ↦ ((1 + 1 / J ^ 12 : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa using ((hs 12 (by decide)).const_add 1).ofReal
  have hx := ((differentiable_LFunction hc).continuous.continuousAt.tendsto.comp ht).norm
  have hlt := (hs 8 (by decide)).eventually_lt hx
    (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hc))
  exact hlt.mono fun _ h _ ↦ h.le

private lemma large_factor {W d M q : ℕ} (hW : 0 < W) (hd : Squarefree d)
    (hdiv : q ∣ W * d) (hbig : W * primorial M < q) :
    ∃ e : ℕ, e.Prime ∧ M < e ∧ e ∣ q := by
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hdiv
  have hs := Squarefree.squarefree_of_dvd hv hd
  by_contra! hbad
  have hv' : v ∣ primorial M := by
    rw [← Nat.prod_primeFactors_of_squarefree hs,
      Nat.prod_primeFactors_dvd_iff (primorial_ne_zero M), primeFactors_primorial]
    intro p hp
    obtain ⟨hpr,hpv,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt fun h ↦
      hbad p hpr h (hpv.trans (dvd_mul_left v u)), hpr⟩
  exact hbig.not_ge (Nat.le_of_dvd (mul_pos hW (primorial_pos M)) (mul_dvd_mul hu hv'))

/-- Fix natural numbers `W > 0` and `M`. For each sufficiently large `J`, there exists a prime
`e > max W M` such that `‖Lχ(1 + J⁻¹²)‖ ≥ J⁻⁸` for every nonprincipal primitive quadratic
character `χ` of modulus `0 < q ≤ exp (J/2)` dividing `W * d` for some squarefree `d`
with `e ∤ d`. -/
public theorem eventually_exists_omitted_prime (W M : ℕ) (hW : 0 < W) :
    ∀ᶠ J : ℝ in atTop, ∃ e : ℕ, e.Prime ∧ max W M < e ∧
      ∀ (d q : ℕ) [NeZero q], Squarefree d → ¬e ∣ d → q ∣ W * d →
      (q : ℝ) ≤ Real.exp (J / 2) → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      χ.IsQuadratic → 1 / J ^ 8 ≤ ‖χ.LFunction ((1 + 1 / J ^ 12 : ℝ) : ℂ)‖ := by
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop (6 * Real.exp 12),
    good_fixed (W * primorial (max W M))] with J hJ hC hfix
  let Bad (q : ℕ) [NeZero q] := (q : ℝ) ≤ Real.exp (J / 2) ∧
    ∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧ χ ≠ 1 ∧ χ.IsQuadratic ∧
      ‖χ.LFunction ((1 + 1 / J ^ 12 : ℝ) : ℂ)‖ < 1 / J ^ 8
  by_cases hb : ∃ (q : ℕ) (_ : NeZero q), Bad q ∧ ∃ d : ℕ, Squarefree d ∧ q ∣ W * d
  · obtain ⟨q,hq,⟨hu,χ,hc,hn,ht,hx⟩,d,hd,hdiv⟩ := hb
    have hbig := lt_of_not_ge fun h ↦ hx.not_ge (hfix q (mem_Icc.mpr ⟨NeZero.pos q,h⟩) χ hn)
    obtain ⟨e,he,hl,hdv⟩ := large_factor hW hd hdiv hbig
    refine ⟨e,he,hl,?_⟩
    intro d' r hr _ hnd hdiv' hv ψ hc' _ ht'
    by_contra! hy
    have hqr := exceptional_level_unique hc hc' ht ht' hJ hC hu hv hx hy
    have hW' : ¬e ∣ W := fun h ↦ (lt_of_le_of_lt (le_max_left _ _) hl).not_ge (Nat.le_of_dvd hW h)
    exact hnd ((he.dvd_mul.mp ((hdv.trans (dvd_of_eq hqr)).trans hdiv')).resolve_left hW')
  obtain ⟨e,he,hep⟩ := Nat.exists_infinite_primes (max W M + 1)
  refine ⟨e,hep,he,?_⟩
  intro d q hq hd _ hdiv hu χ hc hn ht
  exact le_of_not_gt fun hx ↦ hb ⟨q,hq,⟨hu,χ,hc,hn,ht,hx⟩,d,hd,hdiv⟩

private lemma inverseSquareTail {T A : ℝ} (hT : 0 < T) (F : ℝ → ℂ)
    (h : ∀ t : ℝ, T < t → ‖F t‖ ≤ A / t ^ 2) :
    ‖∫ t in Set.Ioi T, F t‖ ≤ A / T := by
  have h2 : (-2 : ℝ) < -1 := by norm_num
  have hd := (integrableOn_Ioi_rpow_of_lt h2 hT).const_mul A
  refine (norm_integral_le_of_norm_le hd
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun t ht ↦ ?_)).trans_eq ?_
  · have ht' : 0 < t := hT.trans ht
    rw [Real.rpow_neg ht'.le, Real.rpow_two, ← div_eq_mul_inv]
    exact h t ht
  rw [integral_const_mul, integral_Ioi_rpow_of_lt h2 hT,
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  ring

private lemma cutVertical {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (F : ℝ → ℂ)
    (h : ∀ t : ℝ, T < |t| → ‖F t‖ ≤ A / t ^ 2) :
    ‖∫ t, F t‖ ≤ ‖∫ t in -T..T, F t‖ + 2 * (A / T) := by
  by_cases hi : Integrable F
  · have hr := inverseSquareTail hT F fun t ht ↦ h t (ht.trans_le (le_abs_self _))
    have hl := inverseSquareTail hT (fun t ↦ F (-t)) (A := A) fun t ht ↦ by
      simpa using h (-t) (by rw [abs_neg]; exact ht.trans_le (le_abs_self _))
    rw [integral_comp_neg_Ioi T F] at hl
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := -T) hi.integrableOn hi.integrableOn,
      ← intervalIntegral.integral_interval_add_Ioi (b := T) hi.integrableOn hi.integrableOn]
    exact (norm_add_le ..).trans ((add_le_add hl ((norm_add_le ..).trans
      (add_le_add le_rfl hr))).trans_eq (by ring))
  rw [integral_undef hi, norm_zero]
  positivity

private lemma rectangleBound {a b T L H : ℝ} (hab : a ≤ b) (hT : 0 < T) (F : ℂ → ℂ)
    (hf : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ T → DifferentiableAt ℂ F z)
    (hl : ∀ t : ℝ, |t| ≤ T → ‖F (a + t * I)‖ ≤ L)
    (hh : ∀ x t : ℝ, a ≤ x → x ≤ b → |t| = T → ‖F (x + t * I)‖ ≤ H) :
    ‖∫ t : ℝ in -T..T, F (b + t * I)‖ ≤ L * (2 * T) + 2 * (H * (b - a)) := by
  let P (x t : ℝ) : ℂ := x + t * I
  have he := integral_boundary_rect_eq_zero_of_differentiableOn F (P a (-T)) (P b T)
  simp only [P, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, zero_add, sub_zero, mul_one, add_zero, smul_eq_mul] at he
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith : -T ≤ T)] at he
  have hid := he (fun z hz ↦ (hf z hz.1.1 hz.1.2 (abs_le.mpr hz.2)).differentiableWithinAt)
  let V (x : ℝ) := ∫ t : ℝ in -T..T, F (x + t * I)
  let U (t : ℝ) := ∫ x : ℝ in a..b, F (x + t * I)
  have hV : ‖V a‖ ≤ L * (2 * T) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L) ?_).trans_eq ?_
    · intro t ht
      rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at ht
      exact hl t (abs_le.mpr ⟨ht.1.le,ht.2⟩)
    rw [abs_of_pos (by linarith : 0 < T - -T)]; ring
  have hU (t : ℝ) (ht : |t| = T) : ‖U t‖ ≤ H * (b - a) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := H) ?_).trans_eq ?_
    · intro x hx
      rw [Set.uIoc_of_le hab] at hx
      exact hh x t hx.1.le hx.2 ht
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  change U (-T) - U T + I * V b - I * V a = 0 at hid
  have hv : I * V b = I * V a - (U (-T) - U T) := by linear_combination hid
  change ‖V b‖ ≤ _
  rw [← one_mul ‖V b‖, ← norm_I, ← norm_mul, hv]
  have hv' : ‖I * V a‖ ≤ L * (2 * T) := by simpa [norm_mul] using hV
  exact (norm_sub_le ..).trans ((add_le_add hv' ((norm_sub_le ..).trans
    (add_le_add (hU _ (by simp [hT.le])) (hU _ (abs_of_pos hT))))).trans_eq (by ring))

private lemma mellin_shift {Y a b T A B : ℝ} (hY : 1 ≤ Y) (ha : 1 / 2 ≤ a)
    (hab : a ≤ b) (hT : 0 < T) (hA : 0 ≤ A) (hB : 0 ≤ B) (G : ℂ → ℂ)
    (hf : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ T →
      DifferentiableAt ℂ G z ∧ ‖G z‖ ≤ A)
    (hg : ∀ z : ℂ, z.re = b → ‖G z‖ ≤ B) :
    ‖mellinInv b (fun z ↦ G z * (z ^ 2)⁻¹) (1 / Y)‖ ≤
      4 * (Y ^ a * A) * (2 * T) + 2 * (Y ^ b * A / T ^ 2 * (b - a)) + 2 * (Y ^ b * B / T) := by
  let F (z : ℂ) := ((1 / Y : ℝ) : ℂ) ^ (-z) * (G z * (z ^ 2)⁻¹)
  have hy : 0 < Y := by linarith
  have hn (z : ℂ) : ‖F z‖ = Y ^ z.re * ‖G z‖ / ‖z‖ ^ 2 := by
    simp only [F, norm_mul, norm_inv, norm_pow]
    rw [norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < 1 / Y), neg_re,
      Real.rpow_neg (by positivity : 0 ≤ 1 / Y), one_div, Real.inv_rpow hy.le, inv_inv,
      div_eq_mul_inv, mul_assoc]
  have hd (z : ℂ) (hz : a ≤ z.re) : 1 / 2 ≤ ‖z‖ := ha.trans (hz.trans (re_le_norm _))
  have hshift : ‖∫ t : ℝ in -T..T, F (b + t * I)‖ ≤
      4 * (Y ^ a * A) * (2 * T) + 2 * (Y ^ b * A / T ^ 2 * (b - a)) := by
    apply rectangleBound hab hT
    · intro z hz hu ht
      have hne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hd z hz))
      exact (differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast
        (by positivity : (1 / Y : ℝ) ≠ 0)))).mul
        ((hf z hz hu ht).1.mul ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hne)))
    · intro t ht
      let z : ℂ := a + t * I
      have hz : z.re = a := by simp [z]
      have hg' := (hf z hz.ge (hz.le.trans hab) (by simpa [z] using ht)).2
      rw [hn, show (a + (t : ℂ) * I).re = a from hz]
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 2) (hd z hz.ge) 2
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hg' (by positivity))
        (by norm_num : (0:ℝ) < (1 / 2) ^ 2) hsq).trans_eq (by ring)
    · intro x t hxa hxb ht
      let z : ℂ := x + t * I
      have hz : z.re = x := by simp [z]
      have hi : |z.im| = T := by simpa [z] using ht
      have hg' := (hf z (hxa.trans hz.ge) (hz.le.trans hxb) hi.le).2
      rw [hn]
      apply div_le_div₀ (by positivity) _ (by positivity)
        (pow_le_pow_left₀ hT.le (hi.ge.trans (abs_im_le_norm z)) 2)
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hY (hz.le.trans hxb)) hg'
        (norm_nonneg _) (by positivity)
  have htail (t : ℝ) (ht : T < |t|) : ‖F (b + t * I)‖ ≤ Y ^ b * B / t ^ 2 := by
    have hz : ((b : ℂ) + t * I).re = b := by simp
    rw [hn, hz, Complex.sq_norm, normSq_add_mul_I]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hg _ hz) (by positivity))
      (sq_pos_of_ne_zero (abs_pos.mp (hT.trans ht))) (le_add_of_nonneg_left (sq_nonneg _))
  unfold mellinInv
  simp only [smul_eq_mul, Complex.real_smul, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi))]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · exact (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  exact (cutVertical hT (by positivity : 0 ≤ Y ^ b * B) _ htail).trans (add_le_add hshift le_rfl)

open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg LSeriesSummable_vonMangoldt
  LSeries_vonMangoldt_eq_deriv_riemannZeta_div)
open scoped ComplexOrder

private noncomputable def twist (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  (fun n : ℕ ↦ χ n) * (fun n : ℕ ↦ (vonMangoldt n : ℂ))

omit [NeZero q] in
private lemma twist_norm (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : 1 < z.re) :
    ‖LSeries (twist χ) z‖ ≤ ‖deriv riemannZeta z.re / riemannZeta z.re‖ := by
  let f (n : ℕ) := (vonMangoldt n : ℂ)
  have hf := LSeriesSummable_vonMangoldt (s := (z.re : ℂ)) hz
  have hr : ‖LSeries f z.re‖ = ∑' n, ‖LSeries.term f z.re n‖ := by
    have he : LSeries f z.re = ((∑' n, ‖LSeries.term f z.re n‖ : ℝ) : ℂ) := by
      rw [ofReal_tsum]
      exact tsum_congr fun n ↦ eq_coe_norm_of_nonneg
        (LSeries.term_nonneg (show 0 ≤ f n from ⟨vonMangoldt_nonneg, rfl⟩) _)
    rw [he, Complex.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
  rw [show ‖deriv riemannZeta z.re / riemannZeta z.re‖ = ‖LSeries f z.re‖ by
    unfold f
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (z.re : ℂ)) hz, neg_div, norm_neg], hr]
  refine (norm_tsum_le_tsum_norm (χ.LSeriesSummable_twist_vonMangoldt hz).norm).trans ?_
  apply Summable.tsum_le_tsum _ (χ.LSeriesSummable_twist_vonMangoldt hz).norm hf.norm
  intro n
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ofReal_re]
  split
  · exact le_rfl
  simp only [Pi.mul_apply, norm_mul]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
    (by positivity)

private lemma log_twist_bound {J X Y a b T B : ℝ} (hχ : χ ≠ 1)
    (hJ : 16 ≤ J) (hC : 12 * Real.exp 12 ≤ J) (hq : (q : ℝ) ≤ Real.exp J)
    (ht : 2 * T ≤ Real.exp J) (hT : 0 < T)
    (he : χ.IsQuadratic → 1 / J ^ 8 ≤ ‖χ.LFunction ((1 + 1 / J ^ 12 : ℝ) : ℂ)‖)
    (hY : 1 ≤ Y) (hy : Y ≤ X) (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (hb : 1 < b)
    (hl : 1 - a ≤ 1 / J ^ 80) (hr : b - 1 ≤ 1 / J ^ 80)
    (hB : ‖deriv riemannZeta b / riemannZeta b‖ ≤ B) :
    ‖∑ n ∈ range (⌊X⌋₊ + 1), twist χ n * logWeight Y n‖ ≤
      4 * (X ^ a * J ^ 73) * (2 * T) + 2 * (X ^ b * J ^ 73 / T ^ 2 * (b - a)) +
      2 * (X ^ b * B / T) := by
  have hj : 0 < J := by linarith
  have hB' := (norm_nonneg _).trans hB
  have hy' : 0 < Y := by linarith
  have hb' : 1 < (b : ℂ).re := hb
  have hp : 0 < a := by linarith
  have hab : a ≤ b := by linarith
  let G (z : ℂ) := -deriv χ.LFunction z / χ.LFunction z
  have hg (z : ℂ) (hz : z.re = b) : LSeries (twist χ) z = G z := by
    have h := hb.trans_eq hz.symm
    unfold G twist
    rw [χ.LSeries_twist_vonMangoldt_eq h, χ.deriv_LFunction_eq_deriv_LSeries h,
      χ.LFunction_eq_LSeries h]
  have hmain : ∑ n ∈ range (⌊X⌋₊ + 1), twist χ n * logWeight Y n =
      mellinInv b (fun z ↦ G z * (z ^ 2)⁻¹) (1 / Y) := by
    rw [← sum_subset (range_mono (Nat.succ_le_succ (Nat.floor_mono hy))) (by
      intro n _ hn
      have hlt := Nat.lt_of_floor_lt (Nat.lt_of_succ_le (not_lt.mp (mt mem_range.mpr hn)))
      simp [logWeight, max_eq_left (sub_nonpos.mpr (Real.log_le_log hy' hlt.le))]),
      logWeight_sum_eq_mellinInv (f := twist χ) (σ := b) (by linarith) hy'
        (χ.LSeriesSummable_twist_vonMangoldt hb')]
    unfold mellinInv
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [hg ((b : ℂ) + t * I) (by simp)]
  rw [hmain]
  refine (mellin_shift hY ha hab hT (by positivity : 0 ≤ J ^ 73) hB' G ?_ ?_).trans ?_
  · intro z hza hzb hzt
    have hi : 2 * |z.im| ≤ Real.exp J := by linarith
    have hs : |z.re - 1| ≤ 1 / J ^ 80 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hn := norm_LFunction_lower hχ hJ hC hq hi hs he
    have hne := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hn)
    have hd := differentiable_LFunction hχ
    exact ⟨(hd.deriv z).neg.div (hd z) hne, logDerivative_strip hχ hJ hC hq hi hs he⟩
  · intro z hz
    rw [← hg z hz]
    exact (twist_norm χ (hb.trans_eq hz.symm)).trans (by rwa [hz])
  have hu : 0 < b := by linarith
  have hw := sub_nonneg.mpr hab
  gcongr

/-- Let `χ ≠ 1` have modulus `0 < q ≤ exp J`, with `J ≥ 16` and `J ≥ 12 exp(12)`.
If `χ` is quadratic, assume `‖Lχ(1 + J⁻¹²)‖ ≥ J⁻⁸`. For `X ≥ 4`, take `0 < 2T ≤ exp J`
and `1/2 ≤ a ≤ 1 < b` with `1 − a ≤ J⁻⁸⁰` and `b − 1 ≤ J⁻⁸⁰`. If `‖ζ′(b) / ζ(b)‖ ≤ B`,
the norm of the triangle-weighted von Mangoldt twist by `χ` is at most
`4 (4 Xᵃ J⁷³ (2T) + 2 Xᵇ J⁷³ (b − a) / T² + 2 Xᵇ B / T)`. -/
public theorem triangle_twist_bound {J X a b T B : ℝ} (hχ : χ ≠ 1)
    (hJ : 16 ≤ J) (hC : 12 * Real.exp 12 ≤ J) (hq : (q : ℝ) ≤ Real.exp J)
    (ht : 2 * T ≤ Real.exp J) (hT : 0 < T)
    (he : χ.IsQuadratic → 1 / J ^ 8 ≤ ‖χ.LFunction ((1 + 1 / J ^ 12 : ℝ) : ℂ)‖)
    (hX : 4 ≤ X) (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (hb : 1 < b)
    (hl : 1 - a ≤ 1 / J ^ 80) (hr : b - 1 ≤ 1 / J ^ 80)
    (hB : ‖deriv riemannZeta b / riemannZeta b‖ ≤ B) :
    ‖∑ n ∈ range (⌊X⌋₊ + 1), χ n * (vonMangoldt n : ℂ) * triangle X n‖ ≤
      4 * (4 * (X ^ a * J ^ 73) * (2 * T) + 2 * (X ^ b * J ^ 73 / T ^ 2 * (b - a)) +
        2 * (X ^ b * B / T)) := by
  let S (Y : ℝ) := ∑ n ∈ range (⌊X⌋₊ + 1), twist χ n * logWeight Y n
  have H (Y : ℝ) (h1 : 1 ≤ Y) (h2 : Y ≤ X) :=
    log_twist_bound hχ hJ hC hq ht hT he h1 h2 ha ha' hb hl hr hB
  have heq : (∑ n ∈ range (⌊X⌋₊ + 1), χ n * (vonMangoldt n : ℂ) * triangle X n) =
      S X - 2 * S (X / 2) + S (X / 4) := by
    unfold S
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    simp only [twist, Pi.mul_apply, triangle, ofReal_add, ofReal_sub, ofReal_mul, ofReal_ofNat]
    ring
  rw [heq]
  refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
  rw [norm_mul, norm_ofNat]
  unfold S
  linarith only [H X (by linarith) le_rfl, H (X / 2) (by linarith) (by linarith),
    H (X / 4) (by linarith) (by linarith)]

private lemma right_scale : ∀ᶠ L : ℝ in atTop,
    ‖deriv riemannZeta ((1 + 1 / L : ℝ) : ℂ) / riemannZeta ((1 + 1 / L : ℝ) : ℂ)‖ ≤ 2 * L := by
  obtain ⟨C, b, hb, h⟩ := MetaMathlibExt.exists_norm_logDeriv_riemannZeta_le_inv_norm_add
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop C,
    (tendsto_inv_atTop_zero.eventually (gt_mem_nhds hb))] with L hL hc hi
  have h₁ := h L⁻¹ 0 (by positivity) hi (by norm_num)
  simp only [ofReal_zero, zero_mul, add_zero, Complex.norm_of_nonneg (inv_nonneg.mpr hL.le),
    one_div, inv_inv] at h₁
  rw [one_div, ofReal_add, ofReal_one]
  exact h₁.trans (by linarith)

private lemma scale_bound {X L T J : ℝ} (hX : 4 ≤ X) (hL : 128 ≤ L) (hT : 1 ≤ T)
    (hJ : 16 ≤ J) (hj : J ^ 81 ≤ L) (hx : Real.log X = L) (ht : 2 * Real.log T ≤ J) :
    4 * (4 * (X ^ (1 - 1 / J ^ 80) * J ^ 73) * (2 * T) +
      2 * (X ^ (1 + 1 / L) * J ^ 73 / T ^ 2 * (1 + 1 / L - (1 - 1 / J ^ 80))) +
      2 * (X ^ (1 + 1 / L) * (2 * L) / T)) ≤ 128 * X * L / T := by
  have hX' : 0 < X := by linarith
  have ht' : 0 < T := by linarith
  have hl : 0 < L := by linarith
  have h1 : 1 ≤ J := by linarith
  have hj' : 0 < J := by linarith
  have h73 := (pow_le_pow_right₀ h1 (by decide : 73 ≤ 81)).trans hj
  have hleft : X ^ (1 - 1 / J ^ 80) ≤ X / T ^ 2 := by
    rw [Real.rpow_def_of_pos hX', mul_sub, mul_one, Real.exp_sub, Real.exp_log hX', hx]
    refine div_le_div_of_nonneg_left hX'.le (by positivity) ?_
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp, Real.log_pow]
    norm_num
    apply ht.trans
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_succ']
    exact hj
  have hright : X ^ (1 + 1 / L) ≤ 3 * X := by
    rw [Real.rpow_def_of_pos hX', mul_add, mul_one, Real.exp_add, Real.exp_log hX', hx,
      mul_one_div_cancel hl.ne', mul_comm]
    exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hX'.le
  have hw : 1 + 1 / L - (1 - 1 / J ^ 80) ≤ 2 := by
    have h80 := one_le_pow₀ h1 (n := 80)
    linarith [(div_le_one hl).mpr (show 1 ≤ L by linarith),
      (div_le_one (by positivity : 0 < J ^ 80)).mpr h80]
  have hw' : 0 ≤ 1 + 1 / L - (1 - 1 / J ^ 80) := by
    linarith [show 0 < 1 / L by positivity, show 0 < 1 / J ^ 80 by positivity]
  calc
    _ ≤ 4 * (4 * (X / T ^ 2 * L) * (2 * T) + 2 * (3 * X * L / T * 2) +
        2 * (3 * X * (2 * L) / T)) := by
      have hsq : T ≤ T ^ 2 := le_self_pow₀ hT (by decide)
      gcongr
    _ = _ := by field_simp; ring

/-- Fix `W > 0` and natural numbers `A`, `B`, and `M`. For every sufficiently large `X`,
there is a prime `e > max W M` such that the triangle-weighted von Mangoldt twist has
norm at most `X / (log X)^A` for every nonprincipal primitive character of positive level
`q ≤ (log X)^B` dividing some `W * d` with `d` squarefree and `e ∤ d`. -/
public theorem small_character_savings (A B W M : ℕ) (hW : 0 < W) :
    ∀ᶠ X : ℝ in atTop, ∃ e : ℕ, e.Prime ∧ max W M < e ∧
      ∀ (d q : ℕ) [NeZero q], Squarefree d → ¬e ∣ d → q ∣ W * d →
      (q : ℝ) ≤ Real.log X ^ B → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
        ‖∑ n ∈ range (⌊X⌋₊ + 1), χ n * (vonMangoldt n : ℂ) * triangle X n‖ ≤
          X / Real.log X ^ A := by
  let k := A + B + 4
  let J (X : ℝ) := 2 * (k : ℝ) * Real.log (Real.log X)
  have hk : 0 < (k : ℝ) := by unfold k; positivity
  have hlog := Real.tendsto_log_atTop
  have hj : Tendsto J atTop atTop := (hlog.comp hlog).const_mul_atTop (by positivity)
  have hpow : Tendsto (fun X ↦ J X ^ 81 / Real.log X) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 81 one_ne_zero).comp hlog
    have h' := h.const_mul ((2 * (k : ℝ)) ^ 81)
    rw [mul_zero] at h'
    refine h'.congr' (Eventually.of_forall fun X ↦ ?_)
    dsimp only [Function.comp_def, J]
    rw [one_mul, add_zero, mul_pow (2 * (k : ℝ)), mul_div_assoc]
  filter_upwards [eventually_ge_atTop 4, hlog.eventually_ge_atTop 128,
    hj.eventually_ge_atTop 16, hj.eventually_ge_atTop (12 * Real.exp 12),
    hpow.eventually (gt_mem_nhds zero_lt_one),
    hj.eventually (eventually_exists_omitted_prime W M hW), hlog.eventually right_scale]
    with X hX hL hJ hC h81 hom hZ
  let L := Real.log X
  let T := L ^ (A + 2)
  have hl : 0 < L := by unfold L; linarith
  have hl' : 1 ≤ L := by unfold L; linarith
  have hj' : 1 ≤ J X := by linarith
  have h81' : J X ^ 81 ≤ L := ((div_lt_one hl).mp h81).le
  have hT : 1 ≤ T := one_le_pow₀ hl'
  have ht : 2 * Real.log T ≤ J X := by
    unfold T J L
    rw [Real.log_pow, ← mul_assoc]
    have hle : A + 2 ≤ k := by unfold k; omega
    exact mul_le_mul_of_nonneg_right (by gcongr) (Real.log_nonneg hl')
  have hk' : Real.exp (J X / 2) = L ^ k := by
    rw [show J X / 2 = k * Real.log L by unfold J L; ring, Real.exp_nat_mul, Real.exp_log hl]
  have hq' : L ^ B ≤ Real.exp (J X / 2) := by
    rw [hk']; exact pow_le_pow_right₀ hl' (by unfold k; omega)
  have ht' : 2 * T ≤ Real.exp (J X) := by
    calc
      _ ≤ L * T := mul_le_mul_of_nonneg_right (by unfold L; linarith) (by linarith)
      _ = L ^ (A + 3) := (pow_succ' L (A + 2)).symm
      _ ≤ Real.exp (J X / 2) := by rw [hk']; exact pow_le_pow_right₀ hl' (by unfold k; omega)
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have ha : 1 / 2 ≤ 1 - 1 / J X ^ 80 := by
    have h2 : 2 ≤ J X ^ 80 := le_trans (by linarith : 2 ≤ J X) (le_self_pow₀ hj' (by decide))
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h2]
  have hb : 1 + 1 / L - 1 ≤ 1 / J X ^ 80 := by
    rw [add_sub_cancel_left]
    exact one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_right₀ hj' (by decide : 80 ≤ 81)).trans h81')
  obtain ⟨e,he,hem,hgood⟩ := hom
  refine ⟨e,he,hem,?_⟩
  intro d q hq hd hnd hdiv hsize χ hp hn
  have hqJ := hsize.trans hq'
  refine (triangle_twist_bound hn hJ hC (hqJ.trans (Real.exp_le_exp.mpr (by linarith))) ht'
    (by linarith) (hgood d q hd hnd hdiv hqJ χ hp hn) hX ha (sub_le_self _ (by positivity))
    (lt_add_of_pos_right _ (by positivity : 0 < 1 / L)) (by linarith) hb hZ).trans ?_
  refine (scale_bound hX hL hT hJ h81' rfl ht).trans ?_
  change 128 * X * L / L ^ (A + 2) ≤ X / L ^ A
  rw [pow_add]
  field_simp
  unfold L
  linarith

end MathlibExt.NumberTheory.PrimeClusters
