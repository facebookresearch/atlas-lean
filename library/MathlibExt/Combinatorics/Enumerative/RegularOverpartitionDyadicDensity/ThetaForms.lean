/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.QuadraticCharacter
public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.EulerTheta
public import MathlibExt.NumberTheory.ModularForms.TypeKEpsilon
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.ModularForms.QExpansion
import MathlibExt.NumberTheory.GlaisherPowerRecursion
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Modularity of products of signed theta series

Twice the sum over even indices minus the whole sum gives the alternating signs.
To compute the multiplier, translate the matrix so its bottom right entry is prime
when the bottom left entry is nonzero.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open UpperHalfPlane ModularForm CongruenceSubgroup Complex
open scoped MatrixGroups Manifold

/-- The difference of twice the theta sum at `8hz` and the theta sum at `2hz`. -/
@[expose] public noncomputable def signedTheta (h : ℕ) (z : ℂ) : ℂ :=
  2 * jacobiTheta (2 * ↑(4 * h : ℕ) * z) - jacobiTheta (2 * h * z)

private theorem signedTheta_period (h : ℕ) (z : ℂ) (n : ℤ) :
    signedTheta h (z + n) = signedTheta h z := by
  have hp : Function.Periodic jacobiTheta 2 := fun x => by rw [add_comm, jacobiTheta_two_add]
  have he (a : ℕ) : jacobiTheta (2 * a * (z + n)) = jacobiTheta (2 * a * z) := by
    rw [show 2 * (a : ℂ) * (z + n) = 2 * a * z + (↑a * n : ℤ) • (2 : ℂ) by
      rw [zsmul_eq_mul]; push_cast; ring]
    exact hp.zsmul _ _
  rw [signedTheta, he, he, signedTheta]

private theorem signed_at_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im) (b c : ℤ)
    (hbc : (b : ZMod p) * c = -1) (hn : (p : ℂ) + c * z ≠ 0)
    (he : z' = b / (p : ℂ) + z / (p * (p + c * z))) (h : ℕ) (hh : 0 < h)
    (hhp : (h : ZMod p) ≠ 0) (hc : 16 * (h : ℤ) ∣ c) :
    signedTheta h z' = (quadraticChar (ZMod p) h : ℂ) *
      (thetaFactor z (z * p / (p + c * z)) * squareSum (b : ZMod p)) * signedTheta h z := by
  have hb : (b : ZMod p) ≠ 0 := left_ne_zero_of_mul (hbc ▸ neg_ne_zero.mpr one_ne_zero)
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using ZMod.prime_ne_zero p 2 hp
  have h4 : (4 : ZMod p) = 2 ^ 2 := by norm_num
  have h4h : ((4 * h : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, h4]
    exact mul_ne_zero (pow_ne_zero _ h2) hhp
  have ht := theta_at_cusp hz hz' b c hbc hn he
  have hc4 : 4 * (h : ℤ) ∣ c := dvd_trans ⟨4, by ring⟩ hc
  have hc16 : 4 * (↑(4 * h : ℕ) : ℤ) ∣ c := by convert hc using 1; push_cast; ring
  rw [signedTheta, signedTheta, ht h hh hc4, ht (4 * h) (by positivity) hc16,
    squareSum_scale hp h4h hb, squareSum_scale hp hhp hb, Nat.cast_mul, Nat.cast_ofNat, h4,
    map_mul, quadraticChar_sq_one' h2, one_mul]
  ring

/-- Product of one signed theta factor with index `L` and `4m - 1` with index one. -/
@[expose] public noncomputable def thetaProduct (L m : ℕ) (z : ℂ) : ℂ :=
  signedTheta L z * signedTheta 1 z ^ (4 * m - 1)

private theorem product_at_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im) (b c : ℤ)
    (hbc : (b : ZMod p) * c = -1) (hn : (p : ℂ) + c * z ≠ 0)
    (he : z' = b / (p : ℂ) + z / (p * (p + c * z))) (L m : ℕ) (hm : 0 < m) (hL : 0 < L)
    (hpL : (L : ZMod p) ≠ 0) (hc : 16 * (L : ℤ) ∣ c) :
    thetaProduct L m z' = (quadraticChar (ZMod p) L : ℂ) *
      ((p + c * z) ^ (2 * m) * thetaProduct L m z) := by
  have hb : (b : ZMod p) ≠ 0 := left_ne_zero_of_mul (hbc ▸ neg_ne_zero.mpr one_ne_zero)
  let u := thetaFactor z (z * p / (p + c * z)) * squareSum (b : ZMod p)
  have hu : u ^ 4 = (p + c * z) ^ 2 := by
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    rw [show u = _ from rfl, mul_pow, squareSum_fourth hp hb,
      show 4 = 2 * 2 from rfl, pow_mul, thetaFactor_sq]
    field_simp
  have ht := signed_at_prime hp hz hz' b c hbc hn he
  have ht1 := ht 1 one_pos (by simp) (by simpa using dvd_trans (dvd_mul_right _ _) hc)
  simp only [Nat.cast_one, map_one, Int.cast_one, one_mul] at ht1
  rw [thetaProduct, thetaProduct, ht L hL hpL hc, ht1, mul_pow]
  have hpow : u * u ^ (4 * m - 1) = (p + c * z) ^ (2 * m) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), pow_mul, hu, ← pow_mul]
  rw [← hpow]
  dsimp only [u]
  ring

private theorem shift_to_prime {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : c ≠ 0) :
    ∃ (p : ℕ) (r : ℤ), 3 < p ∧ p.Prime ∧ (p : ℤ) = d + c * r := by
  have h : IsCoprime d c := ⟨a, -b, by linear_combination hdet⟩
  have hd : IsCoprime d (c.natAbs : ℤ) := Int.natCast_natAbs c ▸ h.abs_right
  obtain ⟨p, hp, hp', hcon⟩ := Nat.forall_exists_prime_gt_and_zmodEq 3
    (Int.natAbs_ne_zero.mpr hc) hd
  obtain ⟨r, hr⟩ := Int.natAbs_dvd.mp (Int.modEq_iff_dvd.mp hcon.symm)
  exact ⟨p, r, hp, hp', by linear_combination hr⟩

private theorem product_transform {N L m : ℕ} (hN : 16 * L ∣ N)
    (hL : 0 < L) (hm : 0 < m) (ε : DirichletCharacter ℤ N) (heven : ε (-1) = 1)
    (hε : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p.Coprime N →
      ε p = quadraticChar (ZMod p) L)
    {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : (c : ZMod N) = 0)
    (z z' : ℂ) (hz : 0 < z.im) (hz' : 0 < z'.im) (hn : (c : ℂ) * z + d ≠ 0)
    (he : z' = (a * z + b) / (c * z + d)) :
    thetaProduct L m z' = (ε d : ℂ) * ((c * z + d) ^ (2 * m) * thetaProduct L m z) := by
  have per (n : ℤ) : thetaProduct L m (z + n) = thetaProduct L m z := by
    rw [thetaProduct, signedTheta_period, signedTheta_period, thetaProduct]
  by_cases hzero : c = 0
  · subst c
    rw [mul_zero, sub_zero] at hdet
    have hu : IsUnit d := isUnit_of_dvd_one ⟨a, (mul_comm d a).trans hdet |>.symm⟩
    rcases Int.isUnit_iff.mp hu with rfl | rfl
    · simp only [mul_one] at hdet
      subst a
      simpa [he] using per b
    · have ha : a = -1 := by omega
      have hz'' : z' = z + ↑(-b : ℤ) := by rw [he, ha]; push_cast; ring
      rw [hz'', per, Int.cast_neg, Int.cast_one, heven, Int.cast_one, Int.cast_zero, zero_mul,
        zero_add, Int.cast_neg, Int.cast_one, pow_mul, neg_sq, one_pow, one_pow, one_mul, one_mul]
  obtain ⟨p, r, hp, hpr, hr⟩ := shift_to_prime hdet hzero
  let : Fact p.Prime := ⟨hpr⟩
  have hdp : (p : ZMod N) = d := by
    have hh := congrArg (Int.cast : ℤ → ZMod N) hr
    push_cast at hh
    simpa [hc] using hh
  have hcp : p.Coprime N := by
    rw [← ZMod.isUnit_iff_coprime, hdp]
    have hu : IsUnit ((a : ZMod N) * d) := by
      have hh := congrArg (Int.cast : ℤ → ZMod N) hdet
      push_cast at hh
      rw [hc, mul_zero, sub_zero] at hh
      rw [hh]
      exact isUnit_one
    exact isUnit_of_mul_isUnit_right hu
  have hpL : (L : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpr.coprime_iff_not_dvd.mp (hcp.of_dvd_right (dvd_trans (dvd_mul_left _ _) hN))
  have hd : a * (p : ℤ) - (a * r + b) * c = 1 := by rw [hr]; linear_combination hdet
  have hbc : (↑(a * r + b) : ZMod p) * c = -1 := by
    have eq := congrArg (Int.cast : ℤ → ZMod p) hd
    push_cast at eq ⊢
    rw [ZMod.natCast_self, mul_zero, zero_sub] at eq
    linear_combination -eq
  have hc' : 16 * (L : ℤ) ∣ c := dvd_trans (by exact_mod_cast hN)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
  have hden : (p : ℂ) + c * (z + ↑(-r : ℤ)) = c * z + d := by
    have eq := congrArg (Int.cast : ℤ → ℂ) hr
    push_cast at eq ⊢
    rw [eq]
    ring
  have he' : z' = ↑(a * r + b) / (p : ℂ) +
      (z + ↑(-r : ℤ)) / (p * (p + c * (z + ↑(-r : ℤ)))) := by
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    have hd' := congrArg (Int.cast : ℤ → ℂ) hd
    have hr' := congrArg (Int.cast : ℤ → ℂ) hr
    rw [hden, he]
    push_cast at hd' hr' ⊢
    field_simp [hn, show z * c + d ≠ 0 by rwa [mul_comm]]
    linear_combination (z - r) * hd' + (a * r + b) * hr'
  have hz0 : 0 < (z + ↑(-r : ℤ)).im := by simpa using hz
  have hp2 : p ≠ 2 := by omega
  rw [product_at_prime hp2 hz0 hz' (a * r + b) c hbc (hden ▸ hn) he' L m hm hL hpL hc',
    hden, per, ← hε p hp2 hcp, hdp]

/-- For `L = 3 * 2^α` with positive `α`, `16L ∣ N`, and positive `m`, the product with
`4m` factors transforms in weight `2m` on `Γ₀(N)` with an integer character. -/
public theorem thetaProduct_transform {α N m : ℕ} (hα : 0 < α)
    (hN : 16 * (3 * 2 ^ α) ∣ N) (hm : 0 < m) :
    ∃ ε : DirichletCharacter ℤ N, ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ z : ℍ,
      thetaProduct (3 * 2 ^ α) m ↑(γ • z) = (ε (γ 1 1 : ℤ) : ℂ) *
        (((γ 1 0 : ℤ) * (z : ℂ) + (γ 1 1 : ℤ)) ^ (2 * m) * thetaProduct (3 * 2 ^ α) m z) := by
  have hd : 24 ∣ N := dvd_trans ⟨2 * 2 ^ α, by ring⟩ hN
  obtain ⟨ε, he, hε⟩ := theta_character hd hα
  refine ⟨ε, fun γ hγ z => ?_⟩
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hn := denom_ne_zero γ z
  rw [ModularGroup.denom_apply] at hn
  refine product_transform hN (by positivity) hm ε he (fun p _ hp hc => ?_) hdet
    (Gamma0_mem.mp hγ) z ↑(γ • z : ℍ) z.im_pos (γ • z).im_pos hn ?_
  · simpa using hε p hp hc
  · rw [ModularGroup.sl_moeb, coe_smul_of_det_pos (by simp)]
    rfl

private theorem theta_high {z : ℂ} (hz : 1 ≤ z.im) : ‖jacobiTheta z‖ ≤ 3 := by
  have hb := norm_jacobiTheta_sub_one_le (show 0 < z.im by linarith)
  have hx : Real.exp (-Real.pi * z.im) ≤ 1 / 2 := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by nlinarith [Real.pi_gt_three]) (Real.add_one_le_exp _))
  have ht := norm_add_le (jacobiTheta z - 1) 1
  rw [sub_add_cancel, norm_one] at ht
  suffices 2 / (1 - Real.exp (-Real.pi * z.im)) * Real.exp (-Real.pi * z.im) ≤ 2 by
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  linarith

private theorem theta_bound {D : ℝ} (hD : 1 ≤ D) {z : ℂ} (hz : 0 < z.im)
    (hDz : 1 ≤ D * z.im) : ‖jacobiTheta z‖ ^ 2 ≤ 9 * D := by
  rcases le_total 1 z.im with h | h
  · nlinarith [theta_high h, norm_nonneg (jacobiTheta z)]
  let w : ℍ := ⟨(z.im : ℂ) * Complex.I, by simpa using hz⟩
  have hw : ‖(w : ℂ)‖ = z.im := by
    simp [w, Real.norm_eq_abs, abs_of_pos hz]
  have hn : ‖jacobiTheta z‖ ≤ ‖jacobiTheta w‖ := by
    let f (n : ℤ) := cexp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z)
    have hs : Summable f := by
      simpa [f, jacobiTheta₂_term] using (summable_jacobiTheta₂_term_iff 0 z).mpr hz
    refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
    have he : (∑' n, ‖f n‖ : ℝ) = (jacobiTheta w).re := by
      have hsw : Summable (fun n : ℤ => cexp (Real.pi * Complex.I * (n : ℂ) ^ 2 * w)) := by
        simpa [jacobiTheta₂_term] using (summable_jacobiTheta₂_term_iff 0 w).mpr w.im_pos
      rw [jacobiTheta, Complex.re_tsum hsw]
      refine tsum_congr fun n => ?_
      simp [f, w, norm_exp, exp_re, mul_re, mul_im, sq]
    rw [he]
    exact re_le_norm _
  have hsw : 1 ≤ (ModularGroup.S • w).im := by
    rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_S, normSq_eq_norm_sq, hw]
    have hi : w.im = z.im := by simp [w, UpperHalfPlane.im]
    rw [hi, le_div_iff₀ (by positivity)]
    nlinarith
  have hb := theta_high hsw
  have he : ‖jacobiTheta ↑(ModularGroup.S • w : ℍ)‖ ^ 2 = z.im * ‖jacobiTheta w‖ ^ 2 := by
    rw [jacobiTheta_S_smul, norm_mul, mul_pow, ← norm_pow, one_div,
      show ((2 : ℂ)⁻¹) = ((↑(2 : ℕ) : ℂ)⁻¹) by simp,
      Complex.cpow_nat_inv_pow _ (by decide), norm_mul, norm_neg, norm_I, one_mul, hw]
  have hb' : z.im * ‖jacobiTheta w‖ ^ 2 ≤ 9 := by
    rw [← he]
    nlinarith [norm_nonneg (jacobiTheta ↑(ModularGroup.S • w : ℍ))]
  calc
    _ ≤ ‖jacobiTheta w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn _
    _ ≤ D * z.im * ‖jacobiTheta w‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hDz
    _ ≤ 9 * D := by rw [mul_assoc, mul_comm 9]; gcongr

private theorem scale_im {z : ℂ} (hz : 0 < z.im) {a : ℕ} (ha : 0 < a) :
    z.im ≤ (2 * a * z).im := by
  simp only [mul_im, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
    zero_mul, add_zero]
  have : (1 : ℝ) ≤ a := by exact_mod_cast ha
  exact le_mul_of_one_le_left hz.le (by linarith)

private theorem signed_bound {D : ℝ} (hD : 1 ≤ D) {z : ℂ} (hz : 0 < z.im)
    (hDz : 1 ≤ D * z.im) {a : ℕ} (ha : 0 < a) : ‖signedTheta a z‖ ^ 2 ≤ 90 * D := by
  have hb (n : ℕ) (hn : 0 < n) : ‖jacobiTheta (2 * n * z)‖ ^ 2 ≤ 9 * D :=
    theta_bound hD (hz.trans_le (scale_im hz hn))
      (hDz.trans (mul_le_mul_of_nonneg_left (scale_im hz hn) (by linarith)))
  rw [signedTheta]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  rw [norm_mul, norm_ofNat]
  nlinarith [hb a ha, hb (4 * a) (by positivity),
    sq_nonneg (2 * ‖jacobiTheta (2 * ↑(4 * a : ℕ) * z)‖ - ‖jacobiTheta (2 * a * z)‖)]

/-- If the weight-`k` slash action of `γ T^n γ⁻¹` fixes a function on the upper half-plane,
then its slash by `γ`, composed with `ofComplex`, is periodic with period `n`. -/
public theorem periodic_slash_T {k : ℤ} {n : ℕ} {f : ℍ → ℂ} (γ : SL(2, ℤ))
    (h : f ∣[k] (γ * ModularGroup.T ^ (n : ℤ) * γ⁻¹) = f) :
    Function.Periodic ((f ∣[k] γ) ∘ ofComplex) (n : ℂ) := by
  have hm : (f ∣[k] γ) ∣[k] (ModularGroup.T ^ (n : ℤ)) = f ∣[k] γ := by
    rw [← SlashAction.slash_mul, ← inv_mul_cancel_right (γ * _) γ,
      SlashAction.slash_mul, h]
  rw [← Complex.ofReal_natCast]
  refine UpperHalfPlane.periodic_comp_ofComplex fun z => ?_
  have hs := congrFun hm z
  rw [SL_slash_apply, ModularGroup.denom_apply, modular_T_zpow_smul] at hs
  rw [ModularGroup.coe_T_zpow] at hs
  simpa using hs

private theorem reduce_strip {f : ℍ → ℂ} {N : ℕ} [NeZero N]
    (hp : Function.Periodic (f ∘ ofComplex) (N : ℂ))
    (z : ℍ) : ∃ w : ℍ, w.im = z.im ∧ |w.re| ≤ N ∧ f w = f z := by
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico
    (show 0 < (N : ℝ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) z.re 0
  have hi : ((z : ℂ) + n • (N : ℂ)).im = z.im := by simp [zsmul_eq_mul]
  let w : ℍ := ⟨_, hi ▸ z.im_pos⟩
  refine ⟨w, hi, ?_, ?_⟩
  · have hr : w.re = z.re + n • (N : ℝ) := by
      change ((z : ℂ) + n • (N : ℂ)).re = _
      simp [zsmul_eq_mul]
    rw [hr, abs_of_nonneg hn.1]
    simpa using hn.2.le
  · have he := hp.zsmul n z
    simp only [Function.comp_apply, ofComplex_apply, ofComplex_apply_of_im_pos
      (show 0 < ((z : ℂ) + n • (N : ℂ)).im from hi ▸ z.im_pos)] at he
    exact he

private theorem denom_lower (γ : SL(2, ℤ)) {z : ℍ} (hy : 1 ≤ z.im) : 1 ≤ ‖denom γ z‖ := by
  have hn := denom_ne_zero γ z
  rw [ModularGroup.denom_apply] at hn ⊢
  by_cases hc : γ 1 0 = 0
  · simp only [hc, Int.cast_zero, zero_mul, zero_add, Int.cast_ne_zero, norm_intCast] at hn ⊢
    exact_mod_cast Int.one_le_abs hn
  refine le_trans ?_ (abs_im_le_norm _)
  simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, abs_mul]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Int.one_le_abs hc)
    (hy.trans (le_abs_self _))

private theorem denom_upper (γ : SL(2, ℤ)) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℍ, 1 ≤ z.im → |z.re| ≤ N → ‖denom γ z‖ ≤ C * z.im := by
  let c := ‖((γ 1 0 : ℤ) : ℂ)‖
  let d := ‖((γ 1 1 : ℤ) : ℂ)‖
  have hw : 0 ≤ c * (N + 1) := by dsimp [c]; positivity
  have hd : 0 ≤ d := norm_nonneg _
  refine ⟨1 + c * (N + 1) + d, by linarith, fun z hy hx => ?_⟩
  have hz : ‖(z : ℂ)‖ ≤ (N + 1 : ℝ) * z.im := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    change |z.re| + |z.im| ≤ _
    rw [abs_of_pos z.im_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  rw [ModularGroup.denom_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hc : 0 ≤ c := norm_nonneg _
  change c * _ + d ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hz hc]

private theorem product_bound {L m : ℕ} (hL : 0 < L) (hm : 0 < m)
    {w : ℍ} {D : ℝ} (hD : 1 ≤ D) (hDw : 1 ≤ D * w.im) :
    ‖thetaProduct L m w‖ ≤ (90 * D) ^ (2 * m) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), thetaProduct, norm_mul,
    mul_pow, norm_pow, pow_right_comm ‖signedTheta 1 w‖, ← pow_mul (90 * D)]
  have h := signed_bound (a := 1) hD w.im_pos hDw one_pos
  refine le_trans (mul_le_mul (signed_bound hD w.im_pos hDw hL)
    (pow_le_pow_left₀ (sq_nonneg _) h _) (by positivity) (by positivity)) ?_
  rw [← pow_succ', Nat.sub_add_cancel (by omega), show 2 * m * 2 = 4 * m by omega]

private theorem bounded_slash {N L m : ℕ} [NeZero N] (hL : 0 < L) (hm : 0 < m)
    (γ : SL(2, ℤ)) (f : ℍ → ℂ) (hf : ∀ z : ℍ, f z = thetaProduct L m z)
    (hp : Function.Periodic ((f ∣[(↑(2 * m : ℕ) : ℤ)] γ) ∘ ofComplex) (N : ℂ)) :
    IsBoundedAtImInfty (f ∣[(↑(2 * m : ℕ) : ℤ)] γ) := by
  obtain ⟨C, hC, hu⟩ := denom_upper γ N
  refine isBoundedAtImInfty_iff.mpr ⟨(90 * C) ^ (2 * m), 1, fun z hz => ?_⟩
  obtain ⟨w, hi, hw, he⟩ := reduce_strip hp z
  have hy : 1 ≤ w.im := hi ▸ hz
  have hd := denom_lower γ hy
  have hd0 : 0 < ‖denom γ w‖ := by linarith
  have hDw : 1 ≤ C * ‖denom γ w‖ * (γ • w).im := by
    rw [ModularGroup.im_smul_eq_div_normSq, normSq_eq_norm_sq, ← mul_div_assoc,
      le_div_iff₀ (by positivity), one_mul, sq, mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (hu w hy hw) hd0.le
  have hb := product_bound hL hm (one_le_mul_of_one_le_of_one_le hC hd) hDw
  rw [← he, SL_slash_apply, hf, norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← mul_pow, mul_assoc]
  exact hb

private theorem product_holo {L : ℕ} (hL : 0 < L) (m : ℕ) :
    MDiff (fun z : ℍ => thetaProduct L m z) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  suffices DifferentiableOn ℂ (thetaProduct L m) {z | 0 < z.im} from
    this.congr (fun z hz => by simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.coe_mk])
  intro z hz
  have ht (a : ℕ) (ha : 0 < a) :
      DifferentiableAt ℂ (fun w : ℂ => jacobiTheta (2 * a * w)) z := by
    have hi : 0 < (2 * a * z).im := lt_of_lt_of_le hz (scale_im hz ha)
    exact (differentiableAt_jacobiTheta hi).comp z (differentiableAt_id.const_mul _)
  have hs (a : ℕ) (ha : 0 < a) : DifferentiableAt ℂ (signedTheta a) z :=
    ((ht (4 * a) (by positivity)).const_mul 2).sub (ht a ha)
  exact ((hs L hL).mul ((hs 1 one_pos).pow _)).differentiableWithinAt

/-- For positive `α,m` and nonzero `N` divisible by `16 * (3 * 2^α)`, the product
with index `3 * 2^α` and `4m` factors defines a modular form of weight `2m` on `Γ₁(N)`
whose character is induced by an integer character at the same level. -/
public theorem thetaProduct_form {α N m : ℕ} [NeZero N] (hα : 0 < α)
    (hN : 16 * (3 * 2 ^ α) ∣ N) (hm : 0 < m) :
    ∃ (ε : DirichletCharacter ℤ N) (f : ModularForm (Gamma1 N) (↑(2 * m : ℕ) : ℤ)),
      HasNebentypus (ε.ringHomComp (Int.castRingHom ℂ)) f ∧
        ∀ z : ℍ, f z = thetaProduct (3 * 2 ^ α) m z := by
  obtain ⟨ε, hε⟩ := thetaProduct_transform hα hN hm
  let F : ℍ → ℂ := fun z => thetaProduct (3 * 2 ^ α) m z
  let k : ℤ := ↑(2 * m : ℕ)
  have inv (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 N) : F ∣[k] γ = F := by
    funext z
    have hd := ((Gamma1_mem N γ).mp hγ).2.1
    have hn := denom_ne_zero γ z
    rw [ModularGroup.denom_apply] at hn
    rw [SL_slash_apply, ModularGroup.denom_apply, zpow_neg, show k = _ from rfl, zpow_natCast]
    dsimp only [F]
    rw [hε γ (Gamma1_in_Gamma0 N hγ), hd, map_one, Int.cast_one, one_mul]
    field_simp
  have hb (γ : SL(2, ℤ)) : IsBoundedAtImInfty (F ∣[k] γ) := by
    refine bounded_slash (N := N) (L := 3 * 2 ^ α) (by positivity) hm γ F (fun z => rfl)
      (periodic_slash_T γ (inv _ ?_))
    have hT : ModularGroup.T ^ (N : ℤ) ∈ CongruenceSubgroup.Gamma N := by
      simpa using ModularGroup_T_pow_mem_Gamma (N : ℤ) (N : ℤ) dvd_rfl
    obtain ⟨ha, _, hc, hd⟩ := Gamma_mem.mp ((Gamma_normal N).conj_mem _ hT γ)
    exact (Gamma1_mem _ _).mpr ⟨ha, hd, hc⟩
  let f : ModularForm (Gamma1 N) k := {
    toFun := F
    slash_action_eq' := by
      rintro _ ⟨γ, hγ, rfl⟩
      exact inv γ hγ
    holo' := product_holo (L := 3 * 2 ^ α) (by positivity) m
    bdd_at_cusps' := fun hc =>
      (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range ..))).mpr
        (fun γ _ => hb γ) }
  refine ⟨ε, f, fun γ hγ z => ?_, fun _ => rfl⟩
  change F (γ • z) = (ε (γ 1 1 : ℤ) : ℂ) * (_ ^ (↑(2 * m : ℕ) : ℤ) * F z)
  rw [zpow_natCast]
  exact hε γ hγ z

open PowerSeries
local notation "𝕢" => Function.Periodic.qParam
local notation "S" => rescale (-1 : ℤ) squareThetaSeries
local notation "liftQ" => PowerSeries.map (Int.castRingHom ℂ)

private theorem sum_squares (z : ℍ) (a : ℕ) (ha : 0 < a) :
    HasSum (fun n : ℕ => (if n = 0 then (1 : ℂ) else 2) * (𝕢 1 z ^ a) ^ (n ^ 2))
      (jacobiTheta (2 * a * z)) := by
  have hs := (hasSum_nat_jacobiTheta (z.im_pos.trans_le (scale_im z.im_pos ha))).mul_left 2
  rw [mul_div_cancel₀ _ (two_ne_zero' ℂ)] at hs
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  simp only [ite_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero, mul_one]
  refine hs.congr_fun fun n => ?_
  rw [ite_eq_right n.succ_ne_zero, Function.Periodic.qParam, ← pow_mul, ← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

private theorem sum_signed (z : ℍ) (a : ℕ) (ha : 0 < a) :
    HasSum (fun n : ℕ => ((coeff n S : ℤ) : ℂ) * (𝕢 1 z ^ a) ^ n) (signedTheta a z) := by
  let f (n : ℕ) := (if n = 0 then (1 : ℂ) else 2) * (𝕢 1 z ^ a) ^ (n ^ 2)
  have hE : HasSum (fun n => if Even n then f n else 0) (jacobiTheta (2 * ↑(4 * a : ℕ) * z)) := by
    have hi : Function.Injective (fun n : ℕ => 2 * n) := fun _ _ => Nat.mul_left_cancel (by decide)
    refine (hi.hasSum_iff ?_).mp ?_
    · intro n hn
      refine ite_eq_right fun h => hn ?_
      obtain ⟨m, hm⟩ := even_iff_two_dvd.mp h
      exact ⟨m, hm.symm⟩
    refine (sum_squares z (4 * a) (by positivity)).congr_fun fun n => ?_
    dsimp only [Function.comp_apply, f]
    rw [ite_eq_left (even_two_mul n), mul_pow, ← pow_mul, ← pow_mul,
      show a * (2 ^ 2 * n ^ 2) = 4 * a * n ^ 2 by ring]
    simp
  rw [signedTheta]
  refine ((Nat.pow_left_injective (by decide : 2 ≠ 0)).hasSum_iff ?_).mp ?_
  · intro n hn
    have h : ¬IsSquare n := fun ⟨x, hx⟩ => hn ⟨x, (sq x).trans hx.symm⟩
    have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact h IsSquare.zero)
    rw [coeff_rescale, coeff_squareThetaSeries_of_pos n hn0, ite_eq_right h, mul_zero,
      Int.cast_zero, zero_mul]
  refine ((hE.mul_left 2).sub (sum_squares z a ha)).congr_fun fun n => ?_
  dsimp only [Function.comp_apply, f]
  rw [coeff_rescale]
  by_cases hn : n = 0
  · simp [hn, coeff_squareThetaSeries_small.1]
    norm_num
  rw [coeff_squareThetaSeries_of_pos _ (by positivity), ite_eq_left (IsSquare.sq n),
    ite_eq_right hn]
  rcases Nat.even_or_odd n with he | ho
  · rw [ite_eq_left he, (he.pow_of_ne_zero two_ne_zero).neg_one_pow]
    push_cast
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), (ho.pow (n := 2)).neg_one_pow]
    push_cast
    ring

/-- If a complex power series sums at `q^a`, for positive `a`, its expansion
by `a` sums to the same value at `q`. -/
public theorem sum_expand {a : ℕ} (ha : a ≠ 0) (P : PowerSeries ℂ) {q v : ℂ}
    (h : HasSum (fun n => coeff n P * (q ^ a) ^ n) v) :
    HasSum (fun n => coeff n (expand a ha P) * q ^ n) v := by
  have hi : Function.Injective (fun n : ℕ => a * n) := fun _ _ =>
    Nat.mul_left_cancel (Nat.pos_of_ne_zero ha)
  refine (hi.hasSum_iff ?_).mp (h.congr_fun fun n => ?_)
  · intro n hn
    have hd : ¬a ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
    rw [coeff_expand, ite_eq_right hd, zero_mul]
  · dsimp only [Function.comp_apply]
    rw [coeff_expand_mul, pow_mul]

/-- If the series `P` sums to `f` at all upper-half-plane points for a positive
period `h`, then `P^r` sums to the pointwise power. This iterates
`ModularCurve.hasSum_qParam_mul`. -/
public theorem sum_power {h : ℝ} (hh : 0 < h) (P : PowerSeries ℂ) (f : ℍ → ℂ)
    (hf : ∀ z : ℍ, HasSum (fun n => coeff n P * 𝕢 h z ^ n) (f z)) (r : ℕ) (z : ℍ) :
    HasSum (fun n => coeff n (P ^ r) * 𝕢 h z ^ n) (f z ^ r) := by
  induction r generalizing z with
  | zero =>
    rw [pow_zero, pow_zero]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n => ?_
    by_cases hn : n = 0 <;> simp [coeff_one, hn]
  | succ r ih =>
    rw [pow_succ, pow_succ]
    exact ModularCurve.hasSum_qParam_mul h hh _ _ (fun w => f w ^ r) f ih hf z

/-- For positive `α,m`, nonzero `N` divisible by `16 * (3 * 2^α)`, and `4m = 2^s`,
the signed series with index `3 * 2^α` and `2^s` factors gives the width-one expansion
of a weight-`2m` form on `Γ₁(N)` with character induced by an integer character. -/
public theorem signedProduct_form {α N m s : ℕ} [NeZero N] (hα : 0 < α)
    (hN : 16 * (3 * 2 ^ α) ∣ N) (hm : 0 < m) (hs : 4 * m = 2 ^ s) :
    ∃ (ε : DirichletCharacter ℤ N) (f : ModularForm (Gamma1 N) (↑(2 * m : ℕ) : ℤ)),
      HasNebentypus (ε.ringHomComp (Int.castRingHom ℂ)) f ∧
        qExpansion 1 f = liftQ (signedProduct (3 * 2 ^ α) (by positivity) s) := by
  obtain ⟨ε, f, hε, hf⟩ := thetaProduct_form hα hN hm
  refine ⟨ε, f, hε, ?_⟩
  let L := 3 * 2 ^ α
  have hL : L ≠ 0 := by dsimp [L]; positivity
  have h1 (z : ℍ) : HasSum (fun n => coeff n (liftQ S) * 𝕢 1 z ^ n) (signedTheta 1 z) := by
    simpa only [pow_one, coeff_map, Int.coe_castRingHom] using sum_signed z 1 one_pos
  have h2 (z : ℍ) : HasSum (fun n => coeff n (expand L hL (liftQ S)) * 𝕢 1 z ^ n)
      (signedTheta L z) := by
    apply sum_expand
    simpa only [coeff_map, Int.coe_castRingHom] using sum_signed z L (Nat.pos_of_ne_zero hL)
  rw [signedProduct, map_mul, map_pow, map_expand]
  ext n
  symm
  refine ModularFormClass.qExpansion_coeff_unique (f := f)
    (c := fun i => coeff i (expand L hL (liftQ S) * liftQ S ^ (2 ^ s - 1)))
    one_pos (by simp) (fun z => ?_) n
  rw [hf, thetaProduct, hs]
  simpa only [smul_eq_mul] using ModularCurve.hasSum_qParam_mul 1 one_pos _ _
    (fun w => signedTheta L w) (fun w => signedTheta 1 w ^ (2 ^ s - 1)) h2
    (sum_power one_pos _ (fun w => signedTheta 1 w) h1 (2 ^ s - 1)) z

end MetaMathlibExt.RegularOverpartitionDyadicDensity
