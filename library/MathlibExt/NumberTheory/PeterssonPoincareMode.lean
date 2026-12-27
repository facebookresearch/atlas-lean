/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.Petersson
public import MathlibExt.NumberTheory.ModularForms.StripUnfolding
import MathlibExt.NumberTheory.ModularForms.RankinUnfoldingIdentity
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

/-!
# The Petersson pairing with a positive-mode Poincaré series

## References

* J. S. Milne, *Modular Functions and Modular Forms*, Theorem 4.33.
-/

namespace CuspForm
open MeasureTheory Set Complex UpperHalfPlane ModularGroup CongruenceSubgroup Matrix MetaMathlibExt
open scoped ENNReal MatrixGroups Real Pointwise ComplexConjugate ModularForm
private abbrev Γ := Gamma0 1
private abbrev C := GammaInfCosets Γ
private noncomputable abbrev rep (r : C) : SL(2, ℤ) := r.out.val
private noncomputable abbrev D := gammaFundamentalSet Γ
private noncomputable def seed (n : ℕ) (z : ℍ) := Function.Periodic.qParam 1 z ^ n

private lemma allmem (g : SL(2, ℤ)) : g ∈ Γ := by rw [Gamma0_mem]; exact Subsingleton.elim ..

private lemma sub : GammaInf ≤ Γ := fun g _ => allmem g

private lemma per : (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma0]; exact AddSubgroup.mem_zmultiples _

private lemma strans (n : ℕ) (z : ℍ) : seed n (T • z) = seed n z := by
  unfold seed; congr 1; rw [Function.Periodic.qParam, Function.Periodic.qParam]
  simp only [Complex.ofReal_one, div_one]; rw [modular_T_smul]
  change cexp (2 * π * Complex.I * (1 + (z : ℂ))) = _
  rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

private lemma Hperiod (w n : ℕ) (F : CuspForm Γ w) (z : ℍ) :
    petersson w (seed n) F (T • z) = petersson w (seed n) F z := by
  have h := SlashInvariantForm.slash_action_eqn F (SpecialLinearGroup.mapGL ℝ T)
    (show SpecialLinearGroup.mapGL ℝ T ∈ (Γ : Subgroup (GL (Fin 2) ℝ)) from ⟨T, allmem T, rfl⟩)
  have e := congrFun h z
  change ((⇑F ∣[(w : ℤ)] SpecialLinearGroup.mapGL ℝ T) z) = _ at e
  have H : (⇑F ∣[(w : ℤ)] SpecialLinearGroup.mapGL ℝ T) = ⇑F ∣[(w : ℤ)] T := by
    rw [ModularForm.SL_slash]; rfl
  rw [H, ModularForm.SL_slash_apply, ModularGroup.denom_apply, coe_T] at e
  simp only [sl_moeb, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, Int.cast_zero, zero_mul, Int.cast_one, zero_add, _root_.zpow_neg,
    zpow_natCast, one_pow, inv_one, mul_one] at e
  change F (T • z) = F z at e
  simp only [UpperHalfPlane.petersson, strans, im_T_smul, e]

private lemma unfoldSeries (H : ℍ → ℂ) (hc : Continuous H) (hp : ∀ z, H (T • z) = H z)
    (hi : IntegrableOn H strip) :
    IntegrableOn (fun z => ∑' r : C, H (rep r • z)) D ∧
      (∫ z in D, ∑' r : C, H (rep r • z)) = ∫ z in strip, H z := by
  let U := translatesOfFundamentalSet Γ
  let S (r : C) := rep r • D
  have meas (r : C) : NullMeasurableSet (S r) volume := by
    dsimp [S, D, gammaFundamentalSet]; rw [smul_set_iUnion]
    apply MeasurableSet.nullMeasurableSet
    exact MeasurableSet.iUnion fun i => by rw [smul_smul]; exact measurableSet_smul_fd _
  have lim : (∫⁻ z in D, ∑' r : C, ‖H (rep r • z)‖ₑ) = ∫⁻ z in strip, ‖H z‖ₑ := by
    simpa only [one_mul] using lintegral_gammaFundamentalSet_tsum_eq_strip sub
      (F := fun _ => 1) (G := fun z => ‖H z‖ₑ) measurable_const hc.measurable.eNorm
      (fun _ _ _ => rfl) (fun z => congrArg (‖·‖ₑ) (hp z))
  have m (r : C) : Measurable (fun z : ℍ => H (rep r • z)) :=
    hc.measurable.comp (measurable_const_smul _)
  have sm : ∑' r : C, ∫⁻ z in D, ‖H (rep r • z)‖ₑ ≠ ⊤ := by
    rw [← lintegral_tsum fun r => (m r).eNorm.aemeasurable, lim]
    exact hi.hasFiniteIntegral.ne
  have hu : IntegrableOn H U := by
    refine ⟨hc.aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_iff_eNorm]
    rw [(tiling_strip sub).2.2.1 (fun z => ‖H z‖ₑ) (fun z => congrArg (‖·‖ₑ) (hp z))]
    exact hi.hasFiniteIntegral
  constructor
  · refine ⟨(Measurable.tsum m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact (lintegral_mono fun z => eNorm_tsum_le_tsum_eNorm).trans_lt
      (lim.trans_lt hi.hasFiniteIntegral)
  rw [integral_tsum (fun r => (m r).aestronglyMeasurable) sm]
  calc _ = ∑' r : C, ∫ z in S r, H z := by
          apply tsum_congr; intro r; dsimp only [S]; rw [← Set.image_smul,
            (measurePreserving_smul (rep r) volume).setIntegral_image_emb
              (Homeomorph.smul (rep r) (α := ℍ)).measurableEmbedding]
       _ = ∫ z in U, H z :=
          (integral_iUnion_ae meas (pairwise_aedisjoint_translatesOfFundamentalSet sub) hu).symm
       _ = _ := (tiling_strip sub).2.2.2 _ hp

private lemma norm_seed (n : ℕ) (z : ℍ) : ‖seed n z‖ = Real.exp (-(2 * π * n) * z.im) := by
  rw [seed, norm_pow, Function.Periodic.norm_qParam, ← Real.exp_nat_mul]
  congr 1; rw [coe_im]; ring

private lemma integral_ok (j n : ℕ) (hn : 0 < n) (F : CuspForm Γ (2 * j + 4 : ℕ)) :
    IntegrableOn (fun z => UpperHalfPlane.petersson (2 * j + 4 : ℕ) (seed n) F z) strip := by
  let w := 2 * j + 4; let H := UpperHalfPlane.petersson (w : ℤ) (seed n) F
  let c := 2 * π * n; have hc : 0 < c := by dsimp [c]; positivity
  have sc : Continuous (seed n) :=
    ((Function.Periodic.continuous_qParam (h := 1)).comp continuous_coe).pow _
  have hH : Continuous H := petersson_continuous _ sc F.holo'.continuous
  obtain ⟨B, hB⟩ := CuspFormClass.exists_bound F
  have w2 : ((w : ℤ) : ℝ) / 2 = j + 2 := by dsimp [w]; push_cast; ring
  have bd (z : ℍ) : ‖H z‖ ≤ max B 0 * z.im ^ (j + 2) * Real.exp (-c * z.im) := by
    have h := hB z; change _ ≤ B / z.im ^ (((w : ℤ) : ℝ) / 2) at h
    rw [w2] at h
    have pow : z.im ^ ((j : ℝ) + 2) = z.im ^ (j + 2) := by norm_cast
    have h' : ‖F z‖ * z.im ^ (j + 2) ≤ max B 0 := by
      apply le_trans _ (le_max_left B 0); apply (le_div_iff₀ (by positivity)).mp
      simpa [pow] using h
    dsimp only [H, UpperHalfPlane.petersson]
    simp only [norm_mul, norm_conj, norm_real,
      Real.norm_of_nonneg z.im_pos.le, norm_seed, zpow_natCast, norm_pow]
    have split : z.im ^ w = z.im ^ (j + 2) * z.im ^ (j + 2) := by
      rw [← pow_add]; congr 1; dsimp [w]; omega
    rw [split]; dsimp only [c]
    nlinarith [mul_le_mul_of_nonneg_right h'
      (show 0 ≤ z.im ^ (j + 2) * Real.exp (-(2 * π * n) * z.im) by positivity)]
  refine ⟨hH.aestronglyMeasurable, ?_⟩
  change (∫⁻ z in strip, ‖H z‖ₑ) < ⊤
  rw [lintegral_strip_eq_iterated_of_continuous hH.eNorm]
  have int : IntegrableOn (fun y : ℝ => max B 0 * (y ^ (j : ℝ) * Real.exp (-c * y))) (Ioi 0) := by
    simpa [IntegrableOn] using (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (j : ℝ)) (p := 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) j]) one_pos hc).const_mul (max B 0)
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi (fun y hy => ?_)) int.lintegral_lt_top
  have hy' : 0 < y := hy
  calc
       _ ≤ ∫⁻ _ : ℝ in Ioc 0 1, ENNReal.ofReal (max B 0 * (y ^ (j : ℝ) * Real.exp (-c * y))) := by
            apply lintegral_mono; intro x
            let z := ofComplex ((x : ℂ) + y * Complex.I)
            have zy : z.im = y := by
              dsimp [z]; rw [ofComplex_apply_of_im_pos (by simpa using hy')]; simp
            change ENNReal.ofReal (y ^ (-2 : ℝ)) * ‖H z‖ₑ ≤ _
            rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]; apply ENNReal.ofReal_le_ofReal
            have hb := bd z; rw [zy] at hb
            calc _ ≤ y ^ (-2 : ℝ) * (max B 0 * y ^ (j + 2) * Real.exp (-c * y)) :=
                   mul_le_mul_of_nonneg_left hb (by positivity)
                 _ = _ := by
                   rw [Real.rpow_natCast, Real.rpow_neg hy'.le, Real.rpow_two, pow_add]
                   field_simp
       _ = _ := by simp

private lemma stripValue (j n : ℕ) (hn : 0 < n) (F : CuspForm Γ (2 * j + 4 : ℕ)) :
    (∫ z in strip, UpperHalfPlane.petersson (2 * j + 4 : ℕ) (seed n) F z) =
      ((2 * j + 2).factorial : ℂ) / (4 * π * n : ℂ) ^ (2 * j + 3) * (qExpansion 1 F).coeff n := by
  let w := 2 * j + 4; let m := 2 * j + 2; let c := 4 * π * n
  have hc : (0 : ℝ) < c := by dsimp [c]; positivity
  let f (z : ℂ) := F (ofComplex z)
  let Q := Function.Periodic.qParam 1
  let H (z : ℂ) := conj (Q z ^ n) * f z * (z.im : ℂ) ^ w
  have hh (z : ℍ) : H z = UpperHalfPlane.petersson (w : ℤ) (seed n) F z := by
    simp [H, Q, seed, UpperHalfPlane.petersson, f, zpow_natCast]
  have hi : IntegrableOn (fun z : ℍ => H z) strip := by
    simpa only [hh] using integral_ok j n hn F
  have EI := setIntegral_strip_eq_intervalIntegral hi
  rw [show (∫ z in strip, UpperHalfPlane.petersson (w : ℤ) (seed n) F z) =
      ∫ z in strip, H z from setIntegral_congr_fun measurableSet_strip (fun z _ => (hh z).symm), EI]
  let a := (qExpansion 1 F).coeff n
  have horiz (y : ℝ) (hy : 0 < y) : (∫ x in (0 : ℝ)..1, (y ^ (-2 : ℝ)) • H (x + y * Complex.I)) =
      ((y ^ m * Real.exp (-(c * y)) : ℝ) : ℂ) * a := by
    have coeff := ModularFormClass.qExpansion_coeff_eq_intervalIntegral F
      (by norm_num : (0 : ℝ) < 1) per n hy
    simp only [Complex.ofReal_one, one_div, inv_one, one_mul] at coeff
    change _ = _ * (qExpansion 1 F).coeff n; rw [coeff, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro x _
    let z : ℂ := x + y * Complex.I; have zy : z.im = y := by simp [z]
    have nz : Q z ^ n ≠ 0 := pow_ne_zero n (Function.Periodic.qParam_ne_zero (h := 1) z)
    have hnorm : ‖Q z ^ n‖ ^ 2 = Real.exp (-(c * y)) := by
      rw [norm_pow, Function.Periodic.norm_qParam, ← Real.exp_nat_mul, ← Real.exp_nat_mul, zy]
      congr 1; dsimp [c]; ring
    have phase : conj (Q z ^ n) = (↑(Real.exp (-(c * y))) : ℂ) * (Q z ^ n)⁻¹ := by
      rw [← hnorm, Complex.sq_norm, ← Complex.mul_conj, mul_comm (Q z ^ n), mul_assoc,
        mul_inv_cancel₀ nz, mul_one]
    have fz : f z = F ⟨x + y * Complex.I, by simpa using hy⟩ := by
      dsimp only [f, z]; rw [ofComplex_apply_of_im_pos (by simpa using hy)]
    change (y ^ (-2 : ℝ)) • (conj (Q z ^ n) * f z * (z.im : ℂ) ^ w) = _
    rw [phase, zy, fz, Real.rpow_neg hy.le, Real.rpow_two, Complex.real_smul]; push_cast
    have wrel : w = m + 2 := by dsimp [m, w]
    rw [wrel, pow_add]; change _ = _ * ((Q z ^ n)⁻¹ * _); field_simp [ofReal_ne_zero.mpr hy.ne', nz]
  calc _ = ∫ y in Ioi (0 : ℝ), ((y ^ m * Real.exp (-(c * y)) : ℝ) : ℂ) * a :=
          setIntegral_congr_fun measurableSet_Ioi horiz
       _ = (((1 / c) ^ (m + 1) * m.factorial : ℝ) : ℂ) * a := by
          rw [integral_mul_const]; apply congrArg (· * a)
          have ie := integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
            (𝕜 := ℂ) (f := fun y : ℝ => y ^ m * Real.exp (-(c * y)))
          refine ie.trans (congrArg Complex.ofReal ?_)
          have v := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := c)
            (by positivity) hc
          change (∫ t : ℝ in Ioi 0, t ^ m * Real.exp (-(c * t))) = _
          simp only [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at v
          simpa only [← Nat.cast_succ, Real.rpow_natCast] using v
       _ = _ := by dsimp only [a, c, m]; push_cast; rw [div_pow]; ring

private lemma termSum (j n : ℕ) (z : ℍ) :
    Summable (fun r : C => ‖((seed n) ∣[((2 * j + 4 : ℕ) : ℤ)] rep r) z‖) := by
  let k := j + 2; let s := (k : ℂ)
  have h : 1 < s.re := by dsimp [s, k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  have S := (summable_norm_oggTerm z.im_pos h).comp_injective
    (Subtype.val_injective.comp (cosetToPair_bijective 1).injective)
  have bound : Summable (fun r : C => (rep r • z).im ^ k) := S.congr (fun r => by
    change ‖oggTerm z s (normPair (bottomRow (rep r)))‖ = _
    rw [oggTerm_normPair, ← im_smul_cpow]
    simp only [s, cpow_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (rep r • z).im_pos.le])
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (bound.mul_right (z.im ^ k)⁻¹)
  intro r
  have hs : ‖seed n (rep r • z)‖ ≤ 1 := by
    rw [seed, norm_pow]
    exact pow_le_one₀ (norm_nonneg _)
      ((Function.Periodic.norm_qParam_lt_one one_pos (rep r • z).im_pos).le)
  rw [ModularForm.SL_slash_apply, norm_mul, norm_zpow, _root_.zpow_neg, zpow_natCast]
  have im := ModularGroup.im_smul_eq_div_normSq (rep r) z
  rw [Complex.normSq_eq_norm_sq] at im
  rw [im, div_pow, ← pow_mul, show 2 * k = 2 * j + 4 by dsimp [k]; omega]
  have iz : z.im ^ k ≠ 0 := pow_ne_zero _ z.im_pos.ne'
  calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hs (by positivity)
       _ = _ := by rw [div_eq_mul_inv, one_mul]; field_simp [iz]

/-- **The Petersson pairing with a positive Poincaré mode extracts one Fourier coefficient.**
At full level and even weight $w\ge4$, the coset series for the nth mode converges absolutely
pointwise. Its unnormalized Petersson integral with a cusp form is $(w-2)!\,a_n/(4\pi n)^{w-1}$.
The pairing is conjugate-linear in its first argument, which is the Poincaré series; the equality is
proved without assuming the unfolding or the pairing formula.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf),
version 1.31, Definition 4.27, pp. 61–62, and Theorem 4.33, p. 64 (width one). -/
public theorem petersson_poincare_positive_mode_coefficient (j n : ℕ) (hn : 0 < n)
    (F : CuspForm (Gamma0 1) (2 * j + 4 : ℕ)) :
    let w : ℤ := (2 * j + 4 : ℕ)
    let q := fun z : ℍ => Function.Periodic.qParam 1 z ^ n
    let s := fun (r : GammaInfCosets (Gamma0 1)) => q ∣[w] ((r.out : Gamma0 1) : SL(2, ℤ))
    let P := fun z : ℍ => ∑' r, s r z
    (∀ z, Summable (fun r => ‖s r z‖)) ∧
      IntegrableOn (UpperHalfPlane.petersson w P F) (gammaFundamentalSet (Gamma0 1)) ∧
      (∫ z in gammaFundamentalSet (Gamma0 1), UpperHalfPlane.petersson w P F z) =
        ((2 * j + 2).factorial : ℂ) / (4 * π * n : ℂ) ^ (2 * j + 3) * (qExpansion 1 F).coeff n := by
  intro w q s P; refine ⟨termSum j n, ?_⟩
  let H := UpperHalfPlane.petersson w (seed n) F
  have sc : Continuous (seed n) := (Function.Periodic.continuous_qParam.comp continuous_coe).pow _
  have hc : Continuous H := petersson_continuous w sc F.holo'.continuous
  have terms (r : C) (z : ℍ) : conj (s r z) * F z * (z.im : ℂ) ^ w = H (rep r • z) := by
    have fix := SlashInvariantForm.slash_action_eqn F (SpecialLinearGroup.mapGL ℝ (rep r))
      (show _ ∈ (Γ : Subgroup (GL (Fin 2) ℝ)) from ⟨rep r, r.out.2, rfl⟩)
    have f' : (⇑F ∣[w] (rep r)) = ⇑F := by rw [ModularForm.SL_slash]; exact fix
    have e := petersson_slash_SL w (seed n) (⇑F) (rep r) z
    rw [f'] at e; exact e
  have val (z : ℍ) : UpperHalfPlane.petersson w P F z = ∑' r : C, H (rep r • z) := by
    change conj (∑' r, s r z) * F z * _ = _
    rw [Complex.conj_tsum, ← tsum_mul_right, ← tsum_mul_right]
    exact tsum_congr (fun r => terms r z)
  have unfolded := unfoldSeries H hc (Hperiod _ n F) (integral_ok j n hn F)
  have same : UpperHalfPlane.petersson w P F = fun z => ∑' r : C, H (rep r • z) := funext val
  rw [same]; exact ⟨unfolded.1, unfolded.2.trans (stripValue j n hn F)⟩
end CuspForm
