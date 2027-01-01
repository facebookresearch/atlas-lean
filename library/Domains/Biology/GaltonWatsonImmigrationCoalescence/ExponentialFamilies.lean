/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GaltonWatsonImmigrationCoalescence.LimitRatio
public import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Probability.Independence.Integration

/-!
# Squared shares after adding exponential families

For a Poisson family measure of shape `γ > 0` and rate `2 / s` with `s > 0`, the inner average
adds `j` mutually independent exponential family sizes of that same rate. The expected sum of
squared shares is then `(γ + 2j) / ((γ + j)(γ + j + 1))`, including when `j = 0`.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory ProbabilityTheory Real Set Filter

/-- Exponential tilting changes the rate from `a` to `a + t` and multiplies the mass by
`a / (a + t)`. This identity holds for arbitrary real test functions with totalized integrals. -/
public theorem expMeasure_tilt {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (g : ℝ → ℝ) :
    (∫ y, exp (-(t * y)) * g y ∂expMeasure a) = a / (a + t) * ∫ y, g y ∂expMeasure (a + t) := by
  have hp := add_pos_of_pos_of_nonneg ha ht
  rw [integral_expMeasure_eq_setIntegral ha, integral_expMeasure_eq_setIntegral hp,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  simp only [add_mul, neg_add, exp_add]
  field_simp [hp.ne']

private abbrev total {Θ : Type*} (ω : ℕ → Θ → ℝ) (j : ℕ) (x : Θ) := ∑ i : Fin j, ω i x
private abbrev squares {Θ : Type*} (ω : ℕ → Θ → ℝ) (j : ℕ) (x : Θ) := ∑ i : Fin j, (ω i x) ^ 2

variable {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ} [IsProbabilityMeasure Q]
    {a : ℝ} {ω : ℕ → Θ → ℝ} (hw : ∀ i, HasLaw (ω i) (expMeasure a) Q) (hi : iIndepFun ω Q)

omit [IsProbabilityMeasure Q] in
include hw in
private theorem total_nonneg (j : ℕ) : ∀ᵐ x ∂Q, 0 ≤ total ω j x := by
  have hp (i : ℕ) : ∀ᵐ x ∂Q, 0 ≤ ω i x := ((hw i).ae_iff (by fun_prop)).2
    (ae_nonneg_gammaMeasure 1 a)
  exact (ae_all_iff.mpr hp).mono fun x hx => Finset.sum_nonneg fun i _ => hx i

omit [IsProbabilityMeasure Q] in
include hw in
private theorem sq_int (ha : 0 < a) (j : ℕ) : Integrable (squares ω j) Q :=
  integrable_finsetSum _ fun i _ => (hw i).integrable_comp (integrable_pow_expMeasure ha 2)

omit [MeasurableSpace Θ] in
private theorem exp_total (j : ℕ) (t : ℝ) (x : Θ) :
    exp (-(t * total ω j x)) = ∏ i : Fin j, exp (-(t * ω i x)) := by
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]

omit [IsProbabilityMeasure Q] in
include hw hi in
private theorem exp_transforms (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    (∫ x, exp (-(t * total ω j x)) ∂Q) = (a / (a + t)) ^ j ∧
    (∫ x, exp (-(t * total ω j x)) * squares ω j x ∂Q) = (a / (a + t)) ^ j * (2 * j /
      (a + t) ^ 2) := by
  let z := a / (a + t)
  let cp := 2 / (a + t) ^ 2
  have hp : 0 < a + t := add_pos_of_pos_of_nonneg ha ht
  have hprob : IsProbabilityMeasure (expMeasure (a + t)) := isProbabilityMeasure_expMeasure hp
  have hfin : iIndepFun (fun i : Fin j => ω i) Q := hi.precomp (Fin.val_injective (n := j))
  have h0 (i : Fin j) : (∫ x, exp (-(t * ω i x)) ∂Q) = z := by
    refine ((hw i).integral_comp (f := fun x => exp (-(t * x))) (by fun_prop)).trans ?_
    simpa only [mul_one, integral_const, probReal_univ, one_smul] using
      expMeasure_tilt ha ht (fun _ => 1)
  have h2 (i : Fin j) : (∫ x, exp (-(t * ω i x)) * (ω i x) ^ 2 ∂Q) = cp * z := by
    refine ((hw i).integral_comp (f := fun x => exp (-(t * x)) * x ^ 2) (by fun_prop)).trans ?_
    rw [expMeasure_tilt ha ht, integral_sq_expMeasure hp, mul_comm]
  constructor
  · simp_rw [exp_total j t]
    rw [hfin.integral_fun_prod_comp (f := fun _ y => exp (-(t * y)))
      (fun i => (hw i).aemeasurable) (fun _ => by fun_prop)]
    simp only [h0, Finset.prod_const, Finset.card_univ, Fintype.card_fin, z]
  · have he (x : Θ) : exp (-(t * total ω j x)) * squares ω j x =
        ∑ i : Fin j, exp (-(t * total ω j x)) * (ω i x) ^ 2 := Finset.mul_sum ..
    simp_rw [he]
    rw [integral_finsetSum]
    · have each (i : Fin j) : (∫ x, exp (-(t * total ω j x)) * (ω i x) ^ 2 ∂Q) = cp * z ^ j := by
        let f (l : Fin j) (y : ℝ) := exp (-(t * y)) * (if l = i then y ^ 2 else 1)
        have hf (l : Fin j) : Measurable (f l) := by
          by_cases hl : l = i
          · simp only [f, ite_eq_left hl]; fun_prop
          · simp only [f, ite_eq_right hl, mul_one]; fun_prop
        have hh := hfin.integral_fun_prod_comp (f := f) (fun l => (hw l).aemeasurable)
          (fun l => (hf l).aestronglyMeasurable)
        have hprod (x : Θ) : (∏ l, f l (ω l x)) = exp (-(t * total ω j x)) * (ω i x) ^ 2 := by
          simp only [f, Finset.prod_mul_distrib, exp_total, Finset.prod_ite_eq', Finset.mem_univ,
            ite_true]
        have hav (l : Fin j) : (∫ x, f l (ω l x) ∂Q) = (if l = i then cp else 1) * z := by
          by_cases hl : l = i
          · simpa only [f, ite_eq_left hl] using h2 l
          · simpa only [f, ite_eq_right hl, mul_one, one_mul] using h0 l
        simp_rw [hprod, hav] at hh
        rw [Finset.prod_mul_distrib] at hh
        simpa using hh
      simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cp, z]
      ring
    · intro i _
      have hi2 := (hw i.val).integrable_comp (integrable_pow_expMeasure ha 2)
      have hm : AEMeasurable (total ω j) Q :=
        Finset.aemeasurable_fun_sum _ fun l _ => (hw l).aemeasurable
      apply hi2.mono'
        (((hm.const_mul t).neg.exp.mul ((hw i).aemeasurable.pow_const 2)).aestronglyMeasurable)
      filter_upwards [total_nonneg hw j] with x hx
      change ‖exp (-(t * total ω j x)) * (ω i x) ^ 2‖ ≤ (ω i x) ^ 2
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hx)))

private theorem scale_split {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (γ : ℝ) (j : ℕ) :
    ((a + t) / a) ^ (-(γ + j)) = ((a + t) / a) ^ (-γ) * (a / (a + t)) ^ j := by
  have hp := div_pos (add_pos_of_pos_of_nonneg ha ht) ha
  rw [neg_add, rpow_add hp, rpow_neg hp.le (j : ℝ), rpow_natCast, ← inv_pow, inv_div]

private theorem tilted_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {B : Ω → ℝ} (hB : AEMeasurable B P) (hb : ∀ᵐ x ∂P, 0 ≤ B x)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun x => exp (-(t * B x))) P := by
  refine Integrable.of_bound (hB.const_mul t).neg.exp.aestronglyMeasurable 1 ?_
  exact hb.mono fun x hx => (Real.norm_of_nonneg (exp_pos _).le).trans_le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hx)))

private theorem tilted_mark_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B A : Ω → ℝ} (hB : AEMeasurable B P) (hb : ∀ᵐ x ∂P, 0 ≤ B x) (hA : Integrable A P)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun x => exp (-(t * B x)) * A x) P := by
  refine hA.norm.mono' (((hB.const_mul t).neg.exp.mul hA.aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  change ‖exp (-(t * B x)) * A x‖ ≤ ‖A x‖
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hx)))

/-- With `j` surviving ancestors at the cut, the expected squared-share ratio after adding the
immigrant family measure has a closed form. No independence from the exponential variables
is imposed on `W`: `phi` already integrates over a fresh sample. -/
public theorem augmentedShare_integral {W : Θ → Measure ℝ} {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (hW : PoissonCountsOn Q W (gammaJumpIntensity (2 / s) γ) (Ioi 0))
    (hω : ∀ i, HasLaw (ω i) (expMeasure (2 / s)) Q) (hind : iIndepFun ω Q) (j : ℕ) :
    (∫ x, augmentedShare Q ω j (∫ r, r ∂W x) (∫ r : ℝ,
      r ^ 2 ∂W x) ∂Q) = (γ + 2 * j) / ((γ + j) * (γ + j + 1)) := by
  let r := 2 / s
  have hr : 0 < r := by dsimp [r]; positivity
  let M (x : Θ) := ∫ y, y ∂W x
  let H (x : Θ) := ∫ y : ℝ, y ^ 2 ∂W x
  let V := total ω j
  let U := squares ω j
  let A (z : Θ × Θ) := H z.1 + U z.2
  let B (z : Θ × Θ) := M z.1 + V z.2
  obtain ⟨hM, hMpos, hH⟩ := family_mass_integrable hW hs hγ.le
  have hU : Integrable U Q := sq_int hω hr j
  have hV : AEMeasurable V Q := Finset.aemeasurable_fun_sum _ fun i _ => (hω i).aemeasurable
  have hVp : ∀ᵐ x ∂Q, 0 ≤ V x := total_nonneg hω j
  have hA : Integrable A (Q.prod Q) := (hH.comp_fst Q).add (hU.comp_snd Q)
  have hB : AEMeasurable B (Q.prod Q) := hM.aemeasurable.comp_fst.add hV.comp_snd
  have hAn (z : Θ × Θ) : 0 ≤ A z := add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hBn : ∀ᵐ z ∂Q.prod Q, 0 ≤ B z := ((Measure.quasiMeasurePreserving_fst.ae hMpos).and
    (Measure.quasiMeasurePreserving_snd.ae hVp)).mono fun z hz => add_nonneg hz.1 hz.2
  have hd : 0 < γ + (j : ℝ) := by positivity
  have hc : 0 < γ + 2 * (j : ℝ) := by positivity
  have he := ratio_of_tilted_law (Q.prod Q) hA hB (ae_of_all _ hAn) hBn hr hd hc
  have hval : (∫ z, A z / B z ^ 2 ∂Q.prod Q) = (γ + 2 * j) / ((γ + j) * (γ + j + 1)) := by
    apply he
    intro t ht
    let E (x : Θ) := exp (-(t * M x))
    let D (x : Θ) := exp (-(t * V x))
    have hE : Integrable E Q := tilted_integrable hM.aemeasurable hMpos ht.le
    have hD : Integrable D Q := tilted_integrable hV hVp ht.le
    have hEH : Integrable (fun x => E x * H x) Q :=
      tilted_mark_integrable hM.aemeasurable hMpos hH ht.le
    have hDU : Integrable (fun x => D x * U x) Q := tilted_mark_integrable hV hVp hU ht.le
    have heq (z : Θ × Θ) : exp (-(t * B z)) * A z =
        (E z.1 * H z.1) * D z.2 + E z.1 * (D z.2 * U z.2) := by
      simp only [E, D, B, A, mul_add, neg_add, Real.exp_add]; ring
    simp_rw [heq]
    rw [integral_add (hEH.mul_prod hD) (hE.mul_prod hDU),
      integral_prod_mul (fun x => E x * H x) D, integral_prod_mul E (fun x => D x * U x)]
    have h0 : (∫ x, E x ∂Q) = ((r + t) / r) ^ (-γ) := family_mass_laplace hW hs hγ.le ht.le
    have h2 : (∫ x, E x * H x ∂Q) = ((r + t) / r) ^ (-γ) * (γ / (r + t) ^ 2) :=
      family_mass_tilted_sq hW hs hγ.le ht.le
    obtain ⟨hd0, hd2⟩ := exp_transforms hω hind hr ht.le j
    change _ = ((r + t) / r) ^ (-(γ + j)) * _
    rw [h0, h2, show (∫ x, D x ∂Q) = _ from hd0, show (∫ x, D x * U x ∂Q) = _ from hd2,
      scale_split hr ht.le]
    ring
  have hiR : Integrable (fun z => A z / B z ^ 2) (Q.prod Q) := by
    by_contra hn
    exact (div_pos hc (mul_pos hd (by linarith))).ne' (hval.symm.trans (integral_undef hn))
  rw [integral_prod _ hiR] at hval
  have hUeq (x : Θ) : U x = ∑ i ∈ Finset.range j, (ω i x) ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun i => (ω i x) ^ 2) _
  have hVeq (x : Θ) : V x = ∑ i ∈ Finset.range j, ω i x :=
    Fin.sum_univ_eq_sum_range (fun i => ω i x) _
  simpa only [augmentedShare, A, B, H, M, hUeq, hVeq, add_comm] using hval

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
