/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import MathlibExt.NumberTheory.ModularForms.JInvariantSurjective
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Tactic

/-!
# The common elliptic divisor of full-level modular forms

## References

* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31, Example 4.15.
-/

namespace EisensteinSeries
open UpperHalfPlane Derivative ModularForm ModularGroup
open scoped UpperHalfPlane MatrixGroups

private lemma disjoint (z : ℍ) : E₄ z ≠ 0 ∨ E₆ z ≠ 0 := by
  by_contra! e; have hdisc := discriminant_eq_E₄_cube_sub_E₆_sq z
  rw [e.1, e.2] at hdisc; exact discriminant_ne_zero z (by simpa using hdisc)

private lemma points :
    let z : ℍ := ⟨⟨1 / 2, Real.sqrt 3 / 2⟩, by positivity⟩
    E₄ z = 0 ∧
      deriv (E₄ ∘ ofComplex) (z : ℂ) ≠ 0 ∧
        E₆ UpperHalfPlane.I = 0 ∧ deriv (E₆ ∘ ofComplex) Complex.I ≠ 0 := by
  intro z
  have zsq : (z : ℂ) ^ 2 = (z : ℂ) - 1 := by
    dsimp [z]
    apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have fix : (T * S) • z = z := by
    apply UpperHalfPlane.ext; rw [mul_smul, modular_T_smul, modular_S_smul]
    change (1 : ℂ) + (-(z : ℂ))⁻¹ = z; field_simp [z.ne_zero]; linear_combination -zsq
  have d : denom (Matrix.SpecialLinearGroup.mapGL ℝ (T * S)) z = (z : ℂ) := by
    change ((1 : ℤ) : ℂ) * (z : ℂ) + ((0 : ℤ) : ℂ) = _; simp
  have h4 :=
    SlashInvariantForm.slash_action_eqn'' (Γ := (Matrix.SpecialLinearGroup.mapGL ℝ).range)
      (k := 4) E₄ (γ := Matrix.SpecialLinearGroup.mapGL ℝ (T * S)) ⟨T * S, rfl⟩ z
  change E₄ ((T * S) • z) = _ at h4
  rw [fix, d] at h4
  have zz : (z : ℂ) ^ 4 = -(z : ℂ) := by linear_combination ((z : ℂ) ^ 2 + z) * zsq
  have z4 : E₄ z = 0 := by
    norm_num only [zpow_natCast, zpow_ofNat] at h4; rw [zz] at h4
    have he : (1 + (z : ℂ)) * E₄ z = 0 := by linear_combination h4
    exact
      (mul_eq_zero.mp he).resolve_left fun H =>
        z.im_pos.ne' (by simpa using congrArg Complex.im H)
  have h6 :=
    SlashInvariantForm.slash_action_eqn'' (Γ := (Matrix.SpecialLinearGroup.mapGL ℝ).range)
      (k := 6) E₆ (γ := Matrix.SpecialLinearGroup.mapGL ℝ S) ⟨S, rfl⟩ UpperHalfPlane.I
  change E₆ (S • UpperHalfPlane.I) = _ at h6
  have fixi : S • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [modular_S_smul]; change (-Complex.I)⁻¹ = Complex.I; simp
  rw [fixi,
    show denom (Matrix.SpecialLinearGroup.mapGL ℝ S) (UpperHalfPlane.I : ℂ) = Complex.I
      from ModularGroup.denom_S _] at h6
  have z6 : E₆ UpperHalfPlane.I = 0 := by
    norm_num only [zpow_natCast, zpow_ofNat] at h6
    rw [show (6 : ℕ) = 2 * 3 by
    decide, pow_mul, Complex.I_sq] at h6
    linear_combination h6 / 2
  refine ⟨z4, ?_, z6, ?_⟩
  · intro van; have H := congrFun serreDerivative_E₄ z
    simp only [serreDerivative_apply, normalizedDerivOfComplex, van, z4, mul_zero,
      sub_zero, Pi.smul_apply, smul_eq_mul] at H
    exact ((disjoint z).resolve_left (not_not.mpr z4)) (by linear_combination 3 * H)
  · intro van; have H := congrFun serreDerivative_E₆ UpperHalfPlane.I
    simp only [serreDerivative_apply, normalizedDerivOfComplex,
      show (UpperHalfPlane.I : ℂ) = Complex.I from rfl, van, z6, mul_zero, sub_zero,
      Pi.smul_apply, smul_eq_mul, Pi.pow_apply] at H
    apply ((disjoint UpperHalfPlane.I).resolve_right (not_not.mpr z6))
    by_contra ne; exact pow_ne_zero 2 ne (by linear_combination 2 * H)

private abbrev M (w : ℕ) :=
  ModularForm 𝒮ℒ (w : ℤ)

private abbrev wt (a b m : ℕ) :=
  4 * a + 6 * b + 12 * m

private lemma dim (a b m : ℕ) (ha : a ≤ 2) (hb : b ≤ 1) :
    Module.finrank ℂ (M (wt a b m)) = m + 1 := by
  have ev : Even (wt a b m) := ⟨2 * a + 3 * b + 6 * m, by dsimp [wt]; omega⟩
  have h := dimension_level_one _ ev; rw [← Module.finrank_eq_rank] at h
  have d :
    Module.finrank ℂ (M (wt a b m)) =
      if (wt a b m) % 12 = 2 then (wt a b m) / 12 else (wt a b m) / 12 + 1 := by
    split_ifs with e
    · simp only [show wt a b m ≡ 2 [MOD 12] from e, ite_true] at h; exact_mod_cast h
    · simp only [show ¬wt a b m ≡ 2 [MOD 12] from e, ite_false] at h; exact_mod_cast h
  rw [d]; dsimp [wt]; interval_cases a <;> interval_cases b <;> split_ifs <;> omega

private noncomputable abbrev rho : ℍ :=
  ⟨⟨1 / 2, Real.sqrt 3 / 2⟩, by positivity⟩

private noncomputable abbrev O (f : ℍ → ℂ) (z : ℍ) :=
  analyticOrderAt (f ∘ ofComplex) (z : ℂ)

private lemma an {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    AnalyticAt ℂ (f ∘ ofComplex) (z : ℂ) :=
  ((UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_im))
    _ z.im_pos

private lemma oval (f : ℍ → ℂ) (z : ℍ) : (f ∘ ofComplex) (z : ℂ) = f z := by simp

private lemma evalOrder (z : ℍ) :
    O E₄ z = (if E₄ z = 0 then 1 else 0) ∧ O E₆ z = (if E₆ z = 0 then 1 else 0) := by
  constructor
  · by_cases h : E₄ z = 0
    · rw [ite_eq_left h]
      apply (an E₄ z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by rwa [oval])
      intro dv; have e := congrFun serreDerivative_E₄ z
      simp only [serreDerivative_apply, normalizedDerivOfComplex, dv, h, mul_zero,
        sub_zero, Pi.smul_apply, smul_eq_mul] at e
      exact ((disjoint z).resolve_left (not_not.mpr h)) (by linear_combination 3 * e)
    · rw [ite_eq_right h]; exact (an E₄ z).analyticOrderAt_eq_zero.mpr (by rwa [oval])
  · by_cases h : E₆ z = 0
    · rw [ite_eq_left h]
      apply (an E₆ z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by rwa [oval])
      intro dv; have e := congrFun serreDerivative_E₆ z
      simp only [serreDerivative_apply, normalizedDerivOfComplex, dv, h, mul_zero,
        sub_zero, Pi.smul_apply, smul_eq_mul, Pi.pow_apply] at e
      exact
        (pow_ne_zero 2 ((disjoint z).resolve_right (not_not.mpr h)))
          (by linear_combination 2 * e)
    · rw [ite_eq_right h]; exact (an E₆ z).analyticOrderAt_eq_zero.mpr (by rwa [oval])

private lemma locus (z : ℍ) :
    (E₄ z = 0 ↔ ∃ g : SL(2, ℤ), z = g • rho) ∧
      (E₆ z = 0 ↔ ∃ g : SL(2, ℤ), z = g • UpperHalfPlane.I) := by
  obtain ⟨r, _, s, _⟩ := points; change E₄ rho = 0 at r
  have a (x : ℍ) : WLight.jFunction x = 0 ↔ E₄ x = 0 := by
    dsimp only [WLight.jFunction]
    simp [discriminant_ne_zero]
  have b (x : ℍ) : WLight.jFunction x = 1728 ↔ E₆ x = 0 := by
    change E₄ x ^ 3 / discriminant x = 1728 ↔ _
    rw [div_eq_iff (discriminant_ne_zero x), discriminant_eq_E₄_cube_sub_E₆_sq]
    constructor
    · intro e; by_contra hn; apply pow_ne_zero 2 hn; linear_combination e
    · intro e; rw [e]; ring
  rw [← WLight.jFunction_eq_iff, ← WLight.jFunction_eq_iff, (a _).mpr r, (b _).mpr s]
  exact ⟨(a z).symm.trans eq_comm, (b z).symm.trans eq_comm⟩

private noncomputable def times (a b m : ℕ) : M (12 * m) →ₗ[ℂ] M (wt a b m)
    where
  toFun
    f :=
    mcast (by dsimp [wt]; ring : ((12 * m : ℕ) : ℤ) + a * 4 + b * 6 = wt a b m)
      ((f.mul (E₄.pow a)).mul (E₆.pow b))
  map_add' f g := by ext z; simp [add_mul]
  map_smul' c f := by ext z; simp [mul_assoc]

private lemma timesVal (a b m : ℕ) (f : M (12 * m)) (z : ℍ) :
    times a b m f z = f z * E₄ z ^ a * E₆ z ^ b := by simp [times]

private lemma timesQ (a b m : ℕ) (f : M (12 * m)) :
    qExpansion 1 (times a b m f) =
      qExpansion 1 f * (qExpansion 1 E₄) ^ a * (qExpansion 1 E₆) ^ b := by
  change qExpansion 1 ((f.mul (E₄.pow a)).mul (E₆.pow b)) = _
  rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

private lemma onto (a b m : ℕ) (ha : a ≤ 2) (hb : b ≤ 1) :
    Function.Bijective (times a b m) := by
  have nz (n : ℕ) (k : 3 ≤ n) (e : Even n) : qExpansion 1 (E k) ≠ 0 := fun h => by
    have hc := E_qExpansion_coeff_zero k e; rw [h, map_zero] at hc; exact zero_ne_one hc
  have inj : Function.Injective (times a b m) := by
    intro f g e
    apply qExpansion_injective one_pos one_mem_strictPeriods_SL
    have q := congrArg (fun f : M (wt a b m) => qExpansion 1 f) e
    rw [timesQ, timesQ] at q
    exact
      mul_right_cancel₀ (pow_ne_zero _ (nz 4 (by decide) ⟨2, rfl⟩))
        (mul_right_cancel₀ (pow_ne_zero _ (nz 6 (by decide) ⟨3, rfl⟩)) q)
  refine ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  rw [dim _ _ _ ha hb]; rw [show 12 * m = wt 0 0 m by
  dsimp [wt]; omega]
  exact dim 0 0 m (by decide) (by decide)

private noncomputable abbrev dm (m : ℕ) : M (12 * m) :=
  mcast (by push_cast; ring : (m : ℤ) * 12 = ((12 * m : ℕ) : ℤ))
    ((CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow m)

private noncomputable abbrev em (m : ℕ) : M (12 * m) :=
  mcast (by push_cast; ring : ((3 * m : ℕ) : ℤ) * 4 = ((12 * m : ℕ) : ℤ)) (E₄.pow (3 * m))

private lemma addOrders (a b m : ℕ) (f : M (12 * m)) (z : ℍ) :
    O (times a b m f) z = O f z + (a : ℕ∞) * O E₄ z + (b : ℕ∞) * O E₆ z := by
  have eq :
    (times a b m f ∘ ofComplex) =
      (f ∘ ofComplex) * (E₄ ∘ ofComplex) ^ a * (E₆ ∘ ofComplex) ^ b :=
    funext fun x => timesVal a b m f _
  dsimp only [O]
  rw [eq, analyticOrderAt_mul ((an f z).mul ((an E₄ z).pow _)) ((an E₆ z).pow _),
    analyticOrderAt_mul (an f z) ((an E₄ z).pow _), analyticOrderAt_pow (an E₄ z),
    analyticOrderAt_pow (an E₆ z), nsmul_eq_mul, nsmul_eq_mul]

/-- **The common elliptic divisor in each positive even weight other than two at full level.**
For nonnegative integers $m,a,b$ with $a\le2$ and $b\le1$, let $k=12m+4a+6b>0$, and let
$\rho=e^{\pi i/3}$. Multiplication by $E_4^aE_6^b$ is an isomorphism from the level-one forms of
weight $12m$ onto those of weight $k$. Hence every form of weight $k$ vanishes to order at least $a$
at the orbit of $\rho$ and at least $b$ at the orbit of $i$, and $E_4^aE_6^b\Delta^m$ has exactly
these orders. No other orbit is a common zero, and neither is the cusp.

Source: J. S. Milne, [*Modular Functions and Modular
Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §4, Examples 4.13–4.15, p.
54, and Proposition 4.16, pp. 54–55. The common divisor in all positive even weights other than two
is derived here.
-/
public theorem level_one_modular_forms_exact_common_elliptic_divisor (a b m : ℕ)
    (ha : a ≤ 2) (hb : b ≤ 1) :
    let w := 4 * a + 6 * b + 12 * m
    let V := ModularForm 𝒮ℒ (w : ℤ)
    let ρ : ℍ := ⟨⟨1 / 2, Real.sqrt 3 / 2⟩, by positivity⟩
    ∃ (e : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) ≃ₗ[ℂ] V) (f : V),
      (∀ g z, e g z = g z * E₄ z ^ a * E₆ z ^ b) ∧
        (∀ z, f z = discriminant z ^ m * E₄ z ^ a * E₆ z ^ b) ∧
          (∀ z : ℍ,
              (E₄ z = 0 ↔ ∃ γ : SL(2, ℤ), z = γ • ρ) ∧
                (E₆ z = 0 ↔ ∃ γ : SL(2, ℤ), z = γ • UpperHalfPlane.I) ∧
                  let k : ℕ := (if E₄ z = 0 then a else 0) + (if E₆ z = 0 then b else 0)
                  analyticOrderAt (f ∘ ofComplex) (z : ℂ) = k ∧
                    ∀ g : V, (k : ℕ∞) ≤ analyticOrderAt (g ∘ ofComplex) (z : ℂ)) ∧
            ∃ g : V, (qExpansion 1 g).coeff 0 = 1 := by
  intro w V r
  refine
    ⟨LinearEquiv.ofBijective _ (onto a b m ha hb), times a b m (dm m), fun g z =>
      timesVal a b m g z, ?_, ?_, ?_⟩
  · intro z; rw [timesVal]; simp [dm]
  · intro z; obtain ⟨l1, l2⟩ := locus z; refine ⟨l1, l2, ?_⟩; intro k
    have d0 : O (dm m) z = 0 :=
      (an (dm m) z).analyticOrderAt_eq_zero.mpr
        (by rw [oval]; simp [dm, discriminant_ne_zero])
    have hcal : ∀ g : M (12 * m), O (times a b m g) z = O g z + k := by
      intro g
      rw [addOrders, (evalOrder z).1, (evalOrder z).2]; dsimp only [k]
      split_ifs <;> simp [add_assoc]
    refine ⟨?_, ?_⟩
    · change O _ z = _; rw [hcal, d0, zero_add]
    · intro f; obtain ⟨g, rfl⟩ := (onto a b m ha hb).surjective f
      rw [←
        show O (times a b m g) z = analyticOrderAt (times a b m g ∘ ofComplex) (z : ℂ)
          from rfl,
        hcal]
      exact le_add_self
  · refine ⟨times a b m (em m), ?_⟩; rw [timesQ]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [map_mul, map_mul, map_pow, map_pow]
    have e0 := E_qExpansion_coeff_zero (by decide : 3 ≤ 4) (show Even 4 from ⟨2, rfl⟩)
    have s0 := E_qExpansion_coeff_zero (by decide : 3 ≤ 6) (show Even 6 from ⟨3, rfl⟩)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at e0 s0
    have emq : qExpansion 1 (em m) = (qExpansion 1 E₄) ^ (3 * m) :=
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL _ _
    change PowerSeries.constantCoeff (qExpansion 1 (em m)) * _ * _ = _
    rw [emq, map_pow, show PowerSeries.constantCoeff (qExpansion 1 E₄) = 1 from e0,
      show PowerSeries.constantCoeff (qExpansion 1 E₆) = 1 from s0]
    simp


end EisensteinSeries
