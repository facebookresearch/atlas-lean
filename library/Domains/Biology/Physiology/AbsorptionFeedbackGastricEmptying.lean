/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Absorption-feedback control of gastric emptying

The stomach nutrient-mass trajectory of Moxon, Nimmegeers, Telen, Fryer, Van Impe and Bakalis
(Chemical Engineering Science 171 (2017), 318–330, section 2) under the discontinuous absorption
feedback: the emptying rate is `γ(t) = 0` while the absorption rate exceeds `Amax`, and `γ0`
otherwise. With that rate set to `0` at negative times, the trajectory is
`StomN t = StomN0 * exp (-∫ s in 0..t, γ s)`.

The rate is measurable, because `A` is measurable on `[0, ∞)`, and bounded by `γ0`, so it is
locally integrable. The Lebesgue differentiation theorem
(`MeasureTheory.LocallyIntegrable.ae_hasDerivAt_integral`) gives the derivative of its integral
at almost every time, which yields the differential equation almost everywhere on `[0, ∞)`. The
integral of an interval-integrable function is absolutely continuous on every interval, and it is
nonnegative on `[0, T]`, where `y ↦ StomN0 * exp (-y)` is Lipschitz; their composite is therefore
absolutely continuous on `[0, T]`.
-/

@[expose] public section

namespace WantedExt.Biology.AbsorptionFeedbackGastricEmptyingWanted

open MeasureTheory

-- The source's setting states all these hypotheses. The construction needs only `hγ0` and
-- `hAMeasurable`; the others stay so that the statement is the wanted one unchanged.
set_option linter.unusedVariables false in
/-- The stomach nutrient-mass trajectory `StomN` under discontinuous absorption feedback
is defined by `StomN 0 = StomN0`, absolute continuity on every interval `[0, T]` with
`T ≥ 0`, and `StomN' t = -γ(t) * StomN t` for Lebesgue-almost every `t ≥ 0`, where
`γ(t) = 0` if `A t > Amax` and `γ(t) = γ0` otherwise, including equality.
The supplied inputs satisfy `Amax > 0`, `StomN0 ≥ 0`, `γ0 ≥ 0`, and measurability
and nonnegativity of `A` on `[0, ∞)`. The source absorption formula is recorded as
`A t = ∫ z in 0..L, Ka * SI_N z t`, with `L, Ka > 0` and, at every `t ≥ 0`,
`SI_N` integrable and nonnegative on `[0, L]`. No intestinal evolution equation is
imposed. Time-dependent functions are represented on `ℝ`; their values at negative
times are unrestricted. The feedback law uses the discontinuous switch, without
the smooth approximation in Eq. (8).

Source: T. E. Moxon, P. Nimmegeers, D. Telen, P. J. Fryer, J. Van Impe and
S. Bakalis, "Effect of chyme viscosity and nutrient feedback mechanism on gastric
emptying", Chemical Engineering Science 171 (2017), 318–330, published version,
section 2, Eqs. (1)–(2) and (6)–(7), https://doi.org/10.1016/j.ces.2017.05.048. -/
noncomputable def stomach_nutrient_mass
    (Amax StomN0 γ0 L Ka : ℝ) (A : ℝ → ℝ) (SI_N : ℝ → ℝ → ℝ)
    (hAmax : 0 < Amax) (hStomN0 : 0 ≤ StomN0) (hγ0 : 0 ≤ γ0)
    (hL : 0 < L) (hKa : 0 < Ka)
    (hAMeasurable : Measurable (fun t : Set.Ici (0 : ℝ) ↦ A t))
    (hANonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ A t)
    (hSIIntegrable : ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun z ↦ SI_N z t) (Set.Icc 0 L))
    (hSINonneg : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ Set.Icc 0 L, 0 ≤ SI_N z t)
    (hAbsorption : ∀ t : ℝ, 0 ≤ t → A t = ∫ z in 0..L, Ka * SI_N z t) :
    {StomN : ℝ → ℝ //
      StomN 0 = StomN0 ∧
      (∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval StomN 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
        HasDerivAt StomN (-(if Amax < A t then 0 else γ0) * StomN t) t} :=
  ⟨fun t ↦ StomN0 * Real.exp (-∫ s in (0 : ℝ)..t,
      (Set.Ici (0 : ℝ)).indicator (fun s ↦ if Amax < A s then 0 else γ0) s), by
    set g : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator (fun s ↦ if Amax < A s then 0 else γ0)
      with hg
    have hg_meas : Measurable g := by
      refine measurable_of_restrict_of_restrict_compl (measurableSet_Ici (a := (0 : ℝ))) ?_ ?_
      · have : (Set.Ici (0 : ℝ)).domRestrict g =
            fun t : Set.Ici (0 : ℝ) ↦ if Amax < A t then 0 else γ0 := by
          funext t
          simp [g, Set.domRestrict]
        rw [this]
        exact Measurable.ite (measurableSet_lt measurable_const hAMeasurable) measurable_const
          measurable_const
      · have : (Set.Ici (0 : ℝ))ᶜ.domRestrict g = fun _ ↦ 0 := by
          funext t
          simp [g, Set.domRestrict, Set.indicator_of_notMem t.2]
        rw [this]
        exact measurable_const
    have hg_nonneg : ∀ s, 0 ≤ g s := by
      intro s
      simp only [g, Set.indicator]
      split_ifs <;> simp [hγ0]
    have hg_le : ∀ s, g s ≤ γ0 := by
      intro s
      simp only [g, Set.indicator]
      split_ifs <;> simp [hγ0]
    have hg_li : LocallyIntegrable g volume := by
      rw [locallyIntegrable_iff]
      intro K hK
      refine Measure.integrableOn_of_bounded (M := γ0) hK.measure_lt_top.ne
        hg_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg s)]
      exact hg_le s
    have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → Real.exp (-x) - Real.exp (-y) ≤ y - x := by
      intro x y hx hxy
      have ha : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have he : Real.exp (-(y - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h1 : -(y - x) + 1 ≤ Real.exp (-(y - x)) := Real.add_one_le_exp _
      have hsplit : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hsplit]
      nlinarith [Real.exp_pos (-x), Real.exp_pos (-(y - x)),
        mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr he)]
    refine ⟨?_, fun T hT ↦ ?_, ?_⟩
    · simp
    · have hint : IntervalIntegrable g volume 0 T :=
        intervalIntegrable_iff.mpr <|
          (LocallyIntegrable.integrableOn_isCompact hg_li isCompact_uIcc).mono_set
            Set.uIoc_subset_uIcc
      have hac := hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0)
        Set.left_mem_uIcc
      have hlip : LipschitzOnWith ‖StomN0‖₊ (fun y : ℝ ↦ StomN0 * Real.exp (-y))
          (Set.Ici 0) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
        simp only [Set.mem_Ici] at hx hy
        rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, ← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rcases le_total x y with hxy | hyx
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
            abs_of_nonpos (by linarith)]
          linarith [key x y hx hxy]
        · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))),
            abs_of_nonneg (by linarith)]
          linarith [key y x hy hyx]
      have hmaps : Set.MapsTo (fun x ↦ ∫ v in (0 : ℝ)..x, g v) (Set.uIcc 0 T) (Set.Ici 0) := by
        intro x hx
        rw [Set.uIcc_of_le hT] at hx
        exact intervalIntegral.integral_nonneg hx.1 fun u _ ↦ hg_nonneg u
      exact hlip.comp_absolutelyContinuousOnInterval hmaps hac
    · filter_upwards [ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hg_li),
        ae_restrict_mem measurableSet_Ici] with t ht hmem
      have hgt : g t = if Amax < A t then 0 else γ0 := Set.indicator_of_mem hmem _
      have h1 := (((ht 0).neg).exp).const_mul StomN0
      convert h1 using 1
      rw [hgt, Pi.neg_apply]
      ring⟩

end WantedExt.Biology.AbsorptionFeedbackGastricEmptyingWanted
