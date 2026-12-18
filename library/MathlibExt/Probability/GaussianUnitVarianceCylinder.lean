/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.OpenPos
import MathlibExt.Probability.Distributions.GaussianDensity
import MathlibExt.MeasureTheory.Integral.PrekopaLeindler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit directional variance of a restricted Gaussian forces a cylinder (AIM, O'Donnell's Problem 4)

Source: Problems from the AIM Workshop on Algorithmic Convex Geometry (compiled by N. Goyal),
Problem 4 (R. O'Donnell), https://aimath.org/WWN/convexgeometry/convexgeometry.pdf. UnsolvedMath
record UM-20001291 (`AIM-CONVEX_GEOMETRY-0023`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`X` is the standard Gaussian of `ℝⁿ` (Mathlib's `stdGaussian`) conditioned on `K` (`cond`), which
needs positive Gaussian measure, `θ` is a unit vector and `X_θ = ⟪X, θ⟫`; a cylinder in direction
`θ` is a set with `x + s θ ∈ K` for all `x ∈ K` and `s ∈ ℝ`. The set is taken closed: for an
arbitrary convex set the conclusion holds only up to the boundary (the open half-plane `{x₂ > 0}`
with the ray `{(x₁, 0) | x₁ > 0}` added is convex, has the same conditioned Gaussian as the
half-plane, `Var(X_{e₁}) = 1`, and is not invariant under `e₁`-translations).
-/

@[expose] public section

namespace MathlibExt.Probability.GaussianUnitVarianceCylinderAIMConvexGeometryProblem23Wanted

open _root_.MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-- O'Donnell's question (AIM algorithmic convex geometry list, Problem 4), first part, for closed
convex sets: if `K ⊆ ℝⁿ` is closed and convex with positive standard Gaussian measure, `θ` is a unit
vector, and the standard Gaussian conditioned on `K` has variance `1` in the direction `θ`, then `K`
is a cylinder in the direction `θ`: `x + s θ ∈ K` for all `x ∈ K` and `s ∈ ℝ`. -/
def unitDirectionalVarianceImpliesCylinder : Prop :=
  ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n)),
    IsClosed K → Convex ℝ K → 0 < stdGaussian (EuclideanSpace ℝ (Fin n)) K → ‖θ‖ = 1 →
    variance (fun x => inner ℝ x θ) (stdGaussian (EuclideanSpace ℝ (Fin n)))[|K] = 1 →
      ∀ x ∈ K, ∀ s : ℝ, x + s • θ ∈ K

-- An interval has a sign polynomial of degree at most two. An infinite endpoint
-- contributes a constant factor; finite endpoints have measure zero.
private lemma interval_sign {S : Set ℝ} (hS : S.OrdConnected) {μ : Measure ℝ}
    [NullSingletonClass μ] : ∃ a b c d : ℝ, ∀ᵐ x ∂μ,
    (a * x + b) * (c * x + d) ≠ 0 ∧ (0 < (a * x + b) * (c * x + d) ↔ x ∈ S) := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨a, b, ha⟩ : ∃ a b : ℝ, ∀ x ≠ sInf S,
        a * x + b ≠ 0 ∧ (0 < a * x + b ↔ ∃ y ∈ S, y < x) := by
      by_cases hl : BddBelow S
      · refine ⟨1, -sInf S, fun x hx => ?_⟩
        simpa [sub_eq_add_neg, ← csInf_lt_iff hl h] using
          And.intro (sub_ne_zero.mpr hx) (sub_pos : 0 < x - sInf S ↔ sInf S < x)
      · exact ⟨0, 1, fun x _ => by simp [not_bddBelow_iff.mp hl x]⟩
    obtain ⟨c, d, hc⟩ : ∃ c d : ℝ, ∀ x ≠ sSup S,
        c * x + d ≠ 0 ∧ (0 < c * x + d ↔ ∃ y ∈ S, x < y) := by
      by_cases hu : BddAbove S
      · refine ⟨-1, sSup S, fun x hx => ?_⟩
        rw [show (-1 : ℝ) * x + sSup S = sSup S - x by ring, sub_pos, lt_csSup_iff hu h]
        exact ⟨sub_ne_zero.mpr hx.symm, Iff.rfl⟩
      · exact ⟨0, 1, fun x _ => by simp [not_bddAbove_iff.mp hu x]⟩
    obtain ⟨z, hz⟩ := h
    refine ⟨a, b, c, d, ?_⟩
    filter_upwards [μ.ae_ne (sInf S), μ.ae_ne (sSup S), μ.ae_ne z] with x hl hu hx
    obtain ⟨hle, hlpos⟩ := ha x hl
    obtain ⟨hue, hupos⟩ := hc x hu
    refine ⟨mul_ne_zero hle hue, ?_, ?_⟩
    · intro hp
      rcases mul_pos_iff.mp hp with hh | hh
      · obtain ⟨u, hu, hu'⟩ := hlpos.mp hh.1
        obtain ⟨v, hv, hv'⟩ := hupos.mp hh.2
        exact hS.out hu hv ⟨hu'.le, hv'.le⟩
      · rcases lt_or_gt_of_ne hx with hx | hx
        · exact False.elim ((hupos.mpr ⟨z, hz, hx⟩).asymm hh.2)
        · exact False.elim ((hlpos.mpr ⟨z, hz, hx⟩).asymm hh.1)
    · intro hmem
      apply mul_pos
      · apply hlpos.mpr
        by_contra! hn
        have hb : BddBelow S := ⟨x, hn⟩
        exact hl (le_antisymm (le_csInf ⟨x, hmem⟩ hn) (csInf_le hb hmem))
      · apply hupos.mpr
        by_contra! hn
        have hb : BddAbove S := ⟨x, hn⟩
        exact hu (le_antisymm (le_csSup hb hmem) (csSup_le ⟨x, hmem⟩ hn))
  · exact ⟨0, 1, 0, -1, by simp [Set.not_nonempty_iff_eq_empty.mp h]⟩

private lemma quad_integral (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : MemLp (id : ℝ → ℝ) 2 ν) (a b c d : ℝ) :
    Integrable (fun x => (a * x + b) * (c * x + d)) ν ∧
    ∫ x, (a * x + b) * (c * x + d) ∂ν =
      a * c * (∫ x, x ^ 2 ∂ν) + (a * d + b * c) * (∫ x, x ∂ν) + b * d := by
  have h1 : Integrable (fun x : ℝ => x) ν := h.integrable (by norm_num)
  have h2 : Integrable (fun x : ℝ => x ^ 2) ν := h.integrable_sq
  have e : (fun x : ℝ => (a * x + b) * (c * x + d)) =
      fun x => a * c * x ^ 2 + (a * d + b * c) * x + b * d := funext fun x => by ring
  rw [e]
  have h3 : Integrable (fun x : ℝ => a * c * x ^ 2 + (a * d + b * c) * x) ν :=
    (h2.const_mul (a * c)).add (h1.const_mul (a * d + b * c))
  exact ⟨h3.add (integrable_const _), by
    rw [integral_add h3 (integrable_const _), integral_add (h2.const_mul _) (h1.const_mul _),
      integral_const_mul, integral_const_mul]; simp⟩

-- Matching mass, mean and variance forbids a nonzero difference of densities
-- whose positive set is an interval: multiply by its sign polynomial and integrate.
private lemma densities_equal {μ : Measure ℝ} [NullSingletonClass μ]
    {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hft : ∀ x, f x < ∞) (hgt : ∀ x, g x < ∞)
    [IsProbabilityMeasure (μ.withDensity f)] [IsProbabilityMeasure (μ.withDensity g)]
    (hvar : variance id (μ.withDensity f) = 1) (hvar' : variance id (μ.withDensity g) = 1)
    (hm : (∫ x, x ∂μ.withDensity f) = ∫ x, x ∂μ.withDensity g)
    (hc : Convex ℝ {x | (g x).toReal < (f x).toReal}) :
    ∀ᵐ x ∂μ, (f x).toReal = (g x).toReal := by
  have hf2 := memLp_two_of_variance_ne_zero (μ := μ.withDensity f)
    (X := id) measurable_id.aestronglyMeasurable (by rw [hvar]; norm_num)
  have hg2 := memLp_two_of_variance_ne_zero (μ := μ.withDensity g)
    (X := id) measurable_id.aestronglyMeasurable (by rw [hvar']; norm_num)
  rw [variance_eq_sub hf2] at hvar
  rw [variance_eq_sub hg2] at hvar'
  change (∫ x, x ^ 2 ∂μ.withDensity f) - (∫ x, x ∂μ.withDensity f) ^ 2 = 1 at hvar
  change (∫ x, x ^ 2 ∂μ.withDensity g) - (∫ x, x ∂μ.withDensity g) ^ 2 = 1 at hvar'
  rw [hm] at hvar
  have hs : (∫ x, x ^ 2 ∂μ.withDensity f) = ∫ x, x ^ 2 ∂μ.withDensity g := by linarith
  obtain ⟨a, b, c, d, hp⟩ := interval_sign (μ := μ) hc.ordConnected
  let p := fun x : ℝ => (a * x + b) * (c * x + d)
  obtain ⟨hfi, hfq⟩ := quad_integral _ hf2 a b c d
  obtain ⟨hgi, hgq⟩ := quad_integral _ hg2 a b c d
  have he : (∫ x, p x ∂μ.withDensity f) = ∫ x, p x ∂μ.withDensity g := by
    simp only [p, hfq, hgq, hs, hm]
  rw [integral_withDensity_eq_integral_toReal_smul hf (.of_forall hft),
    integral_withDensity_eq_integral_toReal_smul hg (.of_forall hgt)] at he
  have hi := ((integrable_withDensity_iff_integrable_smul' hf (.of_forall hft)).mp hfi).sub
    ((integrable_withDensity_iff_integrable_smul' hg (.of_forall hgt)).mp hgi)
  have hz : ∫ x, ((f x).toReal • p x - (g x).toReal • p x) ∂μ = 0 := by
    rw [integral_sub ((integrable_withDensity_iff_integrable_smul' hf (.of_forall hft)).mp hfi)
      ((integrable_withDensity_iff_integrable_smul' hg (.of_forall hgt)).mp hgi), he, sub_self]
  have hn : ∀ᵐ x ∂μ, 0 ≤ (f x).toReal • p x - (g x).toReal • p x := by
    filter_upwards [hp] with x hx
    change _ ≠ 0 ∧ (0 < p x ↔ (g x).toReal < (f x).toReal) at hx
    simp only [smul_eq_mul, ← sub_mul]
    by_cases h : (g x).toReal < (f x).toReal
    · exact mul_nonneg (sub_nonneg.mpr h.le) (hx.2.mpr h).le
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))
        (le_of_not_gt (fun h' => h (hx.2.mp h')))
  have heq := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  filter_upwards [heq, hp] with x hx hx'
  change (f x).toReal * p x - (g x).toReal * p x = 0 at hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((sub_mul _ _ _).trans hx)).resolve_right hx'.1)

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- Project an independent Gaussian off the distinguished direction. This gives a slice
-- parametrization without changing bases, including in dimension one.
private noncomputable def perp {n : ℕ} (θ x : V n) := x - inner ℝ x θ • θ

private noncomputable def slicePoint {n : ℕ} (θ : V n) (p : ℝ × V n) :=
  p.1 • θ + perp θ p.2

private lemma continuous_slicePoint {n : ℕ} (θ : V n) : Continuous (slicePoint θ) := by
  unfold slicePoint perp
  fun_prop

private lemma coord_slice {n : ℕ} {θ : V n} (hθ : ‖θ‖ = 1) (p : ℝ × V n) :
    inner ℝ (slicePoint θ p) θ = p.1 := by
  simp [slicePoint, perp, inner_add_left, inner_sub_left, real_inner_smul_left, hθ]

private lemma slice_gaussian {n : ℕ} {θ : V n} (hθ : ‖θ‖ = 1) :
    ((gaussianReal 0 1).prod (stdGaussian (V n))).map (slicePoint θ) = stdGaussian (V n) := by
  refine Measure.ext_of_charFun (funext fun v => ?_)
  let k := inner ℝ θ v
  have hi (t : ℝ) (w : V n) : inner ℝ (slicePoint θ (t, w)) v =
      k * t + inner ℝ w (perp θ v) := by
    simp only [slicePoint, perp, k, inner_add_left, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm v θ]
    ring
  have hn : ‖perp θ v‖ ^ 2 = ‖v‖ ^ 2 - k ^ 2 := by
    simp only [perp, norm_sub_sq_real, real_inner_smul_right, norm_smul, hθ, mul_one,
      Real.norm_eq_abs, sq_abs, k, real_inner_comm v θ]
    ring
  rw [charFun_apply, integral_map (continuous_slicePoint θ).measurable.aemeasurable (by fun_prop)]
  have integrand (p : ℝ × V n) :
      Complex.exp (↑(inner ℝ (slicePoint θ p) v) * Complex.I) =
        Complex.exp (↑(k * p.1) * Complex.I) *
        Complex.exp (↑(inner ℝ p.2 (perp θ v)) * Complex.I) := by
    rw [hi p.1 p.2, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp_rw [integrand]
  rw [integral_prod_mul (fun t : ℝ => Complex.exp (↑(k * t) * Complex.I))
    (fun w : V n => Complex.exp (↑(inner ℝ w (perp θ v)) * Complex.I))]
  simp only [Complex.ofReal_mul]
  rw [← charFun_apply_real (μ := gaussianReal 0 1) k,
    ← charFun_apply (μ := stdGaussian (V n)) (perp θ v), charFun_gaussianReal,
    charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  have hnc : (‖perp θ v‖ : ℂ) ^ 2 = (‖v‖ : ℂ) ^ 2 - (k : ℂ) ^ 2 := by exact_mod_cast hn
  simp only [Complex.ofReal_zero, NNReal.coe_one, Complex.ofReal_one, mul_zero, zero_mul,
    zero_sub, one_mul, hnc]
  congr 1
  ring

private noncomputable def secMass {n : ℕ} (θ : V n) (K : Set (V n)) (t : ℝ) : ℝ≥0∞ :=
  stdGaussian (V n) {w | slicePoint θ (t, w) ∈ K}

private lemma measurable_secMass {n : ℕ} {K : Set (V n)} (θ : V n) (hK : IsClosed K) :
    Measurable (secMass θ K) :=
  measurable_measure_prodMk_left (ν := stdGaussian (V n))
    (hK.measurableSet.preimage (continuous_slicePoint θ).measurable)

private lemma map_cond_coord {n : ℕ} {θ : V n} {K : Set (V n)} (hθ : ‖θ‖ = 1)
    (hK : IsClosed K) :
    ((stdGaussian (V n))[|K]).map (fun x => inner ℝ x θ) = (gaussianReal 0 1).withDensity
      (fun t => (stdGaussian (V n) K)⁻¹ * secMass θ K t) := by
  classical
  ext s hs
  have hm : Measurable (fun x : V n => inner ℝ x θ) := by fun_prop
  rw [Measure.map_apply hm hs, cond_apply hK.measurableSet, withDensity_apply _ hs,
    lintegral_const_mul _ (measurable_secMass θ hK), ← slice_gaussian hθ]
  rw [Measure.map_apply (continuous_slicePoint θ).measurable (hK.measurableSet.inter (hm hs)),
    Measure.prod_apply ((continuous_slicePoint θ).measurable (hK.measurableSet.inter (hm hs))),
    ← lintegral_indicator hs]
  congr 1
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ s
  · rw [indicator_of_mem ht]
    congr 1
    ext w
    simp [coord_slice hθ, ht]
  · rw [indicator_of_notMem ht]
    convert measure_empty (μ := stdGaussian (V n)) using 1
    congr 1
    ext w
    simp [coord_slice hθ, ht]

private lemma secMass_logconcave {n : ℕ} {θ : V n} {K : Set (V n)} (hc : IsClosed K)
    (hv : Convex ℝ K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (u v : ℝ) :
    (secMass θ K u).toReal ^ a * (secMass θ K v).toReal ^ b ≤
      (secMass θ K (a * u + b * v)).toReal := by
  classical
  let S := fun t : ℝ => {x : V n | slicePoint θ (t, x) ∈ K}
  let F := fun t : ℝ => (S t).indicator fun x =>
    ENNReal.ofReal (MetaMathlibExt.stdGaussianPDFReal x)
  have hm (t) : MeasurableSet (S t) := hc.measurableSet.preimage
    ((continuous_slicePoint θ).comp (continuous_const.prodMk continuous_id)).measurable
  have hF (t) : Measurable (F t) :=
    MetaMathlibExt.measurable_stdGaussianPDFReal.ennreal_ofReal.indicator (hm t)
  have hint (t) : (∫⁻ x, F t x) = secMass θ K t := by
    rw [secMass, MetaMathlibExt.stdGaussian_eq_withDensity, withDensity_apply _ (hm t),
      ← lintegral_indicator (hm t)]
  have hpl := MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler
    hb (by linarith : b < 1) (hF u) (hF v) (hF (a * u + b * v))
  rw [show 1 - b = a by linarith] at hpl
  have hpt : ∀ x y : V n, (F u x) ^ a * (F v y) ^ b ≤ F (a * u + b * v) (a • x + b • y) := by
    intro x y
    by_cases hx : x ∈ S u
    · by_cases hy : y ∈ S v
      · have he : slicePoint θ (a * u + b * v, a • x + b • y) =
            a • slicePoint θ (u, x) + b • slicePoint θ (v, y) := by
          simp only [slicePoint, perp, inner_add_left, real_inner_smul_left]
          module
        have hz : a • x + b • y ∈ S (a * u + b * v) := by
          change slicePoint θ _ ∈ K
          rw [he]
          exact hv hx hy ha.le hb.le hab
        simp only [F, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz,
          ENNReal.ofReal_rpow_of_nonneg (MetaMathlibExt.stdGaussianPDFReal_nonneg _) ha.le,
          ENNReal.ofReal_rpow_of_nonneg (MetaMathlibExt.stdGaussianPDFReal_nonneg _) hb.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (MetaMathlibExt.stdGaussianPDFReal_nonneg _) _)]
        apply ENNReal.ofReal_le_ofReal
        let C := ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin n))⁻¹
        have hC : 0 < C := by dsimp [C]; positivity
        change (C * Real.exp _) ^ a * (C * Real.exp _) ^ b ≤ C * Real.exp _
        rw [Real.mul_rpow hC.le (Real.exp_pos _).le, Real.mul_rpow hC.le (Real.exp_pos _).le,
          mul_mul_mul_comm, ← Real.rpow_add hC, hab, Real.rpow_one,
          ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Real.exp_le_exp.mpr
        have hnorm := norm_add_le (a • x) (b • y)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le] at hnorm
        have hsquare := sq_le_sq' (by linarith [norm_nonneg (a • x + b • y)]) hnorm
        have hvar := mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (‖x‖ - ‖y‖))
        have e : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 = a * b * (‖x‖ - ‖y‖) ^ 2 := by
          linear_combination - (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab
        linarith
      · simp [F, indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hb]
    · simp [F, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos ha]
  have h := hpl hpt
  simp only [hint] at h
  rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (measure_ne_top (stdGaussian (V n)) _) h

private noncomputable def tilt (m t : ℝ) := Real.exp (m * t - m ^ 2 / 2)

private lemma gaussian_tilt (m : ℝ) : (gaussianReal 0 1).withDensity
    (fun t => ENNReal.ofReal (tilt m t)) = gaussianReal m 1 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero m one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) (by unfold tilt; fun_prop)]
  congr 1
  funext t
  change ENNReal.ofReal (gaussianPDFReal 0 1 t) * ENNReal.ofReal (tilt m t) =
    ENNReal.ofReal (gaussianPDFReal m 1 t)
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 t)]
  apply congrArg ENNReal.ofReal
  simp only [gaussianPDFReal_def, tilt, sub_zero, NNReal.coe_one, mul_one, mul_assoc,
    ← Real.exp_add]
  congr 2
  ring

private lemma convex_above_tilt {g : ℝ → ℝ} (C m : ℝ) (hC : 0 < C)
    (hg : ∀ t, 0 ≤ g t) (hl : ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → ∀ u v : ℝ,
      g u ^ a * g v ^ b ≤ g (a * u + b * v)) : Convex ℝ {t | tilt m t < C * g t} := by
  rw [convex_iff_forall_pos]
  intro u hu v hv a b ha hb hab
  change tilt m u < C * g u at hu
  change tilt m v < C * g v at hv
  change tilt m (a * u + b * v) < _
  have h : tilt m (a * u + b * v) = tilt m u ^ a * tilt m v ^ b := by
    simp only [tilt, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    linear_combination (m ^ 2 / 2) * hab
  rw [h]
  calc
    _ < (C * g u) ^ a * (C * g v) ^ b := by
      apply lt_trans (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (Real.exp_pos _).le hu ha)
        (Real.rpow_pos_of_pos (Real.exp_pos _) _))
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (Real.exp_pos _).le hv hb)
        (Real.rpow_pos_of_pos ((Real.exp_pos _).trans hu) _)
    _ = C * (g u ^ a * g v ^ b) := by
      rw [Real.mul_rpow hC.le (hg u), Real.mul_rpow hC.le (hg v), mul_mul_mul_comm,
        ← Real.rpow_add hC, hab, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hl _ _ ha hb hab _ _) hC.le

private lemma not_bounded_tilt {m C : ℝ} (hd : Dense {t | tilt m t ≤ C}) : m = 0 := by
  by_contra hn
  have hopen : IsOpen {t | C < tilt m t} := isOpen_lt continuous_const (by unfold tilt; fun_prop)
  have ht : ∃ t : ℝ, C < tilt m t := by
    refine ⟨(C + m ^ 2 / 2) / m, ?_⟩
    have e : m * ((C + m ^ 2 / 2) / m) - m ^ 2 / 2 = C := by field_simp; ring
    simpa [tilt, e] using (lt_of_lt_of_le (lt_add_one C) (Real.add_one_le_exp C))
  obtain ⟨t, hle, hlt⟩ := hd.exists_mem_open hopen ht
  change tilt m t ≤ C at hle
  change C < tilt m t at hlt
  exact hle.not_gt hlt

private lemma dense_sections {n : ℕ} {θ : V n} {K : Set (V n)} (hc : IsClosed K)
    (hv : Convex ℝ K) (hK : 0 < stdGaussian (V n) K) (hθ : ‖θ‖ = 1)
    (hvar : variance (fun x => inner ℝ x θ) (stdGaussian (V n))[|K] = 1) :
    Dense {t | secMass θ K t = stdGaussian (V n) K} := by
  let Z := stdGaussian (V n) K
  let f : ℝ → ℝ≥0∞ := fun t => Z⁻¹ * secMass θ K t
  let γ := gaussianReal 0 1
  let ν := γ.withDensity f
  have hmF : Measurable f := measurable_const.mul (measurable_secMass θ hc)
  have hZ : Z ≠ ∞ := measure_ne_top _ _
  have hZr : 0 < Z.toReal := ENNReal.toReal_pos hK.ne' hZ
  have hft (t) : f t < ∞ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hK) (measure_lt_top _ _)
  have hmap := map_cond_coord hθ hc
  change ((stdGaussian (V n))[|K]).map (fun x => inner ℝ x θ) = ν at hmap
  let _ := cond_isProbabilityMeasure hK.ne'
  let _ : IsProbabilityMeasure ν := by
    rw [← hmap]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hν : variance id ν = 1 := by
    rw [← hmap, variance_id_map (by fun_prop), hvar]
  let m := ∫ t, t ∂ν
  let g := fun t => ENNReal.ofReal (tilt m t)
  have hg : Measurable g := by dsimp [g, tilt]; fun_prop
  have hmap' : γ.withDensity g = gaussianReal m 1 := gaussian_tilt m
  let _ : IsProbabilityMeasure (γ.withDensity g) := by rw [hmap']; infer_instance
  have hn (t) : (g t).toReal = tilt m t := ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hf (t) : (f t).toReal = Z.toReal⁻¹ * (secMass θ K t).toReal := by
    simp [f, ENNReal.toReal_mul, ENNReal.toReal_inv]
  let _ : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have he := densities_equal (μ := γ) hmF hg hft (fun _ => ENNReal.ofReal_lt_top) hν
    (by rw [hmap', variance_id_gaussianReal]; norm_num)
    (by rw [hmap', integral_id_gaussianReal]) (by
      simp only [hf, hn]
      exact convex_above_tilt _ _ (inv_pos.mpr hZr) (fun _ => ENNReal.toReal_nonneg)
        (fun _ _ => secMass_logconcave hc hv))
  let _ : γ.IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero).isOpenPosMeasure
  have hbound : Dense {t | tilt m t ≤ Z.toReal⁻¹} :=
    Measure.dense_of_ae (μ := γ) (by
      filter_upwards [he] with t ht
      rw [hn, hf] at ht
      rw [← ht]
      have h1 : secMass θ K t ≤ 1 := prob_le_one
      simpa using mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (by simp) h1)
        (inv_nonneg.mpr hZr.le))
  have hzero := not_bounded_tilt hbound
  apply Measure.dense_of_ae (μ := γ)
  filter_upwards [he] with t ht
  rw [hn, hf, hzero] at ht
  simp only [tilt, zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero,
    Real.exp_zero] at ht
  change secMass θ K t = Z
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hZ).mp
  field_simp at ht
  exact ht

private lemma cylinder_of_dense_sections {n : ℕ} {θ : V n} {K : Set (V n)} (hc : IsClosed K)
    (hv : Convex ℝ K) {Z : ℝ≥0∞} (hZ : 0 < Z) (hd : Dense {t | secMass θ K t = Z})
    {x : V n} (hx : x ∈ K) (s : ℝ) : x + s • θ ∈ K := by
  by_contra hn
  obtain ⟨L, c, hL, hsep⟩ := geometric_hahn_banach_closed_point hv hc hn
  have hne : L θ ≠ 0 := by
    intro h
    simp only [map_add, map_smul, smul_eq_mul, h, mul_zero, add_zero] at hsep
    exact (hL x hx).asymm hsep
  let A := fun j : ℕ => {w : V n | L (perp θ w) ≤ -(j : ℝ)}
  have hA (j) : MeasurableSet (A j) := measurableSet_le (by dsimp [perp]; fun_prop) measurable_const
  have hanti : Antitone A := by
    intro i j hij w hw
    change L (perp θ w) ≤ -(j : ℝ) at hw
    change L (perp θ w) ≤ -(i : ℝ)
    exact hw.trans (neg_le_neg (Nat.cast_le.mpr hij))
  have hemp : ⋂ j, A j = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨j, hj⟩ := exists_nat_gt (-(L (perp θ w)))
    have hj' : L (perp θ w) ≤ -(j : ℝ) := Set.mem_iInter.mp hw j
    linarith
  have hInf := hanti.measure_iInter (μ := stdGaussian (V n)) (fun j => (hA j).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩
  rw [hemp, measure_empty] at hInf
  have hj : ∃ j, stdGaussian (V n) (A j) < Z := by
    by_contra! h
    rw [hInf] at hZ
    exact hZ.not_ge (le_iInf h)
  obtain ⟨j, hj⟩ := hj
  have hopen : IsOpen {t : ℝ | c + (j : ℝ) < t * L θ} := isOpen_lt continuous_const (by fun_prop)
  have hnon : ({t : ℝ | c + (j : ℝ) < t * L θ} : Set ℝ).Nonempty := by
    refine ⟨(c + j + 1) / L θ, ?_⟩
    change c + j < (c + j + 1) / L θ * L θ
    rw [div_mul_cancel₀ _ hne]; linarith
  obtain ⟨t, ht, ht'⟩ := hd.exists_mem_open hopen hnon
  change c + j < t * L θ at ht'
  have hle : secMass θ K t ≤ stdGaussian (V n) (A j) := by
    apply measure_mono
    intro w hw
    have h := hL _ hw
    change L (t • θ + perp θ w) < c at h
    rw [map_add, map_smul, smul_eq_mul] at h
    change L (perp θ w) ≤ -(j : ℝ)
    linarith
  change secMass θ K t = Z at ht
  rw [ht] at hle
  exact hle.not_gt hj

/--
Resolved true: if the standard Gaussian conditioned on a closed convex set `K` of positive Gaussian
measure has variance `1` in a unit direction `θ`, then `K` is a cylinder in direction `θ`. Vempala,
§1: 'restricting a Gaussian to any convex set decreases the variance in any direction along which
the convex set imposes a nontrivial restriction ... Our monotonicity lemma settles an open question
posed by O'Donnell [Goy]' ([Goy] is this problem list); Lemma 4.8 is the one-dimensional statement
(for logconcave f, the normalized second moment of e^{-(x - μ)²/2} f(x) about its mean is at most 1,
with equality only if f is constant on ℝ), applied as in the proof of Theorem 4.10 to the marginal
of X along θ, whose density is e^{-z²/2} times the logconcave Gaussian measure of the section of K
orthogonal to θ at height z; variance 1 forces these section measures to be constant. Source:
Problems from the AIM Workshop on Algorithmic Convex Geometry (compiled by N. Goyal), Problem 4 (R.
O'Donnell), https://aimath.org/WWN/convexgeometry/convexgeometry.pdf; resolution: S. Vempala,
Learning convex concepts from Gaussian distributions with PCA, 51st Annual IEEE Symposium on
Foundations of Computer Science (FOCS 2010), 124-130, §1 (monotonicity of the variance under convex
restriction; settles O'Donnell's question [Goy]) and Lemma 4.8 (equality only for constant f), as
numbered in the author's PDF https://faculty.cc.gatech.edu/~vempala/papers/kplanes-pca.pdf,
https://doi.org/10.1109/FOCS.2010.19.
-/
public theorem unitDirectionalVarianceImpliesCylinder_holds :
    unitDirectionalVarianceImpliesCylinder := by
  intro n K θ hc hv hK hθ hvar x hx s
  exact cylinder_of_dense_sections hc hv hK (dense_sections hc hv hK hθ hvar) hx s



end MathlibExt.Probability.GaussianUnitVarianceCylinderAIMConvexGeometryProblem23Wanted
