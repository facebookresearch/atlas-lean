/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lp bounds for the determinantal trilinear form (AIM multilinear operators workshop, Question 6)

For real `p, q, r > 2` with `1 / p + 1 / q + 1 / r = 1`, there is a constant `C` such that for
any complex Schwartz functions `f, g, h` on `ℝ²`, the truncated determinantal form converges as
`ε → 0⁺` to a limit `L` with `‖L‖ ≤ C ‖f‖_p ‖g‖_q ‖h‖_r`.
-/

module

public import MathlibExt.Analysis.Determinantal.LineSlices
import MathlibExt.Analysis.Determinantal.SignMultiplier
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

namespace MathlibExt.Analysis.DeterminantalTrilinearFormBoundAIMAnalysisProblem65Wanted

/-!
Source: AIM workshop Carleson theorems and multilinear operators (2015), open problems compiled by
S. Guo, https://aimath.org/pastworkshops/multilinopsproblems.pdf, Question 6 (B. Street).
UnsolvedMath record UM-20000533 (`AIM-ANALYSIS-0065`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

The list answers the question by pointing to Gressman et al., so the statement is their Theorem 1
for their form (1.1), `Λ(f, g, h) = p.v. ∫ f(x) g(y) h(z) δ(x + y + z) / det[1 1 1; x y z] dx dy
dz`, on Schwartz functions `f, g, h : ℝ² → ℂ`, with the principal value of their Section 2.1: the
limit as `ε → 0⁺` of the integral over `|det[1 1 1; x y z]| > ε`. The delta function is integrated
out by `z = -x - y` (a constant normalization of the delta would only change `C`). On `x + y + z =
0` they note `det[1 1 1; x y z] = 3 det(x, y)` (Section 3.2), so the list's integral with `h` is `3
Λ(f, g, h(-·))`. The statement covers the full exponent range of Theorem 1, `2 < p, q, r < ∞` with
`1/p + 1/q + 1/r = 1`, while the question asks only for some exponents.
-/

open MeasureTheory Determinantal
open scoped SchwartzMap Real

/-- The AIM question (Carleson theorems and multilinear operators, Question 6) in the form of its
answer by Gressman, He, Kovač, Street, Thiele and Yung: for `2 < p, q, r < ∞` with
`1/p + 1/q + 1/r = 1`, the principal value
`Λ(f, g, h) = p.v. ∫ f(x) g(y) h(z) δ(x + y + z) / det[1 1 1; x y z]` exists for Schwartz functions
on `ℝ²` and is bounded by `C ‖f‖_p ‖g‖_q ‖h‖_r`. -/
def determinantalTrilinearBound : Prop :=
  ∀ p q r : ℝ, 2 < p → 2 < q → 2 < r → 1 / p + 1 / q + 1 / r = 1 →
    ∃ C : ℝ, ∀ f g h : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ, ∃ L : ℂ,
      Filter.Tendsto (truncatedDeterminantalForm f g h) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) ∧
      ‖L‖ ≤ C * (eLpNorm f (ENNReal.ofReal p) volume).toReal *
        (eLpNorm g (ENNReal.ofReal q) volume).toReal * (eLpNorm h (ENNReal.ofReal r) volume).toReal

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def verticalNorm (p : ℝ) (f : 𝓢(Plane, ℂ)) (s : ℝ) : ℝ :=
  (∫ y : ℝ, ‖f !₂[s, y]‖ ^ p) ^ p⁻¹

private theorem vertical_nonneg (p : ℝ) (f : 𝓢(Plane, ℂ)) (s : ℝ) : 0 ≤ verticalNorm p f s := by
  unfold verticalNorm; positivity

private theorem vertical_measurable (p : ℝ) (f : 𝓢(Plane, ℂ)) : Measurable (verticalNorm p f) := by
  have hc : Continuous (fun w : ℝ × ℝ => (!₂[w.1, w.2] : Plane)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hm := (f.continuous.comp hc).measurable.norm.pow_const p
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.pow_const _

private theorem verticalNorm_spec (p : ℝ) (hp : 2 < p) (f : 𝓢(Plane, ℂ)) :
    MemLp (verticalNorm p f) (ENNReal.ofReal p) ∧
    eLpNorm (verticalNorm p f) (ENNReal.ofReal p) volume = eLpNorm f (ENNReal.ofReal p) volume ∧
    ∀ s : ℝ, s ≠ 0 → (eLpNorm (slopeSlice f s) (ENNReal.ofReal p) volume).toReal =
      |s| ^ (-(1 / p)) * verticalNorm p f s := by
  have hp₀ : 0 < p := by linarith
  have hp₁ := (ENNReal.ofReal_pos.mpr hp₀).ne'
  let G (w : ℝ × ℝ) := ‖f !₂[w.1, w.2]‖ ^ p
  have hf := (f.memLp (ENNReal.ofReal p) volume).integrable_norm_rpow hp₁ ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp₀.le] at hf
  have hg : Integrable G := plane_volume.integrable_comp_of_integrable hf
  have he : (fun s => ‖verticalNorm p f s‖ ^ p) = fun s => ∫ y, G (s, y) := by
    funext s
    rw [Real.norm_of_nonneg (vertical_nonneg _ _ _), verticalNorm,
      Real.rpow_inv_rpow (by positivity) hp₀.ne']
  have hv : MemLp (verticalNorm p f) (ENNReal.ofReal p) := by
    rw [← integrable_norm_rpow_iff (vertical_measurable p f).aestronglyMeasurable hp₁
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp₀.le, he]
    exact hg.integral_prod_left
  refine ⟨hv, ?_, ?_⟩
  · have hi : Function.Injective (fun w : ℝ × ℝ => (!₂[w.1, w.2] : Plane)) := by
      intro w v h
      exact Prod.ext (congrArg (fun x : Plane => x 0) h) (congrArg (fun x : Plane => x 1) h)
    have hvol : ∫ w, G w = ∫ x, ‖f x‖ ^ p :=
      plane_volume.integral_comp (plane_volume.measurable.measurableEmbedding hi)
        (fun x : Plane => ‖f x‖ ^ p)
    rw [hv.eLpNorm_eq_integral_rpow_norm hp₁ ENNReal.ofReal_ne_top,
      (f.memLp _ volume).eLpNorm_eq_integral_rpow_norm hp₁ ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp₀.le, he, ← hvol, Measure.volume_eq_prod, integral_prod G hg]
  · intro s hs
    rw [((slopeSlice f s).memLp _ volume).eLpNorm_eq_integral_rpow_norm hp₁ ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp₀.le, ENNReal.toReal_ofReal (by positivity)]
    simp_rw [slopeSlice_apply f hs]
    rw [Measure.integral_comp_mul_left (fun y : ℝ => ‖f !₂[s, y]‖ ^ p), smul_eq_mul, abs_inv,
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (abs_nonneg _),
      Real.rpow_neg (abs_nonneg _), one_div, verticalNorm]

private theorem dilated_norm (p : ℝ) (hp : 2 < p) (f : 𝓢(Plane, ℂ)) {a : ℝ} (ha : a ≠ 0) :
    MemLp (fun t => verticalNorm p f (a * t)) (ENNReal.ofReal p) ∧
      (eLpNorm (fun t => verticalNorm p f (a * t)) (ENNReal.ofReal p) volume).toReal =
        |a| ^ (-(1 / p)) * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  obtain ⟨hf, he, _⟩ := verticalNorm_spec p hp f
  have hp₀ : 0 < p := by linarith
  have hp₁ := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hi := hf.integrable_norm_rpow hp₁ ENNReal.ofReal_ne_top
  have hd : MemLp (fun t => verticalNorm p f (a * t)) (ENNReal.ofReal p) := by
    have hm := (vertical_measurable p f).comp (measurable_const.mul measurable_id :
      Measurable fun t : ℝ => a * t)
    exact (integrable_norm_rpow_iff hm.aestronglyMeasurable hp₁ ENNReal.ofReal_ne_top).mp
      (hi.comp_mul_left' ha)
  refine ⟨hd, ?_⟩
  rw [← he, hd.eLpNorm_eq_integral_rpow_norm hp₁ ENNReal.ofReal_ne_top,
    hf.eLpNorm_eq_integral_rpow_norm hp₁ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp₀.le, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),
    Measure.integral_comp_mul_left (fun t => ‖verticalNorm p f t‖ ^ p) a,
    smul_eq_mul, abs_inv, Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow (abs_nonneg _), Real.rpow_neg (abs_nonneg _), one_div]

private theorem holder_three (p q r : ℝ) (hp : 2 < p) (hq : 2 < q) (hr : 2 < r)
    (hs : 1 / p + 1 / q + 1 / r = 1) {F G H : ℝ → ℝ}
    (hf : MemLp F (ENNReal.ofReal p)) (hg : MemLp G (ENNReal.ofReal q))
    (hh : MemLp H (ENNReal.ofReal r)) :
    Integrable (fun t => F t * G t * H t) ∧ (∫ t, F t * G t * H t) ≤
      (eLpNorm F (ENNReal.ofReal p) volume).toReal * (eLpNorm G (ENNReal.ofReal q) volume).toReal *
        (eLpNorm H (ENNReal.ofReal r) volume).toReal := by
  have hp₀ : 0 < p := by linarith
  have hq₀ : 0 < q := by linarith
  have hr₀ : 0 < r := by linarith
  let a := ((ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹)⁻¹
  have ha : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) a := ⟨by simp [a]⟩
  have hb : ENNReal.HolderTriple a (ENNReal.ofReal r) 1 := by
    constructor
    simp only [a, inv_inv, inv_one, ← ENNReal.ofReal_inv_of_pos hp₀,
      ← ENNReal.ofReal_inv_of_pos hq₀, ← ENNReal.ofReal_inv_of_pos hr₀]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [one_div] at hs
    rw [hs, ENNReal.ofReal_one]
  have hfg : MemLp (F * G) a := hf.mul hg
  have hfg' : eLpNorm (F * G) a volume ≤
      eLpNorm F (ENNReal.ofReal p) volume * eLpNorm G (ENNReal.ofReal q) volume :=
    eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
  have h₃ : eLpNorm (F * G * H) 1 volume ≤ eLpNorm (F * G) a volume *
      eLpNorm H (ENNReal.ofReal r) volume :=
    eLpNorm_smul_le_mul_eLpNorm hfg.aestronglyMeasurable hh.aestronglyMeasurable
  have hi : Integrable (F * G * H) := hfg.integrable_mul hh
  refine ⟨hi, ?_⟩
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hf.eLpNorm_ne_top
    hg.eLpNorm_ne_top) hh.eLpNorm_ne_top) (h₃.trans (mul_le_mul_left hfg' _))
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_eNorm hi.1,
    ← integral_norm_eq_lintegral_eNorm hi.1] at ht
  apply le_trans _ ht
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm (F * G * H)

private theorem slice_holder (p q r : ℝ) (hp : 2 < p) (hq : 2 < q) (hr : 2 < r)
    (hs : 1 / p + 1 / q + 1 / r = 1) (f g h : 𝓢(Plane, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun t => verticalNorm p f (δ * t) * verticalNorm q g t *
      verticalNorm r h (-(1 + δ) * t)) ∧
    (∫ t, verticalNorm p f (δ * t) * verticalNorm q g t * verticalNorm r h (-(1 + δ) * t)) ≤
      δ ^ (-(1 / p)) * (eLpNorm f (ENNReal.ofReal p) volume).toReal *
        (eLpNorm g (ENNReal.ofReal q) volume).toReal *
          (eLpNorm h (ENNReal.ofReal r) volume).toReal := by
  obtain ⟨hf, he⟩ := dilated_norm p hp f hδ.ne'
  obtain ⟨hg, he', _⟩ := verticalNorm_spec q hq g
  obtain ⟨hh, he''⟩ := dilated_norm r hr h (neg_ne_zero.mpr (show 1 + δ ≠ 0 by positivity))
  obtain ⟨hi, hb⟩ := holder_three p q r hp hq hr hs hf hg hh
  refine ⟨hi, hb.trans ?_⟩
  rw [he, he', he'', abs_of_pos hδ, abs_neg, abs_of_pos (by positivity)]
  have hr₀ : 0 < r := by linarith
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ENNReal.toReal_nonneg
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (by positivity))))
      (by positivity)

private theorem sector_bound (p q r : ℝ) (hp : 2 < p) (hq : 2 < q) (hr : 2 < r)
    (hs : 1 / p + 1 / q + 1 / r = 1) :
    ∃ K : ℝ, ∀ f g h : 𝓢(Plane, ℂ), ‖sector f g h‖ ≤
      K * (eLpNorm f (ENNReal.ofReal p) volume).toReal *
        (eLpNorm g (ENNReal.ofReal q) volume).toReal *
          (eLpNorm h (ENNReal.ofReal r) volume).toReal := by
  have hp₀ : 0 < p := by linarith
  have hr₀ : 0 < r := by linarith
  let η := (1 - 2 / p) / 2
  have hx : 2 / p < 1 := (div_lt_one hp₀).mpr hp
  have hy : 0 < 2 / p := by positivity
  have hη : η ∈ Set.Ioo (0 : ℝ) 1 := by unfold η; constructor <;> linarith
  obtain ⟨K, hK, hk⟩ := signForm_bound p q r η hp hq hr hs hη
  let α := -η - 2 / p
  have hα : -1 < α := by unfold α η; linarith
  let I := Set.Ioo (0 : ℝ) 1
  have hi : IntegrableOn (fun δ : ℝ => δ ^ α) I :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hα
  refine ⟨(∫ δ in I, δ ^ α) * (π / 3 * K), fun f g h => ?_⟩
  let P := (eLpNorm f (ENNReal.ofReal p) volume).toReal
  let Q := (eLpNorm g (ENNReal.ofReal q) volume).toReal
  let R := (eLpNorm h (ENNReal.ofReal r) volume).toReal
  let A := π / 3 * K
  let G (δ t : ℝ) := (|t| / 3 : ℝ) * (Complex.I * π * signForm δ
    (slopeSlice f (δ * t)) (slopeSlice g t) (slopeSlice h (-(1 + δ) * t)))
  let H (δ t : ℝ) := verticalNorm p f (δ * t) * verticalNorm q g t *
    verticalNorm r h (-(1 + δ) * t)
  have hb (δ : ℝ) (hd : δ ∈ I) : ‖∫ t, G δ t‖ ≤ δ ^ α * (A * P * Q * R) := by
    have hd₀ := hd.1
    obtain ⟨hint, hh⟩ := slice_holder p q r hp hq hr hs f g h hd₀
    let B := A * δ ^ (-η) * δ ^ (-(1 / p))
    have hB : 0 ≤ B := by unfold B A; positivity
    have hpoint : ∀ᵐ t : ℝ, ‖G δ t‖ ≤ B * H δ t := by
      have ht : ∀ᵐ t : ℝ, t ≠ 0 := by simp [MeasureTheory.ae_iff]
      filter_upwards [ht] with t ht
      have ht₀ := abs_pos.mpr ht
      have hsign := hk δ ⟨hd.1, hd.2.le⟩ (slopeSlice f (δ * t)) (slopeSlice g t)
        (slopeSlice h (-(1 + δ) * t))
      rw [(verticalNorm_spec p hp f).2.2 _ (mul_ne_zero hd₀.ne' ht),
        (verticalNorm_spec q hq g).2.2 _ ht,
        (verticalNorm_spec r hr h).2.2 _ (mul_ne_zero (neg_ne_zero.mpr (by positivity)) ht),
        abs_mul, abs_of_pos hd₀, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 + δ),
        Real.mul_rpow hd₀.le ht₀.le, Real.mul_rpow (by positivity) ht₀.le] at hsign
      unfold G
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsign Real.pi_pos.le)
        (by positivity)).trans ?_
      have hc : |t| * |t| ^ (-(1 / p)) * |t| ^ (-(1 / q)) * |t| ^ (-(1 / r)) = 1 := by
        rw [mul_assoc (|t| * _), mul_assoc |t|, ← Real.rpow_add ht₀, ← Real.rpow_add ht₀,
          show -(1 / p) + (-(1 / q) + -(1 / r)) = -1 by linarith, Real.rpow_neg_one,
          mul_inv_cancel₀ ht₀.ne']
      have ht' : 0 ≤ H δ t := mul_nonneg (mul_nonneg (vertical_nonneg _ _ _)
        (vertical_nonneg _ _ _)) (vertical_nonneg _ _ _)
      apply le_trans _ (mul_le_of_le_one_right (mul_nonneg hB ht')
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ 1 + δ)
          (neg_nonpos.mpr (by positivity) : -(1 / r) ≤ 0)))
      conv_rhs =>
        rw [← mul_one (_ * _)]
        rhs
        rw [← hc]
      unfold B A H
      exact le_of_eq (by ring)
    apply (norm_integral_le_of_norm_le (hint.const_mul B) hpoint).trans
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hh hB).trans
    have he : δ ^ α = δ ^ (-η) * δ ^ (-(1 / p)) * δ ^ (-(1 / p)) := by
      rw [← Real.rpow_add hd₀, ← Real.rpow_add hd₀]
      congr 1; unfold α; ring
    rw [he]
    unfold B P Q R
    exact le_of_eq (by ring)
  change ‖∫ δ in I, ∫ t, G δ t‖ ≤ _
  apply le_trans (norm_integral_le_of_norm_le (hi.mul_const (A * P * Q * R))
    (by filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)] with δ hd
        using hb δ hd))
  rw [integral_mul_const]
  unfold A P Q R
  exact le_of_eq (by ring)

/--
Resolved true: Gressman, He, Kovač, Street, Thiele and Yung proved that the principal value of their
determinantal form exists for Schwartz functions (Section 2.1) and is bounded by `C ‖f‖_p ‖g‖_q
‖h‖_r` exactly in the range `2 < p, q, r < ∞`, `1/p + 1/q + 1/r = 1` (Theorem 1, which also shows
failure outside it); the AIM list cites their paper as the answer. Source: AIM workshop Carleson
theorems and multilinear operators (2015), open problems compiled by S. Guo,
https://aimath.org/pastworkshops/multilinopsproblems.pdf, Question 6 (B. Street); resolution: P.
Gressman, D. He, V. Kovač, B. Street, C. Thiele and P.-L. Yung, On a trilinear singular integral
form with determinantal kernel, Proc. Amer. Math. Soc. 144 (2016), 3465-3477, arXiv:1510.01069,
Theorem 1 for the form (1.1): |Λ(f, g, h)| ≲_{p,q,r} ‖f‖_p ‖g‖_q ‖h‖_r whenever 2 < p, q, r < ∞ and
1/p + 1/q + 1/r = 1, and the a priori estimate fails for every other 1 ≤ p, q, r ≤ ∞; Section 2.1:
the principal value (limit of the integrals over |det[1 1 1; x y z]| > ε) exists for Schwartz f, g,
h; Section 3.2: det[1 1 1; x y z] = 3 det(x y) when x + y + z = 0; the AIM list itself cites
Gressman et al. as the answer, https://doi.org/10.1090/proc/13007.
-/
public theorem determinantalTrilinearBound_holds : determinantalTrilinearBound := by
  intro p q r hp hq hr hs
  obtain ⟨A, hA⟩ := sector_bound p q r hp hq hr hs
  obtain ⟨B, hB⟩ := sector_bound q p r hq hp hr (by linarith)
  obtain ⟨C, hC⟩ := sector_bound q r p hq hr hp (by linarith)
  obtain ⟨D, hD⟩ := sector_bound r q p hr hq hp (by linarith)
  obtain ⟨E, hE⟩ := sector_bound r p q hr hp hq (by linarith)
  obtain ⟨F, hF⟩ := sector_bound p r q hp hr hq (by linarith)
  refine ⟨A + B + C + D + E + F, fun f g h => ⟨_, tendsto_truncated f g h, ?_⟩⟩
  calc
    _ ≤ ‖sector f g h‖ + ‖sector g f h‖ + ‖sector g h f‖ + ‖sector h g f‖ +
        ‖sector h f g‖ + ‖sector f h g‖ := by
      apply (norm_sub_le _ _).trans
      refine add_le_add_left ?_ _
      apply (norm_add_le _ _).trans
      refine add_le_add_left ?_ _
      apply (norm_sub_le _ _).trans
      refine add_le_add_left ?_ _
      apply (norm_add_le _ _).trans
      exact add_le_add_left (norm_sub_le _ _) _
    _ ≤ _ := by
      apply le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (hA f g h) (hB g f h)) (hC g h f)) (hD h g f)) (hE h f g)) (hF f h g))
      exact le_of_eq (by ring)

end MathlibExt.Analysis.DeterminantalTrilinearFormBoundAIMAnalysisProblem65Wanted
