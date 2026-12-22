/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.MixedDifference
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scale-induced gene–environment interactions

Use the product of two centered predictor laws and one common additive residual law.
In this orthogonal design the coefficients are population moment ratios, equal to least-squares
projection coefficients when the response is square-integrable. Subtracting a response depending
on just one predictor leaves the interaction moment unchanged. The remaining integrand is a
rectangular second difference.
-/

@[expose] public section

open MeasureTheory Set SignType

namespace StatisticalGenetics

/-- The orthogonal population projection coefficient `E[X Y] / E[X²]` under a measure `P`.
For a centered predictor orthogonal to the other columns and of positive finite variance,
this is its regression coefficient when the response is square-integrable. Division by zero
returns zero in Lean; no statistical interpretation is intended in that case.

Sources: Sadowski, Dahl, Zaitlen and Border, *The geometry of G × E*, S1 Appendix,
Eqs. (1)–(2), https://doi.org/10.1371/journal.pgen.1012073.s001. -/
noncomputable def projectionSlope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) : ℝ := (∫ t, X t * Y t ∂P) / ∫ t, X t ^ 2 ∂P

/-- The transformed conditional mean at additive signal `x`, namely `∫ φ (x + r) dρ(r)`,
using the **same** residual law `ρ` at every signal value. The integral is a conditional
expectation in the independent additive-noise model when `ρ` is a probability law and
the translated response is integrable.

Sources: Sadowski, Dahl, Zaitlen and Border, *The geometry of G × E*, S1 Appendix,
Assumption A4, https://doi.org/10.1371/journal.pgen.1012073.s001. -/
noncomputable def residualMean (ρ : Measure ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ r, φ (x + r) ∂ρ

private lemma integral_pos_on {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w f : Ω → ℝ} (hw : 0 < P (Function.support w)) (hi : Integrable f P)
    (hz : ∀ x, w x = 0 → f x = 0) (hp : ∀ x, w x ≠ 0 → 0 < f x) : 0 < ∫ x, f x ∂P := by
  have hn : 0 ≤ f := fun x => by
    by_cases h : w x = 0
    · exact (hz x h).ge
    · exact (hp x h).le
  apply (integral_pos_iff_support_of_nonneg hn hi).2
  exact hw.trans_le (measure_mono fun x hx => (hp x hx).ne')

private lemma sign_integral_on {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w f : Ω → ℝ} {s : SignType} (hw : 0 < P (Function.support w)) (hi : Integrable f P)
    (hz : ∀ x, w x = 0 → f x = 0) (hs : ∀ x, w x ≠ 0 → sign (f x) = s) :
    sign (∫ x, f x ∂P) = s := by
  cases s with
  | zero =>
    have h : f = 0 := funext fun x => by
      by_cases hx : w x = 0
      · exact hz x hx
      · exact sign_eq_zero_iff.mp (hs x hx)
    simp [h]
  | pos => exact sign_pos (integral_pos_on hw hi hz fun x hx => sign_eq_one_iff.mp (hs x hx))
  | neg =>
    have h := integral_pos_on (f := fun x => -f x) hw hi.neg
      (fun x hx => by simp [hz x hx]) (fun x hx => neg_pos.mpr (sign_eq_neg_one_iff.mp (hs x hx)))
    rw [integral_neg] at h
    exact sign_neg (neg_pos.mp h)

private lemma sign_integral_guard {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w f : Ω → ℝ} {s : SignType} {q : Prop} (hw : 0 < P (Function.support w))
    (hi : Integrable f P) (hz : ∀ x, w x = 0 → f x = 0)
    (hs : ∀ x, w x ≠ 0 → (f x ≠ 0 ∨ q) → sign (f x) = s)
    (h : (∫ x, f x ∂P) ≠ 0 ∨ q) : sign (∫ x, f x ∂P) = s := by
  rcases h with hn | hq
  · have hp : 0 < P (Function.support f) := pos_iff_ne_zero.mpr fun h₀ =>
      hn (integral_eq_zero_of_ae (P.measure_support_eq_zero_iff.mp h₀))
    exact sign_integral_on hp hi (fun _ h => h) fun x hx =>
      hs x (fun h => hx (hz x h)) (Or.inl hx)
  · exact sign_integral_on hw hi hz fun x hx => hs x hx (Or.inr hq)

private lemma sign_expectation {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {f : ℝ → ℝ}
    {s : SignType} (hi : Integrable f ρ) (hs : ∀ x, sign (f x) = s) :
    sign (∫ x, f x ∂ρ) = s :=
  sign_integral_on (w := fun _ => 1) (by simp [Function.support]) hi
    (by simp) (fun x _ => hs x)

private lemma mainDifference {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {φ : ℝ → ℝ}
    (hm : StrictMono φ) (hi : ∀ x, Integrable (fun r => φ (x + r)) ρ) (x t : ℝ) :
    sign (residualMean ρ φ (x + t) - residualMean ρ φ x) = sign t := by
  unfold residualMean
  rw [← integral_sub (hi _) (hi _)]
  apply sign_expectation ((hi _).sub (hi _))
  intro r
  rcases lt_trichotomy t 0 with h | rfl | h
  · exact (sign_neg (sub_neg.mpr (hm (by linarith)))).trans (sign_neg h).symm
  · simp
  · exact (sign_pos (sub_pos.mpr (hm (by linarith)))).trans (sign_pos h).symm

private lemma interactionDifference {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {φ : ℝ → ℝ}
    {k : SignType} (hc : (k = 1 ∧ ConvexOn ℝ univ φ) ∨ (k = -1 ∧ ConcaveOn ℝ univ φ))
    (hi : ∀ x, Integrable (fun r => φ (x + r)) ρ) (u v : ℝ) :
    let d := residualMean ρ φ (u + v) - residualMean ρ φ u - residualMean ρ φ v
      + residualMean ρ φ 0
    (d ≠ 0 ∨ (k = 1 ∧ StrictConvexOn ℝ univ φ) ∨ (k = -1 ∧ StrictConcaveOn ℝ univ φ)) →
      sign d = k * sign u * sign v := by
  dsimp only
  unfold residualMean
  have h₁ : Integrable (fun r => φ (u + v + r) - φ (u + r)) ρ := (hi _).sub (hi _)
  have h₂ : Integrable (fun r => φ (u + v + r) - φ (u + r) - φ (v + r)) ρ := h₁.sub (hi _)
  rw [← integral_sub (hi (u + v)) (hi u), ← integral_sub h₁ (hi v), ← integral_add h₂ (hi 0)]
  apply sign_integral_guard (w := fun _ => 1) (by simp [Function.support]) (h₂.add (hi 0)) (by simp)
  intro r _ hn
  change sign (φ (u + v + r) - φ (u + r) - φ (v + r) + φ (0 + r)) = _
  change (φ (u + v + r) - φ (u + r) - φ (v + r) + φ (0 + r) ≠ 0 ∨ _) at hn
  rw [zero_add, show u + v + r = r + u + v by ring, add_comm u r, add_comm v r] at hn ⊢
  let D := fun f : ℝ → ℝ => f (r + u + v) - f (r + u) - f (r + v) + f r
  have hneg : D (-φ) = -D φ := by dsimp [D]; ring
  rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  · simp only [one_mul]
    rcases hn with hd | ⟨_, hs⟩ | ⟨hx, _⟩
    · exact hc.sign_mixedDifference_of_ne_zero r u v hd
    · exact hs.sign_mixedDifference r u v
    · contradiction
  · have h : sign (D (-φ)) = sign u * sign v := by
      rcases hn with hd | ⟨hx, _⟩ | ⟨_, hs⟩
      · apply hc.neg.sign_mixedDifference_of_ne_zero
        change D (-φ) ≠ 0
        rw [hneg]
        exact neg_ne_zero.mpr hd
      · contradiction
      · exact hs.neg.sign_mixedDifference r u v
    rw [hneg, Left.sign_neg] at h
    simpa [D] using congrArg Neg.neg h

private lemma sign_projection {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y C : Ω → ℝ} {s : SignType} {q : Prop} (hv : 0 < ∫ z, X z ^ 2 ∂P)
    (hy : Integrable (fun z => X z * Y z) P) (hc : Integrable (fun z => X z * C z) P)
    (hzero : ∫ z, X z * C z ∂P = 0)
    (hs : ∀ z, X z ≠ 0 → (X z * (Y z - C z) ≠ 0 ∨ q) → sign (X z * (Y z - C z)) = s)
    (hguard : projectionSlope P X Y ≠ 0 ∨ q) : sign (projectionSlope P X Y) = s := by
  have hi : Integrable (fun z => X z ^ 2) P := by
    by_contra h
    rw [integral_undef h] at hv
    exact hv.false
  have hw := (integral_pos_iff_support_of_nonneg (f := fun z => X z ^ 2)
    (fun z => sq_nonneg _) hi).1 hv
  have hw' : 0 < P (Function.support X) := by simpa [Function.support] using hw
  have hguard' : (∫ z, X z * Y z - X z * C z ∂P) ≠ 0 ∨ q := by
    rw [integral_sub hy hc, hzero, sub_zero]
    exact hguard.imp_left fun hn h0 => hn (by simp [projectionSlope, h0])
  have h := sign_integral_guard (f := fun z => X z * Y z - X z * C z) hw' (hy.sub hc)
    (fun z hz => by simp [hz])
    (fun z hz hn => by
      simpa only [mul_sub] using hs z hz (by simpa only [mul_sub] using hn)) hguard'
  change sign (∫ z, X z * Y z - X z * C z ∂P) = s at h
  rw [integral_sub hy hc, hzero, sub_zero] at h
  simpa [projectionSlope, div_eq_mul_inv, sign_mul, sign_pos (inv_pos.mpr hv)] using h

private lemma cancel_orientation (x : ℝ) (hx : x ≠ 0) (s : SignType) :
    sign x * (s * sign x) = s := by
  rcases hx.lt_or_gt with h | h <;> simp [sign_neg, sign_pos, h]

/-- In the product law of independent, centered, real exposure `e` and genotype `g` with
positive finite second moments, transform the additive signal `a e + b g + r` by a strictly
increasing `φ`. The residual has one common probability law `ρ` independent of both predictors;
any intercept may be absorbed into that law. Suppose every translate of `φ` is residual-integrable,
and each of `e`, `g` and `eg` times the residual mean is integrable for the full signal and the
three signals obtained by zeroing one or both effects. For convexity take `k = +1`; for concavity
take `k = -1`. The two main slopes have signs `sgn a`, `sgn b`. A nonzero interaction has sign `k`
times their product; with strict curvature this sign identity also holds without any nonzero
hypothesis. Zero main effects are included. These are population moment ratios, not estimates.

Sources: Sadowski, Dahl, Zaitlen and Border, *The geometry of G × E*, Theorem 1 and S1 Appendix,
A1–A4 and Eqs. (1)–(2), https://doi.org/10.1371/journal.pgen.1012073. The exact statement with
explicit moment conditions is derived here without a Taylor approximation. -/
theorem commonResidual_signRule (μ ν ρ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (φ : ℝ → ℝ) (a b : ℝ) (k : SignType)
    (hm : StrictMono φ)
    (hk : (k = 1 ∧ ConvexOn ℝ univ φ) ∨ (k = -1 ∧ ConcaveOn ℝ univ φ))
    (hr : ∀ x, Integrable (fun r => φ (x + r)) ρ)
    (he : ∫ e, e ∂μ = 0) (hg : ∫ g, g ∂ν = 0)
    (ve : 0 < ∫ e, e ^ 2 ∂μ) (vg : 0 < ∫ g, g ^ 2 ∂ν)
    (hi : ∀ w ∈ [Prod.fst, Prod.snd, fun z : ℝ × ℝ => z.1 * z.2],
      ∀ u ∈ [0, a], ∀ v ∈ [0, b], Integrable
        (fun z => w z * residualMean ρ φ (u * z.1 + v * z.2)) (μ.prod ν)) :
    let Y := fun z : ℝ × ℝ => residualMean ρ φ (a * z.1 + b * z.2)
    let A := projectionSlope (μ.prod ν) Prod.fst Y
    let B := projectionSlope (μ.prod ν) Prod.snd Y
    let I := projectionSlope (μ.prod ν) (fun z => z.1 * z.2) Y
    sign A = sign a ∧ sign B = sign b ∧
      ((I ≠ 0 ∨ (k = 1 ∧ StrictConvexOn ℝ univ φ) ∨ (k = -1 ∧ StrictConcaveOn ℝ univ φ)) →
        sign I = k * sign A * sign B) := by
  let F := residualMean ρ φ
  let W := fun z : ℝ × ℝ => z.1 * z.2
  have iE := hi Prod.fst (by simp)
  have iG := hi Prod.snd (by simp)
  have iW := hi W (by simp [W])
  have vE : 0 < ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ.prod ν := by
    simpa using (show 0 < ∫ z : ℝ × ℝ, z.1 ^ 2 * (1 : ℝ) ∂μ.prod ν by
      rw [integral_prod_mul (fun e : ℝ => e ^ 2) (fun _ : ℝ => (1 : ℝ))]; simpa using ve)
  have vG : 0 < ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ.prod ν := by
    simpa using (show 0 < ∫ z : ℝ × ℝ, (1 : ℝ) * z.2 ^ 2 ∂μ.prod ν by
      rw [integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun g : ℝ => g ^ 2)]; simpa using vg)
  have vW : 0 < ∫ z, W z ^ 2 ∂μ.prod ν := by
    simp only [W, mul_pow]
    rw [integral_prod_mul (fun e : ℝ => e ^ 2) (fun g : ℝ => g ^ 2)]
    exact mul_pos ve vg
  have hA : sign (projectionSlope (μ.prod ν) Prod.fst
      (fun z => F (a * z.1 + b * z.2))) = sign a := by
    apply sign_projection (q := True) (C := fun z => F (b * z.2)) vE (iE a (by simp) b (by simp))
    · simpa [F] using iE 0 (by simp) b (by simp)
    · rw [integral_prod_mul (fun e : ℝ => e) (fun g => F (b * g)), he, zero_mul]
    · intro z hz _
      rw [sign_mul, add_comm (a * z.1), mainDifference hm hr, sign_mul]
      exact cancel_orientation z.1 hz _
    · exact Or.inr trivial
  have hB : sign (projectionSlope (μ.prod ν) Prod.snd
      (fun z => F (a * z.1 + b * z.2))) = sign b := by
    apply sign_projection (q := True) (C := fun z => F (a * z.1)) vG (iG a (by simp) b (by simp))
    · simpa [F] using iG a (by simp) 0 (by simp)
    · simp_rw [mul_comm (Prod.snd _)]
      rw [integral_prod_mul (fun e => F (a * e)) (fun g : ℝ => g), hg, mul_zero]
    · intro z hz _
      rw [sign_mul, mainDifference hm hr, sign_mul]
      exact cancel_orientation z.2 hz _
    · exact Or.inr trivial
  refine ⟨hA, hB, ?_⟩
  intro hguard
  change sign (projectionSlope (μ.prod ν) W (fun z => F (a * z.1 + b * z.2))) = _
  rw [hA, hB]
  let C := fun z : ℝ × ℝ => F (a * z.1) + F (b * z.2) - F 0
  have i₁ : Integrable (fun z => W z * F (a * z.1)) (μ.prod ν) := by
    simpa [W, F] using iW a (by simp) 0 (by simp)
  have i₂ : Integrable (fun z => W z * F (b * z.2)) (μ.prod ν) := by
    simpa [W, F] using iW 0 (by simp) b (by simp)
  have i₀ : Integrable (fun z => W z * F 0) (μ.prod ν) := by
    simpa [W, F] using iW 0 (by simp) 0 (by simp)
  have i₁₂ : Integrable (fun z => W z * F (a * z.1) + W z * F (b * z.2)) (μ.prod ν) := i₁.add i₂
  apply sign_projection (X := W) (C := C) vW (iW a (by simp) b (by simp)) _ _ _ hguard
  · simp only [C, mul_sub, mul_add]
    exact i₁₂.sub i₀
  · simp only [C, mul_sub, mul_add]
    rw [integral_sub i₁₂ i₀, integral_add i₁ i₂]
    have h₁ : ∀ z : ℝ × ℝ, W z * F (a * z.1) = (z.1 * F (a * z.1)) * z.2 := fun z => by
      dsimp [W]; ring
    have h₂ (z : ℝ × ℝ) (y : ℝ) : W z * y = z.1 * (z.2 * y) := mul_assoc _ _ _
    simp_rw [h₁, h₂]
    rw [integral_prod_mul (fun e => e * F (a * e)) (fun g : ℝ => g),
      integral_prod_mul (fun e : ℝ => e) (fun g => g * F (b * g)),
      integral_prod_mul (fun e : ℝ => e) (fun g : ℝ => g * F 0), he, hg]
    ring
  · intro z hz hn
    have hE : z.1 ≠ 0 := (mul_ne_zero_iff.mp hz).1
    have hG : z.2 ≠ 0 := (mul_ne_zero_iff.mp hz).2
    change sign (W z * (F (a * z.1 + b * z.2) - C z)) = _
    rw [show F (a * z.1 + b * z.2) - C z =
      F (a * z.1 + b * z.2) - F (a * z.1) - F (b * z.2) + F 0 by dsimp [C]; ring] at hn ⊢
    rw [sign_mul, interactionDifference hk hr _ _ (hn.imp_left fun h => (mul_ne_zero_iff.mp h).2)]
    simp only [W, sign_mul]
    rcases hE.lt_or_gt with he' | he' <;> rcases hG.lt_or_gt with hg' | hg' <;>
      simp [he', hg', sign_neg, sign_pos, mul_assoc]

/-- The centered level of a fair binary predictor: `false` is `-1/2` and `true` is `1/2`.

Sources: centered coding for the example derived here from the binary design in Sadowski,
Dahl, Zaitlen and Border, Methods, https://doi.org/10.1371/journal.pgen.1012073. -/
noncomputable def centeredLevel (i : Bool) : ℝ := if i then 1 / 2 else -(1 / 2)

/-- Conditional expectation of `f(Y)` in a four-cell example. In the lower diagonal cell
`Y` is uniform on `{-3,1}` and in the upper diagonal cell it is uniform on `{-1,3}`.
In each off-diagonal cell its masses at `-4,0,4` are `1/8,3/4,1/8`. The two binary
predictors are independently fair (each cell has weight `1/4`).

Sources: counterexample derived here to distinguish homogeneous variance from Assumption A4
of Sadowski, Dahl, Zaitlen and Border, https://doi.org/10.1371/journal.pgen.1012073.s001. -/
noncomputable def homoskedasticCellMean (f : ℝ → ℝ) (e g : Bool) : ℝ :=
  if e = g then
    if e then (f (-1) + f 3) / 2 else (f (-3) + f 1) / 2
  else (f (-4) + 6 * f 0 + f 4) / 8

/-- In the balanced four-cell law `homoskedasticCellMean`, the original conditional means
are `e + g` in centered coordinates and the conditional variance is four in every cell.
For the strictly increasing, strictly convex transformation `x ↦ 2 ^ x`, the unique
saturated fit to the transformed conditional means has intercept `693/256`, positive
main slopes `51/32, 51/32`, and negative interaction `-13/64`. Thus common variance
alone does not imply the common-residual sign rule.

Sources: derived counterexample to the homogeneous-variance formulation of Sadowski,
Dahl, Zaitlen and Border, Theorem 1, https://doi.org/10.1371/journal.pgen.1012073;
the common-residual independence condition is S1 Appendix, A4. -/
theorem homoskedastic_exp_counterexample :
    StrictMono (fun x : ℝ => (2 : ℝ) ^ x) ∧
    StrictConvexOn ℝ univ (fun x : ℝ => (2 : ℝ) ^ x) ∧
    (∀ e g, homoskedasticCellMean id e g = centeredLevel e + centeredLevel g ∧
      homoskedasticCellMean (fun y => (y - (centeredLevel e + centeredLevel g)) ^ 2) e g = 4) ∧
    (∀ m a b c : ℝ, (∀ e g, homoskedasticCellMean (fun x => (2 : ℝ) ^ x) e g =
      m + a * centeredLevel e + b * centeredLevel g + c * (centeredLevel e * centeredLevel g)) ↔
      m = 693 / 256 ∧ a = 51 / 32 ∧ b = 51 / 32 ∧ c = -(13 / 64)) := by
  refine ⟨Real.strictMono_rpow_of_base_gt_one (by norm_num), ⟨convex_univ, ?_⟩, ?_, ?_⟩
  · intro x _ y _ hxy a b ha hb hab
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := strictConvexOn_exp.2 (mem_univ (Real.log 2 * x)) (mem_univ (Real.log 2 * y))
      (fun he => hxy (mul_left_cancel₀ hl.ne' he)) ha hb hab
    simpa only [smul_eq_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_add,
      mul_left_comm (Real.log 2)] using h
  · intro e g
    cases e <;> cases g <;> norm_num [homoskedasticCellMean, centeredLevel]
  · intro m a b c
    have cells (e g : Bool) : homoskedasticCellMean (fun x => (2 : ℝ) ^ x) e g =
        if e = g then (if e then 17 / 4 else 17 / 16) else 353 / 128 := by
      cases e <;> cases g <;>
        norm_num [homoskedasticCellMean, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    constructor
    · intro h
      have h₀ := h false false
      have h₁ := h false true
      have h₂ := h true false
      have h₃ := h true true
      norm_num [cells, centeredLevel] at h₀ h₁ h₂ h₃
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩ e g
      cases e <;> cases g <;> norm_num [cells, centeredLevel]

end StatisticalGenetics
