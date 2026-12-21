/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Fubini extensions and the exact law of large numbers

A **Fubini extension** of a product `(Ω × I, P ⊗ ν)` of two probability spaces is a probability
space on `Ω × I` whose σ-algebra contains the product σ-algebra, whose measure agrees with
`P ⊗ ν` on product-measurable sets, and on which Fubini's theorem holds for every integrable
function. A family of random variables `(X_x)_{x ∈ I}` is **essentially pairwise independent**
if, for `ν`-almost every `x`, `X_x` is independent of `X_y` for `ν`-almost every `y`.

On a Fubini extension of two probability spaces, an essentially pairwise independent bounded
process that is integrable on the extension satisfies an exact law of large numbers: every
average over the index space with a bounded measurable weight is almost surely equal to the
corresponding average of the means.

## Main definitions

* `ProbabilityTheory.IsFubiniExtension P ν mW Q`: `(Ω × I, mW, Q)` is a Fubini extension of
  `(Ω × I, P ⊗ ν)`.
* `ProbabilityTheory.IsEssPairwiseIndep P ν X`: the family `X : I → Ω → β` is essentially pairwise
  independent.

## Main results

* `isFubiniExtension_prod`: the product space itself is a Fubini extension (Fubini's theorem).
* `IsFubiniExtension.ae_integral_mul_eq`: the **exact law of large numbers** for weighted averages.

## References

* Y. Sun, *The exact law of large numbers via Fubini extension and characterization of insurable
  risks*, J. Econom. Theory 126 (2006), 31–69, Definition 2.2 and Theorem 2.8.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace ProbabilityTheory

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]

/-- **Fubini extension.** The σ-algebra `mW` on `Ω × I` contains the product σ-algebra, the
probability measure `Q` agrees with `P ⊗ ν` on product-measurable sets, and every `Q`-integrable
`f` has `ν`-a.e. `P`-integrable sections, `P`-a.e. `ν`-integrable sections, integrable iterated
integrals, and `∫ f dQ` equal to both iterated integrals.

Source: Y. Sun (2006), J. Econom. Theory 126, Definition 2.2. -/
structure IsFubiniExtension (P : Measure Ω) (ν : Measure I) (mW : MeasurableSpace (Ω × I))
    (Q : Measure[mW] (Ω × I)) : Prop where
  /-- The product σ-algebra is contained in `mW`. -/
  le : (Prod.instMeasurableSpace : MeasurableSpace (Ω × I)) ≤ mW
  /-- `Q` extends the product measure. -/
  prod_apply : ∀ s, @MeasurableSet (Ω × I) Prod.instMeasurableSpace s → Q s = P.prod ν s
  /-- Almost every section in `ω` is integrable. -/
  integrable_left : ∀ f : Ω × I → ℝ, Integrable f Q → ∀ᵐ x ∂ν, Integrable (fun ω => f (ω, x)) P
  /-- Almost every section in `x` is integrable. -/
  integrable_right : ∀ f : Ω × I → ℝ, Integrable f Q → ∀ᵐ ω ∂P, Integrable (fun x => f (ω, x)) ν
  /-- The integral over `Ω` is integrable in `x`. -/
  integrable_integral_left : ∀ f : Ω × I → ℝ, Integrable f Q →
    Integrable (fun x => ∫ ω, f (ω, x) ∂P) ν
  /-- The integral over `I` is integrable in `ω`. -/
  integrable_integral_right : ∀ f : Ω × I → ℝ, Integrable f Q →
    Integrable (fun ω => ∫ x, f (ω, x) ∂ν) P
  /-- Fubini's identity, integrating over `Ω` first. -/
  integral_eq_left : ∀ f : Ω × I → ℝ, Integrable f Q → ∫ z, f z ∂Q = ∫ x, ∫ ω, f (ω, x) ∂P ∂ν
  /-- Fubini's identity, integrating over `I` first. -/
  integral_eq_right : ∀ f : Ω × I → ℝ, Integrable f Q → ∫ z, f z ∂Q = ∫ ω, ∫ x, f (ω, x) ∂ν ∂P

/-- **Essential pairwise independence.** For `ν`-almost every `x`, the random variable `X x` is
independent of `X y` for `ν`-almost every `y`.

Source: Y. Sun (2006), J. Econom. Theory 126, Definition 2.7. -/
def IsEssPairwiseIndep (P : Measure Ω) (ν : Measure I) {β : Type*} [MeasurableSpace β]
    (X : I → Ω → β) : Prop :=
  ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, IndepFun (X x) (X y) P

/-- **The product is a Fubini extension.** For σ-finite `P` and `ν`, `(Ω × I, P ⊗ ν)` with the
product σ-algebra is a Fubini extension of itself; this is Fubini's theorem.

Source: Y. Sun (2006), J. Econom. Theory 126, remark after Definition 2.2. -/
theorem isFubiniExtension_prod (P : Measure Ω) (ν : Measure I) [SFinite P] [SFinite ν] :
    IsFubiniExtension P ν inferInstance (P.prod ν) where
  le := le_rfl
  prod_apply _ _ := rfl
  integrable_left _ hf := hf.prod_left_ae
  integrable_right _ hf := hf.prod_right_ae
  integrable_integral_left _ hf := hf.integral_prod_right
  integrable_integral_right _ hf := hf.integral_prod_left
  integral_eq_left _ hf := integral_prod_symm _ hf
  integral_eq_right _ hf := integral_prod _ hf

namespace IsFubiniExtension

variable {P : Measure Ω} {ν : Measure I} {mW : MeasurableSpace (Ω × I)} {Q : Measure[mW] (Ω × I)}

/-- **A Fubini extension of probability spaces is a probability space.** If `P` and `ν` are
probability measures, so is every Fubini extension `Q` of `P ⊗ ν`, since `Q` agrees with `P ⊗ ν`
on `Ω × I`.

Source: Y. Sun (2006), J. Econom. Theory 126, Definition 2.2. -/
theorem isProbabilityMeasure (hQ : IsFubiniExtension P ν mW Q) [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] : IsProbabilityMeasure Q :=
  ⟨by rw [hQ.prod_apply _ MeasurableSet.univ, ← univ_prod_univ, Measure.prod_prod]; simp⟩

/-- A function of `ω` that is `P`-a.e. strongly measurable is `Q`-a.e. strongly measurable as a
function on `Ω × I`. -/
private theorem aestronglyMeasurable_fst (hQ : IsFubiniExtension P ν mW Q) [SFinite ν]
    {g : Ω → ℝ} (hg : AEStronglyMeasurable g P) :
    AEStronglyMeasurable[mW] (fun z : Ω × I => g z.1) Q := by
  obtain ⟨g', hg'm, hgg'⟩ := hg
  refine ⟨fun z => g' z.1, (hg'm.comp_measurable measurable_fst).mono hQ.le, ?_⟩
  rw [EventuallyEq, ae_iff] at hgg' ⊢
  set N := toMeasurable P {ω | ¬g ω = g' ω}
  have hN0 : P N = 0 := by rw [measure_toMeasurable]; exact hgg'
  refine measure_mono_null (t := N ×ˢ univ)
    (fun z hz => ⟨subset_toMeasurable _ _ hz, mem_univ _⟩) ?_
  rw [hQ.prod_apply _ ((measurableSet_toMeasurable _ _).prod MeasurableSet.univ),
    Measure.prod_prod, hN0, zero_mul]

/-- A function of `x` that is `ν`-a.e. strongly measurable is `Q`-a.e. strongly measurable as a
function on `Ω × I`. -/
private theorem aestronglyMeasurable_snd (hQ : IsFubiniExtension P ν mW Q) [SFinite ν]
    {g : I → ℝ} (hg : AEStronglyMeasurable g ν) :
    AEStronglyMeasurable[mW] (fun z : Ω × I => g z.2) Q := by
  obtain ⟨g', hg'm, hgg'⟩ := hg
  refine ⟨fun z => g' z.2, (hg'm.comp_measurable measurable_snd).mono hQ.le, ?_⟩
  rw [EventuallyEq, ae_iff] at hgg' ⊢
  set N := toMeasurable ν {x | ¬g x = g' x}
  have hN0 : ν N = 0 := by rw [measure_toMeasurable]; exact hgg'
  refine measure_mono_null (t := univ ×ˢ N)
    (fun z hz => ⟨mem_univ _, subset_toMeasurable _ _ hz⟩) ?_
  rw [hQ.prod_apply _ (MeasurableSet.univ.prod (measurableSet_toMeasurable _ _)),
    Measure.prod_prod, hN0, mul_zero]

/-- **Exact law of large numbers.** Let `(Ω × I, mW, Q)` be a Fubini extension of the product of
two probability spaces, let `G` be a `Q`-integrable process bounded by `C` whose sections
`G(·, x)` are essentially pairwise independent, and let `h` be a bounded measurable weight on
`I`. Then for `P`-almost every `ω`,
`∫ h(x) G(ω, x) dν(x) = ∫ h(x) E[G(·, x)] dν(x)`.

Source: Y. Sun (2006), J. Econom. Theory 126, Theorem 2.8 (exact law of large numbers); the
weighted form is the aggregate of Aurell–Carmona–Dayanıklı–Laurière (2021), arXiv:2106.07859,
Theorem 4.5 (ii). -/
theorem ae_integral_mul_eq (hQ : IsFubiniExtension P ν mW Q) [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] {G : Ω × I → ℝ} (hG : Integrable G Q) {C : ℝ}
    (hGC : ∀ z, |G z| ≤ C) (hind : IsEssPairwiseIndep P ν fun x ω => G (ω, x)) {h : I → ℝ}
    (hh : Measurable h) {D : ℝ} (hD : ∀ x, |h x| ≤ D) :
    ∀ᵐ ω ∂P, ∫ x, h x * G (ω, x) ∂ν = ∫ x, h x * ∫ ω', G (ω', x) ∂P ∂ν := by
  have hQp := hQ.isProbabilityMeasure
  set m : I → ℝ := fun x => ∫ ω, G (ω, x) ∂P with hm
  have hmi : Integrable m ν := hQ.integrable_integral_left G hG
  have hmC : ∀ x, |m x| ≤ C := fun x => by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => G (ω, x)) (C := C)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hGC _)
    simpa [Real.norm_eq_abs] using this
  set φ : Ω × I → ℝ := fun z => h z.2 * (G z - m z.2) with hφ
  have hhm : AEStronglyMeasurable[mW] (fun z : Ω × I => h z.2) Q :=
    ((hh.stronglyMeasurable.comp_measurable measurable_snd).mono hQ.le).aestronglyMeasurable
  have hφm : AEStronglyMeasurable[mW] φ Q :=
    hhm.mul (hG.1.sub (hQ.aestronglyMeasurable_snd hmi.1))
  have hφC : ∀ z, |φ z| ≤ D * (2 * C) := fun z => by
    have h1 := abs_le.1 (hGC z)
    have h2 := abs_le.1 (hmC z.2)
    change |h z.2 * (G z - m z.2)| ≤ D * (2 * C)
    rw [abs_mul]
    exact mul_le_mul (hD z.2) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
      ((abs_nonneg _).trans (hD z.2))
  have hφi : Integrable φ Q := Integrable.of_bound hφm (D * (2 * C))
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hφC z)
  set S : Ω → ℝ := fun ω => ∫ x, φ (ω, x) ∂ν with hS
  have hSi : Integrable S P := hQ.integrable_integral_right φ hφi
  have hSC : ∀ ω, |S ω| ≤ D * (2 * C) := fun ω => by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => φ (ω, x))
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hφC _)
    simpa [Real.norm_eq_abs] using this
  have hFi : Integrable (fun z : Ω × I => S z.1 * φ z) Q := by
    refine Integrable.of_bound ((hQ.aestronglyMeasurable_fst hSi.1).mul hφm)
      (D * (2 * C) * (D * (2 * C))) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hSC z.1) (hφC z) (abs_nonneg _) ((abs_nonneg _).trans (hSC z.1))
  have hkey : ∀ᵐ x ∂ν, ∫ ω, S ω * φ (ω, x) ∂P = 0 := by
    filter_upwards [hQ.integrable_left G hG, hind] with x hGx hindx
    have hψm : AEStronglyMeasurable (fun ω => φ (ω, x)) P := by
      change AEStronglyMeasurable (fun ω => h x * (G (ω, x) - m x)) P
      exact aestronglyMeasurable_const.mul (hGx.1.sub aestronglyMeasurable_const)
    have hFx : Integrable (fun z : Ω × I => φ (z.1, x) * φ z) Q := by
      refine Integrable.of_bound ((hQ.aestronglyMeasurable_fst hψm).mul hφm)
        (D * (2 * C) * (D * (2 * C))) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hφC (z.1, x)) (hφC z) (abs_nonneg _) ((abs_nonneg _).trans (hφC (z.1, x)))
    have e1 : ∫ z, φ (z.1, x) * φ z ∂Q = ∫ ω, φ (ω, x) * S ω ∂P := by
      rw [hQ.integral_eq_right _ hFx]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [hS, integral_const_mul])
    have hinner : ∀ᵐ y ∂ν, ∫ ω, φ (ω, x) * φ (ω, y) ∂P = 0 := by
      filter_upwards [hQ.integrable_left G hG, hindx] with y hGy hxy
      have hindφ : IndepFun (fun ω => φ (ω, x)) (fun ω => φ (ω, y)) P :=
        hxy.comp (φ := fun r => h x * (r - m x)) (ψ := fun r => h y * (r - m y))
          (measurable_const.mul (measurable_id.sub measurable_const))
          (measurable_const.mul (measurable_id.sub measurable_const))
      have hψy : AEStronglyMeasurable (fun ω => φ (ω, y)) P := by
        change AEStronglyMeasurable (fun ω => h y * (G (ω, y) - m y)) P
        exact aestronglyMeasurable_const.mul (hGy.1.sub aestronglyMeasurable_const)
      rw [hindφ.integral_fun_mul_eq_mul_integral hψm hψy]
      have h0 : ∫ ω, φ (ω, y) ∂P = 0 := by
        change ∫ ω, h y * (G (ω, y) - m y) ∂P = 0
        rw [integral_const_mul, integral_sub hGy (integrable_const _), integral_const]
        simp [hm]
      rw [h0, mul_zero]
    calc ∫ ω, S ω * φ (ω, x) ∂P = ∫ ω, φ (ω, x) * S ω ∂P := by simp only [mul_comm]
      _ = ∫ z, φ (z.1, x) * φ z ∂Q := e1.symm
      _ = 0 := by
        rw [hQ.integral_eq_left _ hFx]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hinner] with y hy
        simpa using hy
  have hSS : ∫ ω, S ω * S ω ∂P = 0 := by
    have e1 : ∫ z, S z.1 * φ z ∂Q = ∫ ω, S ω * S ω ∂P := by
      rw [hQ.integral_eq_right _ hFi]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [hS, integral_const_mul])
    rw [← e1, hQ.integral_eq_left _ hFi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hkey] with x hx
    simpa using hx
  have hS0 : ∀ᵐ ω ∂P, S ω = 0 := by
    have hSSi : Integrable (fun ω => S ω * S ω) P :=
      Integrable.of_bound (hSi.1.mul hSi.1) (D * (2 * C) * (D * (2 * C)))
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hSC ω) (hSC ω) (abs_nonneg _) ((abs_nonneg _).trans (hSC ω)))
    have := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (S ω)) hSSi).1 hSS
    filter_upwards [this] with ω hω
    simpa using hω
  filter_upwards [hS0, hQ.integrable_right G hG] with ω hω hGω
  have hb : ∀ᵐ x ∂ν, ‖h x‖ ≤ D :=
    Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hD x
  have hint1 : Integrable (fun x => h x * G (ω, x)) ν :=
    hGω.bdd_mul hh.aestronglyMeasurable hb
  have hint2 : Integrable (fun x => h x * m x) ν := hmi.bdd_mul hh.aestronglyMeasurable hb
  have hsplit : ∫ x, φ (ω, x) ∂ν = ∫ x, h x * G (ω, x) ∂ν - ∫ x, h x * m x ∂ν := by
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change h x * (G (ω, x) - m x) = h x * G (ω, x) - h x * m x
      ring)
  have hSω : ∫ x, φ (ω, x) ∂ν = 0 := hω
  linarith

end IsFubiniExtension

end ProbabilityTheory
