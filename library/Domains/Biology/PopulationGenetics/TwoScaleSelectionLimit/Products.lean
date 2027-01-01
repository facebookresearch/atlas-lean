/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.HierarchyAction
public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.ProductRule

/-!
# The polynomial moment generator

Apply the local product rule once per factor. Polarization identifies each pair of
increments, and a merge in the exponent list gives the positive part of the covariance.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {μ : Measure CPath} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 (borel CPath)}
    {w θ σ ρ : ℝ} (ha : StronglyAdapted ℱ (fun t (p : CPath) => p t))
    (h : ∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Icc 0 1) →
      Scalar μ ℱ (pairing f) (drift w θ σ ρ f) (varianceRate w θ f))

omit [IsProbabilityMeasure μ] in
private lemma zero_rule : RightRule μ ℱ (fun _ _ => 0) (fun _ => 0) := by
  refine ⟨continuous_const, continuous_const, fun s _ W _ K _ => ?_⟩
  simp only [mul_zero, integral_zero]
  exact hasDerivWithinAt_const _ _ _

include h ha

private lemma small_power (a : ℕ) : SmallCube μ (powerMoment a) := by
  have hh := h (fun z => z ^ (a + 1)) (by fun_prop)
  obtain ⟨C, hC, h₂⟩ := hh.conditional_square ha
  exact ⟨hh.value, powerMoment_bound a, fun _ hs => cubic_vanish hh.value ha hC h₂ hs⟩

private lemma small_word (l : List ℕ) : SmallCube μ (word l) := by
  induction l with
  | nil =>
    refine ⟨continuous_word [], fun x => by simp [word], fun s _ => ?_⟩
    simp [word]
  | cons a l ih => exact (small_power ha h a).mul ih

private lemma cross_powers (a b : ℕ) :
    RightRule μ ℱ (fun x y => (powerMoment a y - powerMoment a x) *
      (powerMoment b y - powerMoment b x)) (fun x =>
      2 * w * θ * (powerMoment (a + b + 1) x - powerMoment a x * powerMoment b x)) := by
  let f := fun z : ℝ => z ^ (a + 1)
  let g := fun z : ℝ => z ^ (b + 1)
  have hf : ContDiffOn ℝ 2 f (Icc 0 1) := by unfold f; fun_prop
  have hg : ContDiffOn ℝ 2 g (Icc 0 1) := by unfold g; fun_prop
  have h₁ := (h f hf).square_rule ha
  have h₂ := (h g hg).square_rule ha
  have h₃ := (h (fun z => f z + g z) (hf.add hg)).square_rule ha
  have h₄ := h₃.add ((h₁.add h₂).left ha (F := fun _ => -1) continuous_const)
  convert h₄.left ha (F := fun _ => 1 / 2) continuous_const using 1
  · funext x y
    rw [pairing_sum hf.continuousOn hg.continuousOn]
    change (pairing f y - pairing f x) * (pairing g y - pairing g x) = _
    ring
  · funext x
    rw [← covariance_powers]
    linear_combination -1 / 2 * varianceRate_sum w θ hf.continuousOn hg.continuousOn x

private lemma cross_word (a : ℕ) (l : List ℕ) :
    RightRule μ ℱ (fun x y => (powerMoment a y - powerMoment a x) * (word l y - word l x))
      (fun x => 2 * w * θ * (mergeSum a l (fun u => word u x) -
        l.length * (powerMoment a x * word l x))) := by
  induction l with
  | nil =>
    convert zero_rule (μ := μ) (ℱ := ℱ) using 1 <;> simp [word, mergeSum]
  | cons b l ih =>
    have hh := cross_product_rule ha (small_power ha h a) (small_power ha h b)
      (small_word ha h l) (cross_powers ha h a b) ih
    convert hh using 1
    · funext x y; simp only [word]
    · funext x
      simp only [mergeSum, word, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [(row_scale σ (w * θ * ρ) (2 * w * θ) (powerMoment b x) (fun u => word u x)).1 a l]
      ring

/-- For an adapted coordinate process under a probability measure satisfying both raw
martingale tests for each `C²` function on `[0,1]`, the increment of an arbitrary moment
product has right rate given by the two-scale moment generator against bounded past weights. -/
public theorem word_rule (l : List ℕ) :
    RightRule μ ℱ (fun x y => word l y - word l x)
      (fun x => momentRow σ (w * θ * ρ) (2 * w * θ) l (fun u => word u x)) := by
  induction l with
  | nil => simpa only [word, sub_self, momentRow] using (zero_rule (μ := μ) (ℱ := ℱ))
  | cons a l ih =>
    have h₁ := h (fun z => z ^ (a + 1)) (by fun_prop)
    have hr := product_rule ha (F := powerMoment a) (G := word l) h₁.value (continuous_word l)
      (rule_of_martingale h₁.value h₁.drift h₁.first) ih (cross_word ha h a l)
    convert hr using 1
    · funext x y; simp only [word]
    · funext x
      simp only [momentRow, word, drift_power]
      rw [(row_scale σ (w * θ * ρ) (2 * w * θ) (powerMoment a x) (fun u => word u x)).2 l]
      ring

end Domains.Biology.PopulationGenetics.TwoScaleSelection
