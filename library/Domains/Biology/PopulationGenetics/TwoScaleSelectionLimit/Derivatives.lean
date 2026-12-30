/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Quadratic
public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Cubic

/-!
# Local generator rules for weighted increments

The first argument of a two-state test is held fixed at the starting time. A continuous
factor depending only on that argument can therefore be absorbed into the past multiplier.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- For a continuous two-state test `G` and a continuous rate `B`, at each `s ≥ 0` the
right derivative at `t = s` of the integral of `G (p s) (p t)` equals the integral of
`B (p s)`, with the same bounded measurable past multiplier on both sides. These are
Lean's total Bochner integrals; for a probability law they are expectations. -/
public structure RightRule (μ : Measure CPath) (ℱ : Filtration ℝ≥0 (borel CPath))
    (G : State → State → ℝ) (B : State → ℝ) : Prop where
  /-- Joint continuity of the two-state test. -/
  test : Continuous (Function.uncurry G)
  /-- Continuity of the rate. -/
  rate : Continuous B
  /-- Differentiation at the initial time against a bounded past multiplier. -/
  diff : ∀ s : ℝ, 0 ≤ s → ∀ W : CPath → ℝ, Measurable[ℱ s.toNNReal] W →
    ∀ K : ℝ, (∀ p, ‖W p‖ ≤ K) →
    HasDerivWithinAt (fun t : ℝ => ∫ p, W p * G (p s.toNNReal) (p t.toNNReal) ∂μ)
      (∫ p, W p * B (p s.toNNReal) ∂μ) (Ici s) s

variable {μ : Measure CPath} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 (borel CPath)}
    {F B D V : State → ℝ} {G H : State → State → ℝ}

/-- Under a finite path measure, integrating a continuous state observable against a bounded
measurable path weight gives a continuous function of time, extended constantly before zero. -/
public lemma weighted_continuous (μ : Measure CPath) [IsFiniteMeasure μ] (hb : Continuous B)
    {W : CPath → ℝ} (hw : Measurable W) {K : ℝ} (hk : ∀ p, ‖W p‖ ≤ K) :
    Continuous (fun u : ℝ => ∫ p, W p * B (p u.toNNReal) ∂μ) := by
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  refine continuous_of_dominated (bound := fun _ => K * D) (fun u => ?_) (fun u => ?_)
    (integrable_const _) (Eventually.of_forall fun p =>
      continuous_const.mul (hb.comp (p.continuous.comp continuous_real_toNNReal)))
  · exact (hw.mul (hb.measurable.comp (ContinuousMap.measurable_eval _))).aestronglyMeasurable
  · refine Eventually.of_forall fun p => ?_
    rw [norm_mul]
    exact mul_le_mul (hk p) (hD _ (mem_univ _)) (norm_nonneg _) ((norm_nonneg _).trans (hk p))

/-- For a probability path law, two local generator rules for the same filtration add. -/
public lemma RightRule.add (hg : RightRule μ ℱ G B) (hh : RightRule μ ℱ H D) :
    RightRule μ ℱ (fun x y => G x y + H x y) (fun x => B x + D x) := by
  refine ⟨hg.test.add hh.test, hg.rate.add hh.rate, fun s hs W hw K hk => ?_⟩
  have hm := (hw.mono (ℱ.le _) le_rfl).aestronglyMeasurable (μ := μ)
  have h₁ (t : ℝ) := (pair_integrable (μ := μ) hg.test s.toNNReal t.toNNReal).bdd_mul hm
    (Eventually.of_forall hk)
  have h₂ (t : ℝ) := (pair_integrable (μ := μ) hh.test s.toNNReal t.toNNReal).bdd_mul hm
    (Eventually.of_forall hk)
  have h₃ := (state_integrable (μ := μ) hg.rate s.toNNReal).bdd_mul hm (Eventually.of_forall hk)
  have h₄ := (state_integrable (μ := μ) hh.rate s.toNNReal).bdd_mul hm (Eventually.of_forall hk)
  simp only [mul_add, integral_add (h₁ _) (h₂ _), integral_add h₃ h₄]
  exact (hg.diff s hs W hw K hk).fun_add (hh.diff s hs W hw K hk)

omit [IsProbabilityMeasure μ] in
/-- Given a filtration adapting the coordinates, multiplying a two-state test by a
continuous function of the first state multiplies its local rate by the same function. -/
public lemma RightRule.left (hg : RightRule μ ℱ G B)
    (ha : StronglyAdapted ℱ (fun t (p : CPath) => p t)) (hf : Continuous F) :
    RightRule μ ℱ (fun x y => F x * G x y) (fun x => F x * B x) := by
  refine ⟨(hf.comp continuous_fst).mul hg.test, hf.mul hg.rate, fun s hs W hw K hk => ?_⟩
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hm := hw.mul (hf.comp_stronglyMeasurable (ha s.toNNReal)).measurable
  have h := hg.diff s hs (fun p => W p * F (p s.toNNReal)) hm (K * D) (by
    intro p
    rw [norm_mul]
    exact mul_le_mul (hk p) (hD _ (mem_univ _)) (norm_nonneg _) ((norm_nonneg _).trans (hk p)))
  simpa only [mul_assoc] using h

/-- For continuous `F, B`, a martingale with observation `F` and drift `B` gives the local
rule with rate `B` for the increment of `F` under the probability law. -/
public lemma rule_of_martingale (hf : Continuous F) (hb : Continuous B)
    (h : Martingale (corrected F B) ℱ μ) :
    RightRule μ ℱ (fun x y => F y - F x) B := by
  refine ⟨(hf.comp continuous_snd).sub (hf.comp continuous_fst), hb, fun s hs W hw K hk => ?_⟩
  have hc := weighted_continuous μ hb (hw.mono (ℱ.le _) le_rfl) hk
  refine (hc.integral_hasStrictDerivAt s s).hasDerivAt.hasDerivWithinAt.congr_of_mem ?_ le_rfl
  intro t ht
  change s ≤ t at ht
  rw [weighted_identity hf hb h (Real.toNNReal_mono ht) hw hk, Real.coe_toNNReal _ hs,
    Real.coe_toNNReal _ (hs.trans ht), intervalIntegral.integral_of_le ht]

/-- For a probability law with adapted coordinates and the two scalar generator
martingales, the squared increment of `F` has local rate `V`. -/
public lemma Scalar.square_rule (h : Scalar μ ℱ F B V)
    (ha : StronglyAdapted ℱ (fun t (p : CPath) => p t)) :
    RightRule μ ℱ (fun x y => (F y - F x) ^ 2) V := by
  have hd : Continuous (fun x => 2 * F x * B x + V x) :=
    ((continuous_const.mul h.value).mul h.drift).add h.rate
  have h₁ := rule_of_martingale h.value h.drift h.first
  have h₂ := rule_of_martingale (F := fun x => F x ^ 2) (h.value.pow 2) hd h.second
  convert h₂.add (h₁.left ha (F := fun x => -2 * F x) (continuous_const.mul h.value)) using 1
  · funext x y; ring
  · funext x; ring

end Domains.Biology.PopulationGenetics.TwoScaleSelection
