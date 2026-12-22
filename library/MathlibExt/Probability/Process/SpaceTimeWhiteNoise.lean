/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

/-!
# Space-time white noise

We index the noise by sets, retaining actual random variables for the filtration conditions.
An isonormal extension identifies them up to almost sure equality with the images of indicators.
Thus additivity is in `L²`, not a requirement of countable additivity on every sample path.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- Borel subsets of the time-space half-plane $[0,\infty)\times\mathbb R$ of finite area. -/
abbrev SpaceTimeRegion :=
  { A : Set (ℝ × ℝ) // MeasurableSet A ∧ A ⊆ Ici 0 ×ˢ univ ∧ volume A ≠ ∞ }

/-- The region swept out by a Borel set `s` of finite length from time zero through time `t`. -/
def SpaceTimeRegion.rectangle (s : Set ℝ) (hs : MeasurableSet s) (hfin : volume s ≠ ∞)
    (t : ℝ≥0) : SpaceTimeRegion :=
  ⟨Icc 0 (t : ℝ) ×ˢ s, measurableSet_Icc.prod hs, prod_mono Icc_subset_Ici_self (subset_univ _),
    by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin⟩

/-- The indicator of a region in the real `L²` space of the half-plane with Lebesgue measure. -/
noncomputable def SpaceTimeRegion.indicator (A : SpaceTimeRegion) :
    Lp ℝ 2 (volume.restrict (Ici (0 : ℝ) ×ˢ (univ : Set ℝ))) :=
  indicatorConstLp 2 A.property.1 (ne_top_of_le_ne_top A.property.2.2
    (Measure.restrict_le_self A.val)) 1

/-- **Gaussian space-time white noise** on $[0,\infty)\times\mathbb R$ on a probability space
with a complete, right-continuous filtration `ℱ`. On each finite-area Borel set `A`, `ξ A` is
almost surely the image of its indicator under a common real linear isometry from `L²` of the
half-plane into `L²(P)` whose values form a centered Gaussian process. In particular the second
moment $\mathbb E[\xi(A)\xi(B)]$ is the area of $A\cap B$.

At each time `t`, noise on any such set up to and including `t` is `ℱ t`-measurable, and noise
on any such set strictly after `t` is independent of `ℱ t`. For every finite-length Borel set
`s` in space, $t\mapsto\xi([0,t]\times s)$ is a martingale, and for disjoint spatial sets the
product of the two martingales is a martingale (orthogonality). -/
def IsSpaceTimeWhiteNoise {Ω : Type*} [mΩ : MeasurableSpace Ω] (ξ : SpaceTimeRegion → Ω → ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] [ℱ.IsComplete P]
    [ℱ.IsRightContinuous] : Prop :=
  (∃ W : Lp ℝ 2 (volume.restrict (Ici (0 : ℝ) ×ˢ (univ : Set ℝ))) →ₗᵢ[ℝ] Lp ℝ 2 P,
    IsGaussianProcess (fun f ω ↦ W f ω) P ∧ (∀ f, ∫ ω, W f ω ∂P = 0) ∧
    ∀ A : SpaceTimeRegion, ξ A =ᵐ[P] ⇑(W A.indicator)) ∧
  (∀ (t : ℝ≥0) (A : SpaceTimeRegion), A.val ⊆ Iic (t : ℝ) ×ˢ univ → Measurable[ℱ t] (ξ A)) ∧
  (∀ (t : ℝ≥0) (A : SpaceTimeRegion), A.val ⊆ Ioi (t : ℝ) ×ˢ univ →
    Indep (MeasurableSpace.comap (ξ A) inferInstance) (ℱ t) P) ∧
  ∀ (s : Set ℝ) (hs : MeasurableSet s) (hfin : volume s ≠ ∞),
    Martingale (fun t ↦ ξ (.rectangle s hs hfin t)) ℱ P ∧
    ∀ (u : Set ℝ) (hu : MeasurableSet u) (hufin : volume u ≠ ∞), Disjoint s u →
      Martingale (fun t ↦ ξ (.rectangle s hs hfin t) * ξ (.rectangle u hu hufin t)) ℱ P

end ProbabilityTheory
