/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.HMM.ContextPairHMMConsistency

/-!
# Tests for the consistency of the maximum-criterion estimator

* The moved definitions `InThetaZero` and `IsPathLaw` unfold as stated, and a constant family
  of parameters is a `ContinuousParam`.
* A corollary of `tendsto_estimator`: under its hypotheses, every transition probability of the
  estimated parameters converges almost surely to that of the true parameter.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExtTest.Bioinformatics.HMM.ContextPairHMMConsistency

open MeasureTheory Filter Topology
open Cslib.Algorithms.Lean Cslib.Bioinformatics.HMM Cslib.Bioinformatics.HMM.ContextPairHMM
open WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted

variable {α : Type*}

/-- `InThetaZero` unfolds as stated. -/
theorem inThetaZero_iff [Fintype α] (θ : Param α) :
    InThetaZero θ ↔ θ.IsStochastic ∧ θ.Identifiable ∧ θ.Pos :=
  Iff.rfl

/-- `IsPathLaw` unfolds as stated. -/
theorem isPathLaw_iff {Ω : Type*} [MeasurableSpace Ω] (θ : Param α) (P : Measure Ω)
    (e : Ω → ℕ → PairState) (x y : Ω → ℕ → α) :
    IsPathLaw θ P e x y ↔ ∀ (t : ℕ) (A : Alignment α), A.length = t →
      MeasurableSet {ω | pathAlignment (e ω) (x ω) (y ω) t = A} ∧
        P.real {ω | pathAlignment (e ω) (x ω) (y ω) t = A} = θ.toHMM.alignProb A :=
  Iff.rfl

/-- A constant family of parameters is continuous. -/
theorem continuousParam_const {B : Type*} [TopologicalSpace B] (θ : Param α) :
    ContinuousParam (fun _ : B => θ) :=
  ⟨fun _ _ => continuous_const, fun _ => continuous_const, fun _ => continuous_const,
    fun _ _ => continuous_const, fun _ _ _ _ => continuous_const⟩

/-- Under the hypotheses of `tendsto_estimator`, the transition probability from `s` to `s'` of
the estimated parameters converges almost surely to that of the true parameter `θ₀`. -/
theorem tendsto_trans_estimator [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {θ₀ : Param α} (h₀ : InThetaZero θ₀)
    {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α} (hlaw : IsPathLaw θ₀ P e x y)
    {B : Type*} [TopologicalSpace B] (θb : B → Param α) (hθb : ContinuousParam θb)
    (hΘ : ∀ β, (θb β).IsStochastic ∧ (θb β).Identifiable) {δ : ℝ} (hδ : 0 < δ)
    (hcomp : IsCompact {β | (θb β).Ge δ}) {β₀ : B} (hβ₀ : θb β₀ = θ₀) (hβ₀δ : (θb β₀).Ge δ)
    (W : B → ℝ)
    (hW : ∀ β, (θb β).Ge δ →
      Tendsto (fun t : ℕ => (∫ ω, (θb β).pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop
        (𝓝 (W β)))
    (huniq : ∀ β, (θb β).Ge δ → β ≠ β₀ → W β < W β₀) (est : List α → List α → B)
    (hest : ∀ xs ys, (θb (est xs ys)).Ge δ ∧
      ∀ β, (θb β).Ge δ → (θb β).criterion xs ys ≤ (θb (est xs ys)).criterion xs ys)
    (s s' : PairState) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ =>
      (θb (est ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.fst)
        ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.snd))).trans s s') atTop
      (𝓝 (θ₀.trans s s')) := by
  filter_upwards [tendsto_estimator P h₀ hlaw θb hθb hΘ hδ hcomp hβ₀ hβ₀δ W hW huniq est hest]
    with ω hω
  rw [← hβ₀]
  exact ((hθb.trans s s').tendsto β₀).comp hω

end CSLibExtTest.Bioinformatics.HMM.ContextPairHMMConsistency
