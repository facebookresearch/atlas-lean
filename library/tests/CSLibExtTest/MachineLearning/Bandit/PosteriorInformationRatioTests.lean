/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.PosteriorInformationRatio
import Mathlib.Tactic

/-!
# Tests for the posterior information ratio

* Before round $0$ the history is trivial, and $q_0(a) = P(A^* = a)$.
* On one point, with two actions paying $1$ and $0$ and the first one known to be optimal, playing
  the second gives $g = 0$, $\delta = 1$ and $\Gamma = \infty$, and playing the first gives
  $\Gamma = 0$.
* Where $g_t > 0$, the ratio is $\delta_t^2 / g_t$.
* A fair coin decides which of two actions is optimal and pays $1$, the other paying $0$; the same
  action is always played, and its outcome reveals the coin. Then $\delta_0 = 1/2$, $g_0 = \log 2$
  and $\Gamma_0 = 1/(4 \log 2)$.

The first example assumes a probability measure and a measurable $A^*$, and the example of the
formula assumes $g_t > 0$; every other hypothesis is proved.
-/

namespace CSLibExtTest.PosteriorInformationRatio

open MeasureTheory Real
open scoped ENNReal
open Cslib.MachineLearning.PosteriorInformationRatio CSLibExt.MachineLearning.OnlineToBatch

/-- Before round $0$ the history is trivial: $q_0(a) = P(A^* = a)$. -/
example {Ω 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] [Fintype 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] {Astar : Ω → 𝒜}
    (hAstar : Measurable Astar) (A : ℕ → Ω → 𝒜) (Y : ℕ → Ω → 𝒜 → 𝒴) (a : 𝒜) :
    posteriorOptimal P Astar A Y 0 a = fun _ => P.real (Astar ⁻¹' {a}) := by
  have h0 : pastSigma (fun s ω => (A s ω, Y s ω (A s ω))) 0 = ⊥ := by
    simp [pastSigma]
  rw [posteriorOptimal, h0, condExp_bot]
  funext _
  rw [integral_indicator_one (hAstar (measurableSet_singleton a))]

-- One point, two actions with rewards 1 and 0, and the first action known to be optimal.
private noncomputable def P1 : Measure Unit := Measure.dirac ()

private instance : IsProbabilityMeasure P1 := by
  unfold P1
  infer_instance

-- The outcome of an action is its reward.
private def Y1 : ℕ → Unit → Bool → ℝ := fun _ _ a => if a then 1 else 0

-- On one point every conditional expectation given the history is the function itself.
private lemma condExp_unit (Z : ℕ → Unit → Bool × ℝ) (t : ℕ) (f : Unit → ℝ) :
    P1[f | pastSigma Z t] = f := by
  have hle : pastSigma Z t ≤ (inferInstance : MeasurableSpace Unit) :=
    fun s _ => Subsingleton.set_cases MeasurableSet.empty MeasurableSet.univ s
  have hf : f = fun _ => f () := by
    funext u
    rfl
  rw [hf, condExp_const hle]

-- With the optimal action known, the gain is zero.
private lemma infoGain_unit (A : ℕ → Unit → Bool) (t : ℕ) (u : Unit) :
    posteriorInfoGain P1 (fun _ => true) A Y1 t u = 0 := by
  unfold posteriorInfoGain posteriorOptimal
  simp only [condExp_unit]
  ring

/-- With the first action known to be optimal, always playing the second gives $\delta = 1$ and
$g = 0$, so $\Gamma = \infty$. -/
example (t : ℕ) (u : Unit) :
    posteriorInfoRatio P1 (fun _ => true) (fun _ _ => false) Y1 id t u = ⊤ := by
  have hg := infoGain_unit (fun _ _ => false) t u
  have hδ : posteriorGap P1 (fun _ => true) (fun _ _ => false) Y1 id t u = 1 := by
    unfold posteriorGap
    rw [condExp_unit]
    simp [Y1]
  simp [posteriorInfoRatio, hg, hδ]

/-- With the first action known to be optimal, always playing it gives $\delta = 0 = g$, so
$\Gamma = 0$. -/
example (t : ℕ) (u : Unit) :
    posteriorInfoRatio P1 (fun _ => true) (fun _ _ => true) Y1 id t u = 0 := by
  have hg := infoGain_unit (fun _ _ => true) t u
  have hδ : posteriorGap P1 (fun _ => true) (fun _ _ => true) Y1 id t u = 0 := by
    unfold posteriorGap
    rw [condExp_unit]
    simp
  simp [posteriorInfoRatio, hg, hδ]

/-- Where $g_t > 0$, the ratio is $\delta_t^2 / g_t$. -/
example {Ω 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] [Fintype 𝒜]
    (P : Measure Ω) (Astar : Ω → 𝒜) (A : ℕ → Ω → 𝒜) (Y : ℕ → Ω → 𝒜 → 𝒴) (R : 𝒴 → ℝ)
    (t : ℕ) (ω : Ω) (hg : 0 < posteriorInfoGain P Astar A Y t ω) :
    posteriorInfoRatio P Astar A Y R t ω =
      ENNReal.ofReal (posteriorGap P Astar A Y R t ω ^ 2 / posteriorInfoGain P Astar A Y t ω) := by
  simp [posteriorInfoRatio, hg]

-- A fair coin decides which of two actions is optimal.
private noncomputable def P2 : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

-- The optimal action pays 1 and the other 0.
private def Y2 : ℕ → Bool → Bool → ℝ := fun _ ω a => if a = ω then 1 else 0

-- The first action is always played, and its outcome reveals the coin.
private def A2 : ℕ → Bool → Bool := fun _ _ => false

-- The mean under the coin.
private lemma integral_P2 (f : Bool → ℝ) : ∫ ω, f ω ∂P2 = (f true + f false) / 2 := by
  rw [P2, integral_smul_measure, integral_add_measure (Integrable.of_finite)
    (Integrable.of_finite), integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

-- Before any round the history is trivial.
private lemma pastSigma_zero : pastSigma (fun s ω => (A2 s ω, Y2 s ω (A2 s ω))) 0 = ⊥ := by
  simp [pastSigma]

-- After one round the history is the whole σ-algebra.
private lemma pastSigma_one :
    pastSigma (fun s ω => (A2 s ω, Y2 s ω (A2 s ω))) 1 =
      (inferInstance : MeasurableSpace Bool) := by
  refine le_antisymm (fun s _ => trivial) fun s _ => ?_
  have htrue : MeasurableSet[pastSigma (fun s ω => (A2 s ω, Y2 s ω (A2 s ω))) 1] {true} := by
    have h : MeasurableSet[MeasurableSpace.comap (fun ω => (A2 0 ω, Y2 0 ω (A2 0 ω)))
        inferInstance] {true} := by
      refine ⟨{(false, 0)}, measurableSet_singleton _, ?_⟩
      ext ω
      cases ω <;> simp [A2, Y2]
    exact (le_iSup₂ (f := fun i (_ : i ∈ Set.Iio 1) =>
      MeasurableSpace.comap (fun ω => (A2 i ω, Y2 i ω (A2 i ω))) inferInstance) 0
      (Set.mem_Iio.2 zero_lt_one)) _ h
  have hfalse : MeasurableSet[pastSigma (fun s ω => (A2 s ω, Y2 s ω (A2 s ω))) 1] {false} := by
    have : ({false} : Set Bool) = {true}ᶜ := by
      ext ω
      cases ω <;> simp
    rw [this]
    exact htrue.compl
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have : s = Set.univ := Set.eq_univ_of_forall fun ω => by cases ω <;> assumption
    rw [this]
    exact @MeasurableSet.univ Bool (pastSigma (fun s ω => (A2 s ω, Y2 s ω (A2 s ω))) 1)
  · have : s = {true} := by
      ext ω
      cases ω <;> simp [ht, hf]
    rw [this]
    exact htrue
  · have : s = {false} := by
      ext ω
      cases ω <;> simp [ht, hf]
    rw [this]
    exact hfalse
  · have : s = ∅ := by
      ext ω
      cases ω <;> simp [ht, hf]
    rw [this]
    exact @MeasurableSet.empty Bool (pastSigma (fun s ω => (A2 s ω, Y2 s ω (A2 s ω))) 1)

private instance : IsProbabilityMeasure P2 := by
  constructor
  simp only [P2, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [← two_mul, mul_one, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

-- The gain of round 0 is log 2.
private lemma infoGain_P2 (ω : Bool) : posteriorInfoGain P2 id A2 Y2 0 ω = log 2 := by
  unfold posteriorInfoGain posteriorOptimal
  rw [pastSigma_zero, zero_add, pastSigma_one]
  -- after round 0 the posterior is the indicator of the coin
  have h1 : ∀ a : Bool, P2[(id ⁻¹' {a}).indicator (1 : Bool → ℝ) | inferInstance] =
      (id ⁻¹' {a}).indicator 1 := fun a =>
    condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_const.indicator
      (measurableSet_singleton a)) ((integrable_const 1).indicator (measurableSet_singleton a))
  simp only [h1, condExp_bot, integral_P2]
  have h0 : ∀ ω' : Bool, ∑ a, negMulLog ((id ⁻¹' {a}).indicator (1 : Bool → ℝ) ω') = 0 := by
    intro ω'
    cases ω' <;> simp [Set.indicator]
  simp only [h0]
  simp [Set.indicator, negMulLog]
  ring

-- The gap of round 0 is 1/2.
private lemma gap_P2 (ω : Bool) : posteriorGap P2 id A2 Y2 id 0 ω = 1 / 2 := by
  unfold posteriorGap
  rw [pastSigma_zero, condExp_bot, integral_P2]
  norm_num [Y2, A2]

/-- A fair coin decides the optimal action and the outcome of the action played reveals it:
$\Gamma_0 = (1/2)^2 / \log 2 = 1/(4 \log 2)$. -/
example (ω : Bool) :
    posteriorInfoRatio P2 id A2 Y2 id 0 ω = ENNReal.ofReal (1 / (4 * log 2)) := by
  have hg := infoGain_P2 ω
  have hδ := gap_P2 ω
  have hlog : 0 < log 2 := log_pos one_lt_two
  simp only [posteriorInfoRatio, hg, hδ, hlog, ↓reduceIte]
  congr 1
  field_simp
  ring

end CSLibExtTest.PosteriorInformationRatio
