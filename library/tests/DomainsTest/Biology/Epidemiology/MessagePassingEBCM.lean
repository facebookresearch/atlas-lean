/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.MessagePassingEBCM
import Mathlib.Probability.Independence.InfinitePi

/-! # Tests for message passing on a marked tree -/

open WantedExt.Biology.MessagePassingEBCMWanted
open scoped ENNReal

-- A chain whose only initially infected vertex is the first child of the root.
private def chain (duration : ℝ) : TreeMarks Unit where
  offspring := fun _ _ => 1
  initiallyInfected := fun v _ => decide (v = [0])
  delay := fun _ _ => 1
  duration := fun _ _ => duration

example : present (chain 2) () [] [0] ∧ ¬ present (chain 2) () [] [1] := by
  simp [present, chain]

-- Strict inequality matters: a tie blocks passage, even from an initially infected child.
example : passageTime (chain 1) () [] [0] = ⊤ ∧ cavityAttemptTime (chain 1) () = ⊤ := by
  simp [passageTime, cavityAttemptTime, chain]

example : infectionTime (chain 2) () [] = 1 := by
  classical
  unfold infectionTime
  apply le_antisymm
  · apply iInf_le_of_le [0]
    norm_num [present, passageTime, chain]
  · apply le_iInf
    intro v
    split_ifs with h
    · have hv : v = [0] := by simpa [chain] using h.2
      subst v
      norm_num [passageTime, chain]
    · exact le_top

-- A bounded message trajectory fixes the initial recovered and infected fractions.
example {p : ℕ → ℝ} {z : ℝ} {τ q H S I R : ℝ → ℝ} (h : MPCore p z τ q H S I R) :
    R 0 = 0 ∧ I 0 = 1 - S 0 := by
  obtain ⟨_, _, hr, hi⟩ := h.2.2.2 0 le_rfl
  simpa using And.intro hr (hi.trans (by simp [hr]))

-- The initial cavity message is one, so a transmission attempt at time zero is a null event.
example {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (M : TreeMarks Ω) (p : ℕ → ℝ) (z : ℝ) (τ q : ℝ → ℝ)
    (hp : IsDegreeLaw p) (hz : z ∈ Set.Icc 0 1) (hτ : IsWaitingDensity τ)
    (hq : IsWaitingDensity q) (hm : IsConfigurationTreeLaw μ M p z τ q) :
    μ.real {ω | 0 < cavityAttemptTime M ω} = 1 := by
  obtain ⟨⟨H, S, I, R, hmp⟩, ⟨Θ, T, J, Q, B, C, heb⟩, exactness⟩ :=
    messagePassing_ebcm_equivalence μ M p z τ q hp hz hτ hq hm
  have h := (exactness H Θ S I R T J Q B C hmp heb).2.2.2.2 0 le_rfl
  simpa using h.1.symm.trans heb.1.2.1

open MeasureTheory ProbabilityTheory Set

-- The root has degree one, so every non-root vertex has zero excess degree.
private def degreeOne (k : ℕ) : ℝ := if k = 1 then 1 else 0

private lemma degreeOne_weight : (fun k : ℕ => (k : ℝ) * degreeOne k) = degreeOne := by
  funext k
  by_cases h : k = 1 <;> simp [degreeOne, h]

private lemma degreeOne_law : IsDegreeLaw degreeOne := by
  have hs : HasSum degreeOne 1 := hasSum_ite_eq 1 (1 : ℝ)
  unfold IsDegreeLaw
  rw [degreeOne_weight, hs.tsum_eq]
  exact ⟨fun k => by unfold degreeOne; split <;> positivity,
    hs.summable, rfl, hs.summable, zero_lt_one⟩

private noncomputable def unitDensity : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator 1

private lemma unitDensity_law : IsWaitingDensity unitDensity := by
  refine ⟨measurable_const.indicator measurableSet_Icc,
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by simp [Real.volume_Icc])),
    indicator_nonneg (fun _ _ => zero_le_one), fun a ha => ?_, ?_⟩
  · exact indicator_of_notMem (fun h : a ∈ Icc 0 1 => ha.not_ge h.1) _
  · simp [unitDensity, integral_indicator_one measurableSet_Icc, Real.volume_real_Icc]

private noncomputable def unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

private instance unitLawProb : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Icc]⟩

private lemma unitLaw_density :
    unitLaw = volume.withDensity (fun a => ENNReal.ofReal (unitDensity a)) := by
  unfold unitLaw
  rw [← withDensity_indicator_one (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc]
  congr 1
  funext a
  by_cases ha : a ∈ Icc (0 : ℝ) 1 <;> simp [unitDensity, ha]

private abbrev Samples := (Vertex × Fin 4) → ℝ

-- Give every vertex separate independent uniform coordinates for its two clocks.
private noncomputable def clockProduct : Measure Samples :=
  Measure.infinitePi (fun _ : Vertex × Fin 4 => unitLaw)

private instance clockProductProb : IsProbabilityMeasure clockProduct := by
  unfold clockProduct
  infer_instance

private def uniformMarks : TreeMarks Samples where
  offspring v _ := if v = [] then 1 else 0
  initiallyInfected _ _ := false
  delay v ω := ω (v, 2)
  duration v ω := ω (v, 3)

private lemma uniformTreeLaw :
    IsConfigurationTreeLaw clockProduct uniformMarks degreeOne 1 unitDensity unitDensity := by
  let f (i : Vertex × Fin 4) (x : ℝ) : ℝ :=
    if i.2 = 0 then (if i.1 = [] then 1 else 0) else if i.2 = 1 then 0 else x
  have hf (i : Vertex × Fin 4) : Measurable (f i) := by
    unfold f
    split_ifs <;> first | exact measurable_const | exact measurable_id
  have e : encodedMark uniformMarks = fun i ω => f i (ω i) := by
    funext ⟨v, j⟩ ω
    fin_cases j <;> simp [encodedMark, uniformMarks, f]
  have mean : meanDegree degreeOne = 1 := by
    rw [meanDegree, degreeOne_weight, degreeOne_law.2.2.1]
  refine ⟨fun i => e ▸ (hf i).comp (measurable_pi_apply i), ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]
    exact iIndepFun_infinitePi (P := fun _ => unitLaw) hf
  · intro v k
    by_cases hv : v = []
    · by_cases hk : k = 1 <;> simp [uniformMarks, hv, degreeOne, hk, eq_comm]
    · cases k <;> simp [uniformMarks, hv, degreeOne, mean]
  · intro v; simp [uniformMarks]
  · intro v
    exact (Measure.infinitePi_map_eval (fun _ => unitLaw) (v, (2 : Fin 4))).trans unitLaw_density
  · intro v
    exact (Measure.infinitePi_map_eval (fun _ => unitLaw) (v, (3 : Fin 4))).trans unitLaw_density

-- With no initially infected vertices, the root remains susceptible at every finite time.
example : ∃ Θ S I R B C, IsEBCM degreeOne 1 unitDensity unitDensity Θ S I R B C ∧
    ∀ t, 0 ≤ t → S t = 1 := by
  obtain ⟨⟨H, S, I, R, hmp⟩, ⟨Θ, T, J, Q, B, C, heb⟩, exactness⟩ :=
    messagePassing_ebcm_equivalence clockProduct uniformMarks degreeOne 1 unitDensity unitDensity
      degreeOne_law ⟨zero_le_one, le_rfl⟩ unitDensity_law unitDensity_law uniformTreeLaw
  refine ⟨Θ, T, J, Q, B, C, heb, fun t ht => ?_⟩
  have h := (exactness H Θ S I R T J Q B C hmp heb).2.2.2.2 t ht
  simpa [infectionTime, uniformMarks, Measure.real] using h.2.1
