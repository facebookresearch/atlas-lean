/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PointProcess.WindowCountBridges
import Mathlib.Tactic

/-!
# Tests for conditioning a whole Poisson pattern

One window contains two different sites; the unobserved exterior contains a third.
The void query crosses their boundary. Zero-count evidence and impossible evidence are
also distinguished, as are scale and shape of the intensity.
-/

noncomputable section

namespace MathlibExtTest.PoissonWindowBridges

open MeasureTheory ProbabilityTheory MathlibExt.Probability.PoissonPointProcess Set Real Function
open scoped ENNReal NNReal

private abbrev site (i : Fin 3) := Measure.dirac i
private abbrev μ := site 0 + site 1 + site 2
private def A (_ : Unit) : Set (Fin 3) := {0, 1}
private def B : Set (Fin 3) := {1, 2}
private lemma hd : Pairwise (Disjoint on A) := fun _ _ ne ↦ (ne (Subsingleton.elim _ _)).elim
private lemma mA (i : Unit) : MeasurableSet (A i) := MeasurableSet.of_discrete

private lemma exterior : windowCell A none = {2} := by
  ext x
  simp only [windowCell, A, Set.iUnion_const, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
  fin_cases x <;> decide

private lemma window_mass : μ (A ()) = 2 := by
  norm_num [A, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]

private lemma outside_mass : (μ.restrict (windowCell A none)).real B = 1 := by
  rw [exterior, measureReal_def,
    Measure.restrict_apply (MeasurableSet.of_discrete : MeasurableSet B)]
  norm_num [B, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]

private lemma left_fraction : cond (μ.restrict (A ())) univ Bᶜ = (2 : ℝ≥0∞)⁻¹ := by
  rw [ProbabilityTheory.cond, Measure.restrict_univ, Measure.restrict_apply_univ, window_mass,
    smul_apply, smul_eq_mul,
    Measure.restrict_apply (MeasurableSet.of_discrete : MeasurableSet Bᶜ)]
  norm_num [A, B, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]

private lemma single_event (n : ℕ) : {η : Measure (Fin 3) | ∀ i : Unit, η (A i) = (n : ℝ≥0∞)} =
    {η | η (A ()) = (n : ℝ≥0∞)} := by ext η; exact ⟨fun h ↦ h (), fun h _ ↦ h⟩

-- Given two points among sites 0 and 1, the three-site configuration avoids sites 1 and 2
-- with probability (1/2)^2 exp(-1). The repeated pair at site 0 has positive probability.
example : cond (poissonPointProcess μ) {η : Measure (Fin 3) | η (A ()) = 2} {η | η B = 0} =
    ENNReal.ofReal (exp (-1)) * (2 : ℝ≥0∞)⁻¹ ^ 2 := by
  have H := bridge_void μ A mA hd (fun _ ↦ 2) (MeasurableSet.of_discrete : MeasurableSet B)
  rw [single_event, outside_mass, Fintype.prod_unique] at H
  change _ = ENNReal.ofReal (exp (-1)) * (cond (μ.restrict (A ())) univ Bᶜ) ^ 2 at H
  rw [left_fraction] at H; exact H

-- Even when the recorded count is zero, site 2 remains Poisson, not empty by force.
example : cond (poissonPointProcess μ) {η : Measure (Fin 3) | η (A ()) = 0} {η | η B = 0} =
    ENNReal.ofReal (exp (-1)) := by
  have H := bridge_void μ A mA hd (fun _ ↦ 0) (MeasurableSet.of_discrete : MeasurableSet B)
  rw [single_event 0, outside_mass, Fintype.prod_unique, pow_zero, mul_one] at H
  simpa only [Nat.cast_zero] using H

-- No mass in the observed window: a positive count gives the zero conditional measure,
-- but imposing a zero count yields a probability law.
example : cond (poissonPointProcess (site 2)) {η : Measure (Fin 3) | η (A ()) = 1} = 0 ∧
    IsProbabilityMeasure (cond (poissonPointProcess (site 2))
      {η : Measure (Fin 3) | η (A ()) = 0}) := by
  have no : site 2 (A ()) = 0 := by
    norm_num [A, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]
  constructor
  · apply cond_eq_zero_of_meas_eq_zero; apply not_ne_iff.mp; intro e
    have h := (window_evidence (site 2) A mA hd (fun _ ↦ 1)).2.mp
      (by rw [single_event 1, Nat.cast_one]; exact e) ()
    simp [no] at h
  · apply cond_isProbabilityMeasure
    have H := (window_evidence (site 2) A mA hd (fun _ ↦ 0)).2.mpr (fun _ ↦ Or.inl rfl)
    rw [single_event 0, Nat.cast_zero] at H; exact H

-- Conditioning on a positive total removes a positive global scale, but distinguishes these
-- two intensities of equal total mass concentrated on different sites.
example (n : ℕ) (hn : 0 < n) :
    cond (poissonPointProcess (site 0)) {η | η univ = n} =
      cond (poissonPointProcess ((3 : ℝ≥0) • site 0)) {η | η univ = n} ∧
    cond (poissonPointProcess (site 0)) {η | η univ = n} ≠
      cond (poissonPointProcess (site 1)) {η | η univ = n} := by
  constructor
  · apply (total_bridge_identifies _ _ (by simp) (by norm_num [smul_apply, smul_eq_mul]) hn).2
    norm_num [smul_apply, smul_eq_mul]; rfl
  · intro e
    have h := (total_bridge_identifies (site 0) (site 1) (by simp) (by simp) hn).mp e
    have v := congrArg (fun P : Measure (Fin 3) ↦ P {1}) h
    norm_num at v

-- A zero count erases the entire two-site window, not the exterior. These original
-- intensities have masses three and one and are not proportional.
example : cond (poissonPointProcess μ) {η : Measure (Fin 3) | η (A ()) = 0} =
    cond (poissonPointProcess (site 2)) {η | η (A ()) = 0} := by
  have H := (window_bridge_identifies μ (site 2) A mA hd (fun _ ↦ 0)
    (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inl rfl)).2
  rw [single_event 0, Nat.cast_zero] at H; apply H; constructor
  · rw [exterior]; simp [Measure.restrict_singleton]
  · intro _ h; omega

-- Project either one of two observed cells, or their exterior, out of the product law.
-- Finiteness is unconditional. Mass one in all discarded factors suffices for projection
-- to recover a factor and is necessary here if the retained factor is nonzero.
example (A : Bool → Set (Fin 3)) (k : Bool → ℕ) (j : Option Bool) :
    IsFiniteMeasure (bridgeComponent μ A k j) := inferInstance

example (A : Bool → Set (Fin 3)) (k : Bool → ℕ) (ok : ∀ i, k i = 0 ∨ μ (A i) ≠ 0)
    (j : Option Bool) :
    (Measure.pi (bridgeComponent μ A k)).map (Function.eval j) = bridgeComponent μ A k j := by
  let : ∀ i, IsProbabilityMeasure (bridgeComponent μ A k i) := fun i =>
    (bridgeComponent_isProbabilityMeasure_iff μ A k i).2 fun b _ => ok b
  simp [Measure.pi_map_eval]

end MathlibExtTest.PoissonWindowBridges
