/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.PhytoplanktonLightSpectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

@[expose] public section

open PhytoplanktonLightSpectrum MeasureTheory Set

-- Proportional spectra of different mass distinguish (22) from separately normalized spectra.
example : nicheIndex (fun _ => 1) (fun _ => 2) = 1 / 3 := by
  norm_num [nicheIndex, visible, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]

-- No absorption is a boundary convention, not maximal niche separation.
example : nicheIndex (fun _ => 0) (fun _ => 0) = 0 := by simp [nicheIndex]

-- Test both orientations: the mass coordinate which must agree is the focal one.
example (m : Column) (x b : ℝ)
    (h : ∀ᵐ l ∂visible, m.absorb false l = 0 ∨ m.absorb true l = 0) :
    m.photons false x (fun i => if i then b else 0) = m.photons false x 0 ∧
      m.photons true x (fun i => if i then 0 else b) = m.photons true x 0 :=
  ⟨m.photons_eq_of_disjoint false x h rfl, m.photons_eq_of_disjoint true x h rfl⟩

-- With no drift, a constant potential c gives the positive constant mode at -c (not +c).
example (c : ℝ) : RobinMode 1 1 0 (fun _ => c) (-c) (fun _ => 1) := by
  refine ⟨zero_lt_one, ⟨0, by norm_num, one_ne_zero⟩, 0, continuousOn_const, rfl, rfl, ?_, ?_⟩
  · intro x _
    simpa using (hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt (s := Icc 0 1)
  · intro x _
    simp

-- The two empty profiles are a stationary pair, but not a positive monoculture.
example (m : Column) : m.Equilibrium 0 := by
  exact ⟨fun _ _ _ => le_rfl, fun _ => Or.inl (fun _ _ => rfl)⟩

-- The local net growth vanishes for the balanced Monod flux, even at zero mortality and flux.
example (m : Column) (p : Bool → ℝ) (x : ℝ)
    (hg : m.growth false = MathlibExt.Biology.Dynamics.MichaelisMenten.mmRate 3 2)
    (hd : m.death false x = 0) (hs : m.photons false x p = 0) : m.netGrowth false x p = 0 := by
  apply (m.monod_critical_flux false x p hg (by norm_num) (by simp [hd]) (by norm_num [hd])
    (by simp [hs])).2.mpr
  simp [hs, hd]

-- Totalized division by zero cannot fake a no-flux solution with unit drift and constant density.
example : ¬ RobinMode 1 0 1 (fun _ => 0) 0 (fun _ => 1) := fun h => lt_irrefl _ h.1

example (m : Column) (hD : m.diffusion true = 0) (u : ℝ → Bool → ℝ → ℝ) : ¬m.Solution u := by
  intro hu
  exact (lt_irrefl 0) (hD ▸ (hu true).1)

-- Two lit shoulders, separated by a dark interval on which *both* species absorb.
private noncomputable def darkOverlap (m : Column) : Column :=
  { m with
    incident := fun l => if l ∈ Icc 500 600 then 0 else 1
    absorb := fun i => if i then (Icc 500 700).indicator (fun _ => 1)
                            else (Icc 400 600).indicator (fun _ => 1) }

example (m : Column) : (darkOverlap m).OpticallySeparated := by
  apply Filter.Eventually.of_forall
  intro l
  by_cases h : l ∈ Icc (500 : ℝ) 600
  · exact Or.inl (by simp only [darkOverlap, h, ↓reduceIte])
  · right
    by_cases h₁ : l ∈ Icc (400 : ℝ) 600
    · right
      have h₂ : l ∉ Icc (500 : ℝ) 700 := fun hl => h ⟨hl.1, h₁.2⟩
      simp [darkOverlap, h₂]
    · exact Or.inl (by simp [darkOverlap, h₁])

-- On the same column the unweighted index really is less than one: the whole middle band
-- contributes positive measure to the overlap. Both species still absorb incident light.
example (m : Column) :
    nicheIndex ((darkOverlap m).absorb false) ((darkOverlap m).absorb true) < 1 ∧
      (darkOverlap m).incident 450 * (darkOverlap m).absorb false 450 = 1 ∧
      (darkOverlap m).incident 650 * (darkOverlap m).absorb true 650 = 1 := by
  refine ⟨?_, by norm_num [darkOverlap, Set.indicator, Set.mem_Icc],
    by norm_num [darkOverlap, Set.indicator, Set.mem_Icc]⟩
  let a := (darkOverlap m).absorb false
  let b := (darkOverlap m).absorb true
  have : IsFiniteMeasure visible := by unfold visible; infer_instance
  have ha : Integrable a visible := (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hb : Integrable b visible := (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  apply lt_of_le_of_ne (nicheIndex_mem_unit ha hb).2
  intro hone
  have hd : 0 < (∫ l, |a l| ∂visible) + ∫ l, |b l| ∂visible := by
    apply lt_of_le_of_ne (add_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _))
    intro h
    change nicheIndex a b = 1 at hone
    simp [nicheIndex, ← h] at hone
  have h₁ : ∀ᵐ l ∂visible, 0 ≤ a l := Filter.Eventually.of_forall fun l =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h₂ : ∀ᵐ l ∂visible, 0 ≤ b l := Filter.Eventually.of_forall fun l =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hdis := (nicheIndex_eq_one_iff ha hb h₁ h₂ hd).1 hone
  have hn : ∀ᵐ l ∂visible, l ∉ Icc (500 : ℝ) 600 := by
    filter_upwards [hdis] with l hl hmid
    have hleft : l ∈ Icc (400 : ℝ) 600 := ⟨by linarith [hmid.1], hmid.2⟩
    have hright : l ∈ Icc (500 : ℝ) 700 := ⟨hmid.1, by linarith [hmid.2]⟩
    simp [a, b, darkOverlap, hleft, hright] at hl
  have hz : visible (Icc (500 : ℝ) 600) = 0 := by
    simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hn
  have hsub : Icc (500 : ℝ) 600 ⊆ Icc 400 700 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  norm_num [visible, Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub,
    Real.volume_Icc] at hz
