/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIRSCompetitiveExclusion

/-!
# Tests for competitive exclusion in a two-variant SIRS model

The examples use positive recovery, detection, and waning rates, with different removal rates
for the two variants.
-/

open Filter Set
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.SIRSCompetitiveExclusion

open WantedExt.Biology.SIRSCompetitiveExclusionWanted

private noncomputable def model (r s : ℝ) : Params where
  lambda := 2
  dS := 1
  dI := fun _ => 1
  dR := 1
  beta := ![3 * r / 2, 4 * s / 2]
  gamma := fun _ => 1
  rho := ![1, 2]
  delta := 1

private lemma beta_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∀ i, 0 < (model r s).beta i := by
  intro i
  fin_cases i
  · change 0 < 3 * r / 2
    positivity
  · change 0 < 4 * s / 2
    positivity

private lemma rho_nonneg (r s : ℝ) : ∀ i, 0 ≤ (model r s).rho i := by
  intro i
  fin_cases i <;> norm_num [model]

private lemma reproduction_zero (r s : ℝ) : reproductionNumber (model r s) 0 = r := by
  norm_num [reproductionNumber, removal, model]
  ring

private lemma reproduction_one (r s : ℝ) : reproductionNumber (model r s) 1 = s := by
  norm_num [reproductionNumber, removal, model]
  ring

-- Starting from a fully positive state tests existence, forward uniqueness, and invariance.
example : ∃ x : ℝ → State, x 0 = ![1, 1, 1, 1] ∧ IsSolution (model 2 3) x ∧
    (∀ y : ℝ → State, IsSolution (model 2 3) y → y 0 = ![1, 1, 1, 1] →
      EqOn y x (Ici 0)) ∧
    (∀ t, 0 ≤ t → x t ∈ stateSpace) := by
  have h := competitive_exclusion (model 2 3) (by norm_num [model]) (by norm_num [model])
    (fun _ => by norm_num [model]) (by norm_num [model]) (beta_pos (by norm_num) (by norm_num))
    (fun _ => by norm_num [model]) (rho_nonneg _ _) (by norm_num [model])
  have h₀ : (![1, 1, 1, 1] : State) ∈ stateSpace := by
    intro i
    fin_cases i <;> norm_num
  obtain ⟨x, hx, hsol, hu⟩ := h.1 _ h₀
  exact ⟨x, hx, hsol, hu, h.2.1 x hsol (hx.symm ▸ h₀)⟩

example : let p := model (1 / 2) (3 / 4)
    R0 p = 3 / 4 ∧ diseaseFree p ∈ stateSpace ∧ field p (diseaseFree p) = 0 ∧
      IsAsymptoticallyStable p (diseaseFree p) ∧
      ∀ e ∈ stateSpace, field p e = 0 → e = diseaseFree p := by
  let p := model (1 / 2) (3 / 4)
  obtain ⟨_, _, hmax, hdf, _, hbelow, _⟩ :=
    competitive_exclusion p (by norm_num [p, model]) (by norm_num [p, model])
      (fun _ => by norm_num [p, model]) (by norm_num [p, model])
      (beta_pos (by norm_num) (by norm_num)) (fun _ => by norm_num [p, model])
      (rho_nonneg _ _) (by norm_num [p, model])
  have hR : R0 p = 3 / 4 := by
    rw [hmax]
    norm_num [p, reproduction_zero, reproduction_one, max_def]
  exact ⟨hR, hdf.1, hdf.2, hbelow (by rw [hR]; norm_num)⟩

-- The endpoint at threshold agrees with the disease-free equilibrium.
example : let p := model 1 (1 / 2)
    endemic p 0 ∈ stateSpace ∧ field p (endemic p 0) = 0 ∧ endemic p 0 = diseaseFree p := by
  let p := model 1 (1 / 2)
  obtain ⟨_, _, _, _, hend, _⟩ :=
    competitive_exclusion p (by norm_num [p, model]) (by norm_num [p, model])
      (fun _ => by norm_num [p, model]) (by norm_num [p, model])
      (beta_pos (by norm_num) (by norm_num)) (fun _ => by norm_num [p, model])
      (rho_nonneg _ _) (by norm_num [p, model])
  have hR : reproductionNumber p 0 = 1 := reproduction_zero _ _
  exact ⟨(hend 0).2.1.mpr (by rw [hR]), (hend 0).1, (hend 0).2.2 hR⟩

example : let p := model (1 / 2) 2
    ¬ IsLyapunovStable p (diseaseFree p) ∧
      IsAsymptoticallyStable p (endemic p 1) ∧ endemic p 0 ∉ stateSpace := by
  let p := model (1 / 2) 2
  obtain ⟨_, _, hmax, _, _, _, hunstable, hsingle, _⟩ :=
    competitive_exclusion p (by norm_num [p, model]) (by norm_num [p, model])
      (fun _ => by norm_num [p, model]) (by norm_num [p, model])
      (beta_pos (by norm_num) (by norm_num)) (fun _ => by norm_num [p, model])
      (rho_nonneg _ _) (by norm_num [p, model])
  refine ⟨hunstable ?_, hsingle 1 0 (by decide) ?_ ?_⟩
  · rw [hmax]; norm_num [p, reproduction_zero, reproduction_one, max_def]
  · norm_num [p, reproduction_zero]
  · norm_num [p, reproduction_one]

example : let p := model 3 2
    endemic p 0 ∈ stateSpace ∧ endemic p 1 ∈ stateSpace ∧
      IsAsymptoticallyStable p (endemic p 0) ∧ IsUnstableTowardInterior p (endemic p 1) ∧
      ∀ e ∈ stateSpace, field p e = 0 → 0 < e 1 → e 2 ≤ 0 := by
  let p := model 3 2
  obtain ⟨_, _, _, _, _, _, _, _, hboth, _, hco⟩ :=
    competitive_exclusion p (by norm_num [p, model]) (by norm_num [p, model])
      (fun _ => by norm_num [p, model]) (by norm_num [p, model])
      (beta_pos (by norm_num) (by norm_num)) (fun _ => by norm_num [p, model])
      (rho_nonneg _ _) (by norm_num [p, model])
  obtain ⟨h₀, h₁, hstable, hunstable⟩ :=
    hboth 0 1 (by decide) (by norm_num [p, reproduction_one])
      (by norm_num [p, reproduction_zero, reproduction_one])
  refine ⟨h₀, h₁, hstable, hunstable, fun e he hF hpos => le_of_not_gt fun hpos' => ?_⟩
  have h := hco e he hF hpos hpos'
  norm_num [p, reproduction_zero, reproduction_one] at h

-- Reversing the dominant index gives the corresponding stability and escape conclusions.
example : IsAsymptoticallyStable (model 2 (1 / 2)) (endemic (model 2 (1 / 2)) 0) ∧
    endemic (model 2 (1 / 2)) 1 ∉ stateSpace ∧
    IsAsymptoticallyStable (model 2 3) (endemic (model 2 3) 1) ∧
    IsUnstableTowardInterior (model 2 3) (endemic (model 2 3) 0) := by
  let p := model 2 (1 / 2)
  let q := model 2 3
  obtain ⟨_, _, _, _, _, _, _, hsingle, _⟩ :=
    competitive_exclusion p (by norm_num [p, model]) (by norm_num [p, model])
      (fun _ => by norm_num [p, model]) (by norm_num [p, model])
      (beta_pos (by norm_num) (by norm_num)) (fun _ => by norm_num [p, model])
      (rho_nonneg _ _) (by norm_num [p, model])
  obtain ⟨_, _, _, _, _, _, _, _, hboth, _⟩ :=
    competitive_exclusion q (by norm_num [q, model]) (by norm_num [q, model])
      (fun _ => by norm_num [q, model]) (by norm_num [q, model])
      (beta_pos (by norm_num) (by norm_num)) (fun _ => by norm_num [q, model])
      (rho_nonneg _ _) (by norm_num [q, model])
  obtain ⟨hp, hinfeasible⟩ := hsingle 0 1 (by decide)
    (by norm_num [p, reproduction_one]) (by norm_num [p, reproduction_zero])
  exact ⟨hp, hinfeasible, (hboth 1 0 (by decide) (by norm_num [q, reproduction_zero])
    (by norm_num [q, reproduction_zero, reproduction_one])).2.2⟩

example : let p := model 2 2
    let K := segment ℝ (endemic p 0) (endemic p 1)
    let U := openSegment ℝ (endemic p 0) (endemic p 1)
    let m := (1 / 2 : ℝ) • endemic p 0 + (1 / 2 : ℝ) • endemic p 1
    endemic p 0 ≠ endemic p 1 ∧ m ∈ stateSpace ∧ field p m = 0 ∧ 0 < m 1 ∧ 0 < m 2 ∧
      (∀ x : ℝ → State, IsSolution p x → x 0 = m → ∀ t, 0 ≤ t → x t = m) ∧
      m ∈ U ∧ IsTransversallyAsymptoticallyStable p U K := by
  let p := model 2 2
  let m := (1 / 2 : ℝ) • endemic p 0 + (1 / 2 : ℝ) • endemic p 1
  obtain ⟨_, _, _, _, _, _, _, _, _, htied, _⟩ :=
    competitive_exclusion p (by norm_num [p, model]) (by norm_num [p, model])
      (fun _ => by norm_num [p, model]) (by norm_num [p, model])
      (beta_pos (by norm_num) (by norm_num)) (fun _ => by norm_num [p, model])
      (rho_nonneg _ _) (by norm_num [p, model])
  obtain ⟨hne, heq, hpos, hstat, hstab⟩ := htied
    (by rw [show reproductionNumber p 0 = 2 from reproduction_zero _ _,
      show reproductionNumber p 1 = 2 from reproduction_one _ _])
    (by norm_num [p, reproduction_zero])
  have hm : m ∈ openSegment ℝ (endemic p 0) (endemic p 1) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hmk := openSegment_subset_segment ℝ _ _ hm
  exact ⟨hne, (heq m hmk).1, (heq m hmk).2, (hpos m hm).1, (hpos m hm).2,
    fun x hx hx₀ t ht => (hstat x hx (hx₀.symm ▸ hmk) t ht).trans hx₀, hm, hstab⟩

end DomainsTest.Biology.Epidemiology.SIRSCompetitiveExclusion
