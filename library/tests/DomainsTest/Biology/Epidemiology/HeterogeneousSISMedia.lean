/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HeterogeneousSISMedia

/-! # Tests for the heterogeneous mean-field SIS threshold with media coverage -/

open Filter Topology
open MathlibExt.Analysis.ODE (IsForwardSolution)
open WantedExt.Biology.HeterogeneousSISMediaWanted

namespace DomainsTest.Biology.Epidemiology.HeterogeneousSISMedia

private noncomputable def params (m : ℝ) : Params 2 where
  p _ := 1 / 2
  beta := 1
  mu := 1
  a := 1
  omega := 1
  lambda := 1
  m0 := m
  N := 2

private lemma p_nonneg (m : ℝ) (k : Fin 2) : 0 ≤ (params m).p k := by
  norm_num [params]

private lemma p_sum (m : ℝ) : ∑ k, (params m).p k = 1 := by
  norm_num [params, Fin.sum_univ_two]

private lemma mean_eq (m : ℝ) : (params m).meanDegree = 3 / 2 := by
  norm_num [Params.meanDegree, params, Fin.sum_univ_two, degree]

private lemma second_eq (m : ℝ) : (params m).secondMoment = 5 / 2 := by
  norm_num [Params.secondMoment, params, Fin.sum_univ_two, degree]

private noncomputable def belowBox : State 2 := ((fun _ => 1 / 4), 0)

/-- A positive infection fraction with initial media below the baseline lies on a global
physical trajectory that approaches both the box and the disease-free state. -/
example : ∃ x : ℝ → State 2,
    IsForwardSolution (params 1).field x ∧ x 0 = belowBox ∧
    (∀ t, 0 ≤ t → x t ∈ physicalDomain 2) ∧
    Tendsto (fun t => Metric.infDist (x t) (params 1).box) atTop (𝓝 0) ∧
    Tendsto x atTop (𝓝 (params 1).diseaseFree) := by
  obtain ⟨hex, hforward, -, -, -, -, hsub, -, -, hpositive, -⟩ :=
    threshold 2 (by decide) (params 1) (p_nonneg 1) (p_sum 1)
      (by decide) one_pos one_pos one_pos one_pos one_pos zero_le_one
  have hphysical : belowBox ∈ physicalDomain 2 := by
    refine ⟨fun _ => ⟨?_, ?_⟩, le_rfl⟩ <;> norm_num [belowBox]
  obtain ⟨x, hx, hx₀⟩ := hex belowBox hphysical
  have hxphys : x 0 ∈ physicalDomain 2 := hx₀ ▸ hphysical
  obtain ⟨hphys, hbox⟩ := hforward x hx hxphys
  have hR := (hpositive one_pos).2 (by norm_num [params])
  exact ⟨x, hx, hx₀, hphys, hbox, (hsub hR).2 x hx hxphys⟩

example :
    (params 1).diseaseFree ∈ physicalDomain 2 ∧
    (params 1).field (params 1).diseaseFree = 0 ∧
    (∀ z ∈ physicalDomain 2, (params 1).field z = 0 → z.1 = 0 → z = (params 1).diseaseFree) ∧
    (params 1).reproductionNumber = 11 / 18 ∧
    (params 1).reproductionNumber < 1 ∧
    IsLyapunovStableOn (params 1).field (physicalDomain 2) (params 1).diseaseFree := by
  obtain ⟨-, -, hfree, heq, hunique, hformula, hsub, -, -, hpositive, -⟩ :=
    threshold 2 (by decide) (params 1) (p_nonneg 1) (p_sum 1)
      (by decide) one_pos one_pos one_pos one_pos one_pos zero_le_one
  have hR : (params 1).reproductionNumber < 1 := by
    simpa [params] using (hpositive one_pos).1
  refine ⟨hfree, heq, hunique, ?_, hR, (hsub hR).1⟩
  rw [hformula, mean_eq]
  norm_num [params, Fin.sum_univ_two, degree]

example :
    (params 0).reproductionNumber = 5 / 3 ∧
    ¬ IsLyapunovStableOn (params 0).field (physicalDomain 2) (params 0).diseaseFree ∧
    ({params 0 with omega := 2}).reproductionNumber = (params 0).reproductionNumber ∧
    (params 1).reproductionNumber < (params 0).reproductionNumber := by
  obtain ⟨-, -, -, -, -, -, -, hsuper, hzero, -, hanti⟩ :=
    threshold 2 (by decide) (params 0) (p_nonneg 0) (p_sum 0)
      (by decide) one_pos one_pos one_pos one_pos one_pos le_rfl
  have hR : (params 0).reproductionNumber = 5 / 3 := by
    rw [(hzero rfl).1, mean_eq, second_eq]
    norm_num [params]
  refine ⟨hR, hsuper (by rw [hR]; norm_num), (hzero rfl).2 2 (by norm_num), ?_⟩
  exact hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
    (show (1 : ℝ) ∈ Set.Ici 0 from zero_le_one) zero_lt_one

end DomainsTest.Biology.Epidemiology.HeterogeneousSISMedia
