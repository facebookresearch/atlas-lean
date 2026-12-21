/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.MulticopyPlasmidEstablishment

/-!
# Tests for establishment under random plasmid segregation

The tests use subcritical wild type, supercritical mutant cells with one or two copies,
and a type with zero division and death rates.
-/

namespace WantedExt.Biology.MulticopyPlasmidEstablishmentWanted

open MeasureTheory Filter Set
open scoped ENNReal Topology

private def birth (i : ℕ) : ℝ := if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 4 else 0

private def death (i : ℕ) : ℝ := if i = 0 then 2 else if i ≤ 2 then 1 else 0

private lemma birth_nonneg (i : ℕ) : 0 ≤ birth i := by
  unfold birth
  split_ifs <;> norm_num

private lemma death_nonneg (i : ℕ) : 0 ≤ death i := by
  unfold death
  split_ifs <;> norm_num

private lemma wild_subcritical : birth 0 < death 0 := by norm_num [birth, death]

example :
    (daughterLaw 2 1 {(0, 2)}).toReal = 1 / 6 ∧
    (daughterLaw 2 1 {p | p = (0, 2) ∨ p = (2, 0)}).toReal = 1 / 3 ∧
    (daughterLaw 2 1 {(1, 1)}).toReal = 2 / 3 := by
  obtain ⟨hm, hp, _⟩ := establishment_random_segregation 2 birth death (by decide)
    (fun i _ => birth_nonneg i) (fun i _ => death_nonneg i) wild_subcritical
  refine ⟨?_, ?_, ?_⟩
  · simpa [segregationProb, Nat.choose] using hm 1 (by decide) 0 (by decide)
  · have h := hp 1 (by decide) 0 (by decide : 0 ∈ pairRepresentatives 2 1)
    norm_num [pairProb, segregationProb, Nat.choose] at h
    exact h
  · have h := hp 1 (by decide) 1 (by decide : 1 ∈ pairRepresentatives 2 1)
    norm_num [pairProb, segregationProb, Nat.choose] at h
    exact h

example :
    IsProbabilityMeasure (cellEventLaw 2 birth death 1) ∧
    cellEventLaw 2 birth death 1 (Ioi (1 : ℝ≥0∞) ×ˢ univ) = ENNReal.ofReal (Real.exp (-3)) ∧
    (3 : ℝ) * (cellEventLaw 2 birth death 1 (univ ×ˢ {[]})).toReal = 1 ∧
    (3 : ℝ) * (cellEventLaw 2 birth death 1 (univ ×ˢ {cells | cells ≠ []})).toReal = 2 := by
  obtain ⟨_, _, he, _⟩ := establishment_random_segregation 2 birth death (by decide)
    (fun i _ => birth_nonneg i) (fun i _ => death_nonneg i) wild_subcritical
  obtain ⟨hp, ht, hd, hb⟩ := he 1 (by decide) (by decide)
  refine ⟨hp, ?_, ?_, ?_⟩
  · norm_num [birth, death] at ht
    simpa using ht 1 (by norm_num)
  · norm_num [birth, death] at hd
    exact hd
  · norm_num [birth, death] at hb
    exact hb

example (t : ℝ) (ht : 0 ≤ t) :
    IsProbabilityMeasure (cellEventLaw 3 birth death 3) ∧
    cellEventLaw 3 birth death 3 (Ioi (ENNReal.ofReal t) ×ˢ univ) = 1 := by
  obtain ⟨_, _, he, _⟩ := establishment_random_segregation 3 birth death (by decide)
    (fun i _ => birth_nonneg i) (fun i _ => death_nonneg i) wild_subcritical
  obtain ⟨hp, hs, _⟩ := he 3 (by decide) (by decide)
  exact ⟨hp, by simpa [birth, death] using hs t ht⟩

example :
    IsProbabilityMeasure (generationLaw 2 birth death 2 [0, 1, 2]) ∧
    generationLaw 2 birth death 2 [0, 1, 2] {cells | ∀ i ∈ cells, 0 < i ∧ i ≤ 2} = 1 ∧
    generationLaw 2 birth death 2 [0, 1, 2] =
      Measure.map (fun p : Population × Population => p.1 ++ p.2)
        ((generationLaw 2 birth death 2 [0, 1]).prod (generationLaw 2 birth death 2 [2])) := by
  obtain ⟨_, _, _, hg, ha, _⟩ := establishment_random_segregation 2 birth death (by decide)
    (fun i _ => birth_nonneg i) (fun i _ => death_nonneg i) wild_subcritical
  obtain ⟨hp, hs⟩ := hg 2 [0, 1, 2] (by simp)
  exact ⟨hp, hs, ha 2 [0, 1] [2] (by simp) (by simp)⟩

example :
    Tendsto (MathlibExt.Probability.LinearBirthDeath.extinctionProb (birth 0) (death 0))
      atTop (𝓝 1) ∧
    IsLeast (extinctionSolutions 2 birth death)
      (fun i : Fin 3 => extinctionProb 2 birth death i.val) ∧
    establishmentProb 2 birth death = 1 - extinctionProb 2 birth death 1 := by
  obtain ⟨_, _, _, _, _, hw, hl, he, _⟩ := establishment_random_segregation 2 birth death
    (by decide) (fun i _ => birth_nonneg i) (fun i _ => death_nonneg i) wild_subcritical
  exact ⟨hw, hl, he⟩

example :
    Tendsto (MathlibExt.Probability.LinearBirthDeath.extinctionProb (birth 1) (death 1))
      atTop (𝓝 (extinctionProb 1 birth death 1)) ∧
    establishmentProb 1 birth death = 1 / 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, ho, _⟩ := establishment_random_segregation 1 birth death
    (by decide) (fun i _ => birth_nonneg i) (fun i _ => death_nonneg i) wild_subcritical
  obtain ⟨ht, he⟩ := ho rfl (by norm_num [birth, death])
  exact ⟨ht, by linarith [show death 1 / birth 1 = 1 / 2 by norm_num [birth, death]]⟩

example : establishmentProb 2 birth death = 1 / 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ht⟩ := establishment_random_segregation 2 birth death
    (by decide) (fun i _ => birth_nonneg i) (fun i _ => death_nonneg i) wild_subcritical
  have he := ht rfl (by norm_num [birth]) (by norm_num [birth]) (by norm_num [birth, death])
  rw [show death 1 / birth 1 = 1 / 2 by norm_num [birth, death],
    show death 2 / birth 2 = 1 / 4 by norm_num [birth, death]] at he
  have hs : Real.sqrt (9 - 6 * (1 / 2) + 9 * (1 / 2) ^ 2 - 8 * (1 / 4)) = 5 / 2 := by
    rw [show (9 - 6 * (1 / 2) + 9 * (1 / 2) ^ 2 - 8 * (1 / 4) : ℝ) =
      (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [he, hs]
  norm_num

end WantedExt.Biology.MulticopyPlasmidEstablishmentWanted
