/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SequenceCenterSampler

/-!
# Tests for the sequence-center birth–death sampler

The count chain stays at the only count for one observation. With three observations, check the
boundary and a pair of opposite transitions. The last examples exercise the constructed kernels
on two equal observations: the indices, not the values, distinguish the centers.
-/

noncomputable section

namespace DomainsTest.Biology.ComputationalBiology.SequenceCenterSampler

open MeasureTheory ProbabilityTheory Filter
open WantedExt.Biology.SequenceCenterGaussianMixtureWanted
open scoped ENNReal NNReal Topology

example : Sampler.transition (fun _ : Fin 1 => 1) 0 0 = 1 := by
  norm_num [Sampler.transition, Sampler.walk, Sampler.edge, Sampler.accept, Fin.sum_univ_one]

private def weights : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]

example : Sampler.transition weights 0 1 = 1 / 6 ∧ Sampler.transition weights 1 0 = 1 / 12 ∧
    Sampler.transition weights 0 2 = 0 := by
  norm_num [Sampler.transition, Sampler.walk, Sampler.edge, Sampler.accept, weights]

private def obs : Fin 2 → Unit := fun _ => ()
private def dist : Unit → Unit → ℝ := fun _ _ => 0

private def one : SamplerState 2 := ⟨0, ((fun _ => 1), (fun _ => 1), fun _ => 0), fun _ => 0⟩
private def two : SamplerState 2 := ⟨1, ((fun _ => 1 / 2), (fun _ => 2), id), id⟩

private lemma one_valid : Valid 1 2 (parameters one) := by
  refine ⟨fun _ => zero_lt_one, ?_, fun _ => ⟨le_rfl, by change (1 : ℝ) ≤ 2; norm_num⟩,
    fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩
  change ∑ _ : Fin 1, (1 : ℝ) = 1
  simp

private lemma two_valid : Valid 1 2 (parameters two) := by
  refine ⟨fun _ => ?_, ?_, fun _ => ⟨by change (1 : ℝ) ≤ 2; norm_num, le_rfl⟩,
    Function.injective_id⟩
  · change (0 : ℝ) < 1 / 2
    norm_num
  · change ∑ _ : Fin 2, (1 / 2 : ℝ) = 1
    norm_num

private noncomputable abbrev result := birthDeathSampler dist obs (by decide) (fun _ _ => le_rfl)
  1 (by norm_num) 1 1 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : 0 < result.val.2.2.1 one {t | IsBirthAt one 1 t} ∧
    0 < result.val.2.2.1 two {t | ∃ i, IsBirthAt t i two} := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hb, hd, _⟩ := result.property.1
  exact ⟨hb one one_valid 1 (by simp [one]), hd two two_valid (by decide)⟩

example : Tendsto (fun n : ℕ => etvDist ((result.val.1 ^ n) two)
    (augmentedPosterior 1 dist obs 1 1 1 1 2)) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := result.property.1
  exact h two two_valid

example : (augmentedPosterior 1 dist obs 1 1 1 1 2).map parameters =
    jointPosterior 1 dist obs 1 1 1 1 2 := result.property.2.2.2.1

end DomainsTest.Biology.ComputationalBiology.SequenceCenterSampler
