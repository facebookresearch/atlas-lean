/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.WeaklyCorrelatedMoment
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Bernoulli

/-! # Tests for `MathlibExt.ComputerScience.WeaklyCorrelatedMoment` -/

namespace MathlibExtTest.ComputerScience.WeaklyCorrelatedMoment

open MeasureTheory ProbabilityTheory

-- Test setup: a fair coin on `Bool`, the law `P` of a sample of one toss, and the sign `±1` of
-- a toss.
private noncomputable def fairBias : unitInterval :=
  ⟨1 / 2, by rw [unitInterval]; exact Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩

private noncomputable abbrev fairCoin : Measure Bool := bernoulliMeasure true false fairBias

private noncomputable abbrev P : Measure (Fin 1 → Bool) := Measure.pi fun _ => fairCoin

private def signOf (b : Bool) : ℝ := if b then 1 else -1

-- Test section: one fair sign (`n = 1`). Given its own coordinate the sign is known, so its
-- conditional expectation has absolute value `1`; given the other coordinates, of which there
-- are none, it is the mean `0`. Since `⌈log₂ 1⌉ = 0`, the bound is `4 * √p`, the moment form of
-- Hoeffding's inequality for one sign.
example (p : ℝ) (hp : 2 ≤ p) :
    eLpNorm (fun x : Fin 1 → Bool => signOf (x 0)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (4 * Real.sqrt p) := by
  have hsm : Measurable signOf := Measurable.of_discrete
  have hint : ∀ i : Fin 1, Integrable (fun x : Fin 1 → Bool => signOf (x i)) P :=
    fun _ => Integrable.of_finite
  have hcoord : ∀ i : Fin 1, ∀ᵐ x ∂P,
      |condExp (MeasurableSpace.comap (fun z : Fin 1 → Bool => z i) inferInstance) P
        (fun x => signOf (x i)) x| ≤ 1 := by
    intro i
    rw [condExp_of_stronglyMeasurable (measurable_pi_apply i).comap_le
      (hsm.comp (comap_measurable _)).stronglyMeasurable (hint i)]
    filter_upwards with x
    simp only [signOf]
    split_ifs <;> norm_num
  have hcompl : ∀ i : Fin 1, condExp (MeasurableSpace.comap
      (fun z : Fin 1 → Bool => fun j : {j : Fin 1 // j ≠ i} => z j) inferInstance) P
      (fun x => signOf (x i)) =ᵐ[P] 0 := by
    intro i
    have : IsEmpty {j : Fin 1 // j ≠ i} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
    have hbot : MeasurableSpace.comap
        (fun z : Fin 1 → Bool => fun j : {j : Fin 1 // j ≠ i} => z j) inferInstance = ⊥ := by
      refine le_antisymm ?_ bot_le
      rintro s ⟨t, -, rfl⟩
      rcases t.eq_empty_or_nonempty with rfl | ht
      · rw [Set.preimage_empty]
        exact @MeasurableSet.empty _ ⊥
      · rw [Subsingleton.eq_univ_of_nonempty ht, Set.preimage_univ]
        exact @MeasurableSet.univ _ ⊥
    have hmean : ∫ x, signOf (x i) ∂P = 0 := by
      rw [integral_comp_eval hsm.aestronglyMeasurable, integral_bernoulliMeasure]
      norm_num [signOf, fairBias]
    rw [hbot, condExp_bot, hmean]
    rfl
  have h := eLpNorm_sum_le_of_weakly_correlated (fun _ : Fin 1 => fairCoin)
    (fun i x => signOf (x i)) (fun i => hsm.comp (measurable_pi_apply i)) hint 1 0 zero_le_one
    le_rfl hcoord hcompl (fun i j hji => absurd (Subsingleton.elim j i) hji) p hp
  simpa using h

end MathlibExtTest.ComputerScience.WeaklyCorrelatedMoment
