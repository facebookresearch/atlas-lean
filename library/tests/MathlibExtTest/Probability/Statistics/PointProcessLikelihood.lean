/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.PointProcessLikelihood
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Count

/-!
# Tests for the point-process likelihood and the information of binned counts

The tests work on the two-point space `Fin 2` with counting measure. The intensity `exp t`, constant
in space, has the same binned information in one bin holding both points as Fisher information. The
intensity `exp (t x)` at `t = 0`, in that one bin, has binned information `1 / 2` against Fisher
information `1`. A bin on which the intensity vanishes contributes `0`. The bound is applied to one
bin for any intensity `u ≥ 0` with integrable `(∂_θ u)² / u`. The point-process likelihood of a
constant intensity is computed, and the binned likelihood of two points in different singletons is
the product of the two intensity values times `exp (-∫ u)`.
-/

namespace MathlibExtTest.Probability.Statistics.PointProcessLikelihood

open MeasureTheory
open MathlibExt.Probability.Statistics.PointProcessLikelihood
open MathlibExt.Probability.Statistics.FisherInformation (fisherInformation)

-- The two singletons of `Fin 2`, a partition of `Fin 2`.
private def singletons : Fin 2 → Set (Fin 2) := fun k => {k}

-- One bin holding all of `Fin 2`.
private def wholeSpace : Fin 1 → Set (Fin 2) := fun _ => Set.univ

-- The intensity `exp t`, constant in space: one bin holding both points of `Fin 2` keeps all the
-- information.
example (θ : ℝ) :
    binnedInformation Measure.count (fun t (_ : Fin 2) => Real.exp t) wholeSpace θ =
      fisherInformation Measure.count (fun t (_ : Fin 2) => Real.exp t) θ := by
  simp only [binnedInformation_def, fisherInformation, wholeSpace, Real.deriv_exp,
    Measure.restrict_univ]
  simp [Real.exp_ne_zero, sq]

-- The intensity `exp (t x)` at `t = 0`, in one bin holding both points: binned information `1 / 2`
-- against Fisher information `1`.
private theorem deriv_expMul (x : Fin 2) : deriv (fun t => Real.exp (t * (x : ℝ))) 0 = x := by
  simp

example :
    binnedInformation Measure.count (fun t (x : Fin 2) => Real.exp (t * (x : ℝ))) wholeSpace 0 =
        1 / 2 ∧
      fisherInformation Measure.count (fun t (x : Fin 2) => Real.exp (t * (x : ℝ))) 0 = 1 := by
  simp only [binnedInformation_def, fisherInformation, wholeSpace, deriv_expMul,
    Measure.restrict_univ]
  norm_num [Fin.sum_univ_two]

-- An intensity that vanishes on the bin `{0}`: that bin contributes `0`, and the bin `{1}` gives
-- the information `exp θ`.
example (θ : ℝ) :
    binnedInformation Measure.count (fun t (x : Fin 2) => if x = 0 then 0 else Real.exp t)
      singletons θ = Real.exp θ := by
  simp only [binnedInformation_def, singletons, Fin.sum_univ_two]
  simp [Real.exp_ne_zero, sq]

-- The bound for one bin, for any intensity `u ≥ 0` with integrable `(∂_θ u)² / u`:
-- `(∫ ∂_θ u)² / ∫ u ≤ ∫ (∂_θ u)² / u`.
example {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : ℝ → α → ℝ} {θ : ℝ}
    (hu : ∀ t x, 0 ≤ u t x)
    (hI : Integrable (fun x => deriv (fun t => u t x) θ ^ 2 / u θ x) μ) :
    (∫ x, deriv (fun t => u t x) θ ∂μ) ^ 2 / ∫ x, u θ x ∂μ ≤ fisherInformation μ u θ := by
  have h := binnedInformation_le_fisherInformation (A := fun _ : Fin 1 => (Set.univ : Set α))
    (fun _ => MeasurableSet.univ) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (Set.iUnion_const _) hu hI
  simpa [binnedInformation_def] using h

-- The point-process likelihood of the constant intensity `2` and a configuration of `n` points.
example {n : ℕ} (x : Fin n → Fin 2) :
    pointProcessLikelihood Measure.count (fun (_ : Unit) (_ : Fin 2) => (2 : ℝ)) () x =
      2 ^ n * Real.exp (-4) := by
  simp only [pointProcessLikelihood_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num [Fin.sum_univ_two]

-- Two points in different singletons: the binned likelihood of their counts is
-- `exp (-∫ u) * u 0 * u 1`.
open Classical in
example (u : Fin 2 → ℝ) :
    binnedLikelihood Measure.count (fun (_ : Unit) => u) singletons ()
        (fun k => (Finset.univ.filter fun i => (id i : Fin 2) ∈ singletons k).card) =
      Real.exp (-∫ y, u y ∂Measure.count) * (u 0 * u 1) := by
  rw [binnedLikelihood_eq_of_injective (A := singletons) (fun _ => MeasurableSet.singleton _)
      (fun i j hij => Set.disjoint_singleton.mpr hij) (by ext; simp [singletons])
      Integrable.of_finite id (b := id) (fun i => rfl) Function.injective_id]
  simp [singletons, Fin.prod_univ_two]

end MathlibExtTest.Probability.Statistics.PointProcessLikelihood
