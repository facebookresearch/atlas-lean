/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UpperSetDomination
import MathlibExt.Probability.StochasticOrder.StochasticDomination
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Tests for first-order stochastic domination

Compute upper-set masses for point masses on finite chains, check a non-discrete σ-algebra and
the infinite-mass boundary, and compare the relation with the existing configuration-space one.
-/

open MeasureTheory

private theorem dirac_dominated_of_le {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    (Measure.dirac a).IsStochasticallyDominated (Measure.dirac b) := by
  classical
  intro U hUm hU
  rw [Measure.dirac_apply' a hUm, Measure.dirac_apply' b hUm]
  by_cases ha : a ∈ U
  · simp [ha, hU hab ha]
  · simp [ha]

-- The two Dirac laws on a two-point chain compare in only one direction.
example : (Measure.dirac (0 : Fin 2)).IsStochasticallyDominated (Measure.dirac 1) :=
  dirac_dominated_of_le (by decide)

example : ¬ (Measure.dirac (1 : Fin 2)).IsStochasticallyDominated (Measure.dirac 0) := by
  intro h
  let U := Set.Ici (1 : Fin 2)
  have hUm := DiscreteMeasurableSpace.forall_measurableSet U
  have hmass := h U hUm (IsUpperSet.Ici 1)
  have h0 : (0 : Fin 2) ∉ U := by decide
  have h1 : (1 : Fin 2) ∈ U := by decide
  classical
  simp [Measure.dirac_apply' _ hUm, h0, h1] at hmass

-- With the trivial σ-algebra the separating upper set is no longer tested.
example : @Measure.IsStochasticallyDominated (Fin 2) ⊥ inferInstance
    (@Measure.dirac (Fin 2) ⊥ 1) (@Measure.dirac (Fin 2) ⊥ 0) := by
  intro U hUm _
  rcases MeasurableSpace.measurableSet_bot_iff.mp hUm with rfl | rfl <;> simp

-- Reflexivity and the direct endpoint comparison, without the new API lemmas.
example : (Measure.dirac (1 : Fin 3)).IsStochasticallyDominated (Measure.dirac 1) :=
  dirac_dominated_of_le (by decide)

example : (Measure.dirac (0 : Fin 3)).IsStochasticallyDominated (Measure.dirac 2) :=
  dirac_dominated_of_le (by decide)

-- Client check: chain the adjacent comparisons (and insert a reflexive comparison).
example : (Measure.dirac (0 : Fin 3)).IsStochasticallyDominated (Measure.dirac 2) := by
  have h01 : (Measure.dirac (0 : Fin 3)).IsStochasticallyDominated (Measure.dirac 1) :=
    dirac_dominated_of_le (by decide)
  have h12 : (Measure.dirac (1 : Fin 3)).IsStochasticallyDominated (Measure.dirac 2) :=
    dirac_dominated_of_le (by decide)
  exact (h01.trans (Measure.IsStochasticallyDominated.refl _)).trans h12

-- With no finiteness assumption, the infinite mass of the whole space is not lost.
example : ¬ ((⊤ : ENNReal) • Measure.dirac (0 : Fin 2)).IsStochasticallyDominated 0 := by
  intro h
  have hmass := h Set.univ MeasurableSet.univ isUpperSet_univ
  simp [smul_apply] at hmass

-- Independently compare sums of point masses on every upper set.
private theorem pure_upper_set_sums (U : Set (Fin 2)) (hU : IsUpperSet U) :
    (∑' x, U.indicator (PMF.pure (0 : Fin 2)) x) ≤ ∑' x, U.indicator (PMF.pure (1 : Fin 2)) x := by
  have hUm := DiscreteMeasurableSpace.forall_measurableSet U
  rw [← (PMF.pure (0 : Fin 2)).toMeasure_apply hUm, ← (PMF.pure (1 : Fin 2)).toMeasure_apply hUm,
    PMF.toMeasure_pure, PMF.toMeasure_pure]
  exact dirac_dominated_of_le (by decide : (0 : Fin 2) ≤ 1) U hUm hU

-- The discrete characterization converts the sum comparison into measure domination.
example : (PMF.pure (0 : Fin 2)).toMeasure.IsStochasticallyDominated (PMF.pure 1).toMeasure :=
  (Measure.isStochasticallyDominated_toMeasure_iff _ _).mpr pure_upper_set_sums

-- Specialization uses the existing coordinatewise order, product σ-algebra and relation.
example {E : Type*} (ν μ : Measure (StatMech.ConfigSpace E)) :
    ν.IsStochasticallyDominated μ ↔ StatMech.StochasticallyDominated ν μ :=
  Iff.rfl
