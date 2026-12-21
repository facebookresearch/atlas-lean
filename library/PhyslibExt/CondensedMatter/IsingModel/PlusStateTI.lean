/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.InfiniteVolume
public import PhyslibExt.StatisticalMechanics.RandomCluster.InfiniteVolumeTranslationInvariance

/-!
# Translation invariance of the plus state from decay of shifted integrals

If shifts of the plus-boundary box measures become indistinguishable on bounded continuous
functions, the plus state is translation invariant.

## i. Overview

The plus state is a weak limit along a subsequence of the box measures `μ⁺_{Λ_n}`, and the shift of
`μ⁺_{Λ_n}` is the plus measure on the shifted box. If `∫ f dμ⁺_{Λ_n} - ∫ f ∘ shift_g dμ⁺_{Λ_n} → 0`
for every bounded continuous `f` (`pst_PlusIntegralShiftDecay`), the limit is invariant under `g`.
The decay holds trivially for the identity shift.

## ii. Key results

- `StatMech.Ising.pst_PlusIntegralShiftDecay` : decay of shifted integrals
- `StatMech.Ising.pst_plusState_isTranslationInvariant_of_decay` : translation invariance of the
  plus state
- `StatMech.Ising.pst_minusState_isTranslationInvariant_of_decay` : translation invariance of the
  minus state

## iii. Table of contents

- A. Shifted box measures
- B. Decay of shifted integrals
- C. Translation invariance

## iv. References

- H.-O. Georgii, *Gibbs Measures and Phase Transitions*, de Gruyter (1988; 2nd ed. 2011), Chapter 5
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter Topology BoundedContinuousFunction
open scoped BigOperators ENNReal StatMech


namespace StatMech

namespace Ising

open StatMech.Lattice StatMech.ConfigSpace

variable {d : ℕ}

/-! ## A. Shifted box measures -/

/-- The plus-boundary box measure on `Λ_n` pushed forward by the shift `g`. -/
noncomputable def pst_plusShiftedFinite (β h : ℝ) (g : Multiplicative (Site d)) (n : ℕ) :
    ProbabilityMeasure (ConfigSpace (Site d)) :=
  (plusMeasure d n β h).map (shift g)

/-- The minus-boundary box measure on `Λ_n` pushed forward by the shift `g`. -/
noncomputable def pst_minusShiftedFinite (β h : ℝ) (g : Multiplicative (Site d)) (n : ℕ) :
    ProbabilityMeasure (ConfigSpace (Site d)) :=
  (minusMeasure d n β h).map (shift g)

/-- Integrating a bounded continuous `f` against the pushforward of a probability measure `μ`
on configurations by the shift `g` is integrating `f ∘ shift g` against `μ`. -/
private lemma integral_map_shift (g : Multiplicative (Site d))
    (μ : ProbabilityMeasure (ConfigSpace (Site d))) (f : ConfigSpace (Site d) →ᵇ ℝ) :
    (∫ x, f x ∂((μ.map (shift g) : ProbabilityMeasure _) : Measure _))
      = ∫ x, f (shift g x) ∂(μ : Measure _) := by
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_shift g).measurable.aemeasurable
      f.continuous.aestronglyMeasurable]

lemma pst_integral_plusShifted (β h : ℝ) (g : Multiplicative (Site d)) (n : ℕ)
    (f : ConfigSpace (Site d) →ᵇ ℝ) :
    (∫ x, f x ∂((pst_plusShiftedFinite β h g n : ProbabilityMeasure _) : Measure _))
      = ∫ x, f (shift g x)
          ∂((plusMeasure d n β h : ProbabilityMeasure _) : Measure _) :=
  integral_map_shift g (plusMeasure d n β h) f

lemma pst_integral_minusShifted (β h : ℝ) (g : Multiplicative (Site d)) (n : ℕ)
    (f : ConfigSpace (Site d) →ᵇ ℝ) :
    (∫ x, f x ∂((pst_minusShiftedFinite β h g n : ProbabilityMeasure _) : Measure _))
      = ∫ x, f (shift g x)
          ∂((minusMeasure d n β h : ProbabilityMeasure _) : Measure _) :=
  integral_map_shift g (minusMeasure d n β h) f

/-! ## B. Decay of shifted integrals -/

/-- Along `φ`, integrals of bounded continuous functions against the plus box measures and their
shifts by `g` become equal. -/
def pst_PlusIntegralShiftDecay (β h : ℝ) (g : Multiplicative (Site d)) (φ : ℕ → ℕ) : Prop :=
  ∀ f : ConfigSpace (Site d) →ᵇ ℝ,
    Tendsto (fun n =>
        (∫ x, f x ∂((plusMeasure d (φ n) β h : ProbabilityMeasure _) : Measure _))
          - (∫ x, f (shift g x)
              ∂((plusMeasure d (φ n) β h : ProbabilityMeasure _) : Measure _)))
      atTop (𝓝 0)

/-- Along `φ`, integrals of bounded continuous functions against the minus box measures and their
shifts by `g` become equal. -/
def pst_MinusIntegralShiftDecay (β h : ℝ) (g : Multiplicative (Site d)) (φ : ℕ → ℕ) : Prop :=
  ∀ f : ConfigSpace (Site d) →ᵇ ℝ,
    Tendsto (fun n =>
        (∫ x, f x ∂((minusMeasure d (φ n) β h : ProbabilityMeasure _) : Measure _))
          - (∫ x, f (shift g x)
              ∂((minusMeasure d (φ n) β h : ProbabilityMeasure _) : Measure _)))
      atTop (𝓝 0)

/-- If probability measures `μ n` on configurations converge weakly to `ν`, and for every bounded
continuous `f` the difference `∫ f dμ n - ∫ f ∘ shift g dμ n` tends to `0`, then the pushforwards of
`μ n` by the shift `g` also converge weakly to `ν`. -/
private lemma weakConvergesTo_map_shift_of_decay (g : Multiplicative (Site d))
    (μ : ℕ → ProbabilityMeasure (ConfigSpace (Site d)))
    (ν : ProbabilityMeasure (ConfigSpace (Site d))) (hconv : WeakConvergesTo μ ν)
    (hdecay : ∀ f : ConfigSpace (Site d) →ᵇ ℝ,
      Tendsto (fun n => (∫ x, f x ∂(μ n : Measure _)) - ∫ x, f (shift g x) ∂(μ n : Measure _))
        atTop (𝓝 0)) :
    WeakConvergesTo (fun n => (μ n).map (shift g)) ν := by
  apply weakConvergesTo_of_forall_tendsto_integral
  intro f
  have hcentred := hconv.tendsto_integral f
  have key :
      Tendsto (fun n => ∫ x, f (shift g x) ∂(μ n : Measure _)) atTop
        (𝓝 (∫ x, f x ∂(ν : Measure _))) := by
    have hsub := hcentred.sub (hdecay f)
    simp only [sub_zero] at hsub
    exact hsub.congr (fun n => by ring)
  exact key.congr (fun n => (integral_map_shift g (μ n) f).symm)

lemma pst_plusShifted_weakConverges_of_decay (β h : ℝ) (g : Multiplicative (Site d)) (φ : ℕ → ℕ)
    (hconv : WeakConvergesTo (fun n => plusMeasure d (φ n) β h) (plusState d β h))
    (hdecay : pst_PlusIntegralShiftDecay β h g φ) :
    WeakConvergesTo (fun n => pst_plusShiftedFinite β h g (φ n)) (plusState d β h) :=
  weakConvergesTo_map_shift_of_decay g (fun n => plusMeasure d (φ n) β h) (plusState d β h)
    hconv hdecay

lemma pst_minusShifted_weakConverges_of_decay (β h : ℝ) (g : Multiplicative (Site d)) (φ : ℕ → ℕ)
    (hconv : WeakConvergesTo (fun n => minusMeasure d (φ n) β h) (minusState d β h))
    (hdecay : pst_MinusIntegralShiftDecay β h g φ) :
    WeakConvergesTo (fun n => pst_minusShiftedFinite β h g (φ n)) (minusState d β h) :=
  weakConvergesTo_map_shift_of_decay g (fun n => minusMeasure d (φ n) β h) (minusState d β h)
    hconv hdecay

lemma pst_plusState_map_shift_of_decay (β h : ℝ) (g : Multiplicative (Site d))
    (hdecay : ∀ φ : ℕ → ℕ, StrictMono φ →
        WeakConvergesTo (fun n => plusMeasure d (φ n) β h) (plusState d β h) →
        pst_PlusIntegralShiftDecay β h g φ) :
    Measure.map (shift g) (plusState d β h : Measure (ConfigSpace (Site d)))
      = (plusState d β h : Measure (ConfigSpace (Site d))) := by
  obtain ⟨φ, hφ, hconv⟩ := plusState_isInfiniteVolumeState d β h
  exact StatMech.FK.erg_measure_map_eq_of_translated_converges
    (fun n => plusMeasure d (φ n) β h) (plusState d β h) (continuous_shift g) hconv
    (pst_plusShifted_weakConverges_of_decay β h g φ hconv (hdecay φ hφ hconv))

lemma pst_minusState_map_shift_of_decay (β h : ℝ) (g : Multiplicative (Site d))
    (hdecay : ∀ φ : ℕ → ℕ, StrictMono φ →
        WeakConvergesTo (fun n => minusMeasure d (φ n) β h) (minusState d β h) →
        pst_MinusIntegralShiftDecay β h g φ) :
    Measure.map (shift g) (minusState d β h : Measure (ConfigSpace (Site d)))
      = (minusState d β h : Measure (ConfigSpace (Site d))) := by
  obtain ⟨φ, hφ, hconv⟩ := minusState_isInfiniteVolumeState d β h
  exact StatMech.FK.erg_measure_map_eq_of_translated_converges
    (fun n => minusMeasure d (φ n) β h) (minusState d β h) (continuous_shift g) hconv
    (pst_minusShifted_weakConverges_of_decay β h g φ hconv (hdecay φ hφ hconv))

/-! ## C. Translation invariance -/

lemma pst_plusState_isTranslationInvariant_of_decay (β h : ℝ)
    (hdecay : ∀ (g : Multiplicative (Site d)) (φ : ℕ → ℕ), StrictMono φ →
        WeakConvergesTo (fun n => plusMeasure d (φ n) β h) (plusState d β h) →
        pst_PlusIntegralShiftDecay β h g φ) :
    ConfigSpace.IsTranslationInvariant (G := Multiplicative (Site d))
      (plusState d β h : Measure (ConfigSpace (Site d))) := by
  intro g
  exact ⟨measurable_shift g, pst_plusState_map_shift_of_decay β h g (hdecay g)⟩

lemma pst_minusState_isTranslationInvariant_of_decay (β h : ℝ)
    (hdecay : ∀ (g : Multiplicative (Site d)) (φ : ℕ → ℕ), StrictMono φ →
        WeakConvergesTo (fun n => minusMeasure d (φ n) β h) (minusState d β h) →
        pst_MinusIntegralShiftDecay β h g φ) :
    ConfigSpace.IsTranslationInvariant (G := Multiplicative (Site d))
      (minusState d β h : Measure (ConfigSpace (Site d))) := by
  intro g
  exact ⟨measurable_shift g, pst_minusState_map_shift_of_decay β h g (hdecay g)⟩

lemma pst_plusIntegralShiftDecay_one (β h : ℝ) (φ : ℕ → ℕ) :
    pst_PlusIntegralShiftDecay β h (1 : Multiplicative (Site d)) φ := by
  intro f
  simp [shift_one]

lemma pst_minusIntegralShiftDecay_one (β h : ℝ) (φ : ℕ → ℕ) :
    pst_MinusIntegralShiftDecay β h (1 : Multiplicative (Site d)) φ := by
  intro f
  simp [shift_one]

end Ising

end StatMech
