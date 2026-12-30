/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.HierarchyAction
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Determination of path laws by products of moments

Finite products of time-indexed moments are bounded continuous functions. Their linear span
is a real algebra separating paths, so the finite-measure uniqueness theorem for Polish
spaces applies directly on continuous path space.
-/

open MeasureTheory Set BoundedContinuousFunction
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- Evaluate one moment product at each time in `S`, then multiply the results. -/
@[expose] public def timeProduct (S : Finset ℝ≥0) (l : ℝ≥0 → List ℕ) (p : CPath) : ℝ :=
  ∏ t ∈ S, word (l t) (p t)

private lemma timeProduct_mul (S T : Finset ℝ≥0) (l r : ℝ≥0 → List ℕ) :
    ∃ u : ℝ≥0 → List ℕ, ∀ p,
      timeProduct S l p * timeProduct T r p = timeProduct (S ∪ T) u p := by
  classical
  let a := fun t => if t ∈ S then l t else []
  let b := fun t => if t ∈ T then r t else []
  refine ⟨fun t => a t ++ b t, fun p => ?_⟩
  have h₁ : timeProduct S l p = timeProduct (S ∪ T) a p := by
    refine Eq.trans (b := timeProduct S a p) (Finset.prod_congr rfl fun t ht => ?_)
      (Finset.prod_subset Finset.subset_union_left fun t _ ht => ?_)
    · simp [a, ht]
    · simp [a, ht, word]
  have h₂ : timeProduct T r p = timeProduct (S ∪ T) b p := by
    refine Eq.trans (b := timeProduct T b p) (Finset.prod_congr rfl fun t ht => ?_)
      (Finset.prod_subset Finset.subset_union_right fun t _ ht => ?_)
    · simp [b, ht]
    · simp [b, ht, word]
  rw [h₁, h₂]
  simp only [timeProduct, word_append, Finset.prod_mul_distrib]

private def products : Submonoid (CPath →ᵇ ℝ) where
  carrier := {f | ∃ S l, ∀ p, f p = timeProduct S l p}
  one_mem' := ⟨∅, fun _ => [], fun p => by simp [timeProduct]⟩
  mul_mem' := by
    rintro f g ⟨S, l, hl⟩ ⟨T, r, hr⟩
    obtain ⟨u, hu⟩ := timeProduct_mul S T l r
    exact ⟨S ∪ T, u, fun p => by rw [mul_apply, hl, hr, hu]⟩

private def testAlgebra : StarSubalgebra ℝ (CPath →ᵇ ℝ) where
  toSubalgebra := Algebra.adjoin ℝ (products : Set (CPath →ᵇ ℝ))
  star_mem' := by
    intro a ha
    have h : star a = a := by ext p; simp [star_apply]
    rwa [h]

private lemma separating : (testAlgebra.map (toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro p q hpq
  obtain ⟨t, ht⟩ : ∃ t, p t ≠ q t := not_forall.mp fun he => hpq (ContinuousMap.ext he)
  obtain ⟨a, ha⟩ : ∃ a, powerMoment a (p t) ≠ powerMoment a (q t) :=
    not_forall.mp fun he => ht (state_ext he)
  have hc : Continuous (powerMoment a) := continuous_pairing (by fun_prop)
  let f : CPath →ᵇ ℝ := mkOfBound ⟨fun p => powerMoment a (p t),
    hc.comp (continuous_eval_const _)⟩ 2 (by
      intro x y
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans ((add_le_add (powerMoment_bound a (x t))
        (powerMoment_bound a (y t))).trans (by norm_num)))
  have hf : f ∈ testAlgebra := by
    refine Algebra.subset_adjoin (s := (products : Set (CPath →ᵇ ℝ))) ?_
    refine ⟨{t}, fun _ => [a], fun p => ?_⟩
    change powerMoment a (p t) = _
    simp [timeProduct, word]
  exact ⟨⇑((toContinuousMapStarₐ ℝ) f), ⟨_, StarSubalgebra.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩, ha⟩

/-- Finite Borel measures on continuous state paths are equal if their integrals agree on
every finite product of positive moments evaluated at nonnegative times. -/
public theorem measure_eq_of_timeProduct {μ ν : Measure CPath}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ S l, (∫ p, timeProduct S l p ∂μ) = ∫ p, timeProduct S l p ∂ν) : μ = ν := by
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish separating ?_
  intro f hf
  change f ∈ (Algebra.adjoin ℝ (products : Set (CPath →ᵇ ℝ))).toSubmodule at hf
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, l, hl⟩ := hf
    simp_rw [hl]
    exact h S l
  | zero => simp
  | add f g _ _ ihf ihg =>
    simp only [add_apply, integral_add (f.integrable μ) (g.integrable μ),
      integral_add (f.integrable ν) (g.integrable ν), ihf, ihg]
  | smul c f _ ih => simp only [smul_apply, smul_eq_mul, integral_const_mul, ih]

end Domains.Biology.PopulationGenetics.TwoScaleSelection
