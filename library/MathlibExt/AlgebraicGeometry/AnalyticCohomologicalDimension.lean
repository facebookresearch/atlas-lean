/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticRealization
public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.CompactVanishing

import Mathlib.Analysis.Complex.Basic

/-!
# Cohomological dimension of compact complex points

On compact Hausdorff complex points of dimension `d`, no analytic module has cohomology of degree
larger than `2 * d + 1`.
-/

public section

universe w

namespace MathlibExt.AlgebraicGeometry.AnalyticCohomologicalDimension

open CategoryTheory TopologicalSpace Set
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.Algebra.Category.ModuleCat.OpenCohomology

variable {X : ComplexScheme} {d : ℕ} [AnalyticManifold X d]

/-- The real coordinates of a point in the preferred chart at another point. -/
private noncomputable def coord (x : space X) (k : Fin (d * 2)) (p : space X) : ℝ :=
  if (finProdFinEquiv.symm k).2 = 0 then
    (chartAt (CoordinateSpace d) x p (finProdFinEquiv.symm k).1).re
  else (chartAt (CoordinateSpace d) x p (finProdFinEquiv.symm k).1).im

private theorem continuousOn_coord (x : space X) (k : Fin (d * 2)) :
    ContinuousOn (coord (d := d) x k) (chartAt (CoordinateSpace d) x).source := by
  have h₁ : ContinuousOn (fun p ↦ chartAt (CoordinateSpace d) x p (finProdFinEquiv.symm k).1)
      (chartAt (CoordinateSpace d) x).source :=
    (EuclideanSpace.proj (𝕜 := ℂ) (finProdFinEquiv.symm k).1).continuous.comp_continuousOn
      (chartAt (CoordinateSpace d) x).continuousOn
  unfold coord
  split
  · exact Complex.continuous_re.comp_continuousOn h₁
  · exact Complex.continuous_im.comp_continuousOn h₁

private theorem eq_of_coord_eq {x p p' : space X}
    (hp : p ∈ (chartAt (CoordinateSpace d) x).source)
    (hp' : p' ∈ (chartAt (CoordinateSpace d) x).source)
    (h : ∀ k, coord (d := d) x k p = coord x k p') : p = p' := by
  refine (chartAt (CoordinateSpace d) x).injOn hp hp' ?_
  ext i
  have h₁ := h (finProdFinEquiv (i, 0))
  have h₂ := h (finProdFinEquiv (i, 1))
  simp only [coord, Equiv.symm_apply_apply] at h₁ h₂
  exact Complex.ext h₁ h₂

variable [T2Space (space X)] [HasExt.{w} (AnalyticModules X d)]

/-- In degrees above the real dimension, cohomology vanishes near any compact subset of the domain
of a chart. -/
theorem acyclicNear_of_subset_source {K : Set (space X)} (hK : IsCompact K) (x : space X)
    (hKx : K ⊆ (chartAt (CoordinateSpace d) x).source) (M : AnalyticModules X d) (q : ℕ)
    (hq : d * 2 ≤ q) : AcyclicNear K M (q + 1) :=
  acyclicNear_of_injective_coordinates (d * 2) hK (coord (d := d) x)
    (fun k ↦ (continuousOn_coord x k).mono hKx)
    (fun _ hp _ hp' h ↦ eq_of_coord_eq (hKx hp) (hKx hp') h) M q hq

private theorem acyclicNear_biUnion (K : space X → Set (space X)) (hK : ∀ x, IsCompact (K x))
    (hKs : ∀ x, K x ⊆ (chartAt (CoordinateSpace d) x).source) (M : AnalyticModules X d) (q : ℕ)
    (hq : d * 2 + 1 ≤ q) (t : Finset (space X)) : AcyclicNear (⋃ x ∈ t, K x) M (q + 1) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine acyclicNear_of_subsingleton ?_ M q
    simp
  | insert a t ha ih =>
    obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by lia⟩
    have ht : IsCompact (⋃ x ∈ t, K x) := t.isCompact_biUnion fun x _ ↦ hK x
    rw [Finset.set_biUnion_insert]
    refine acyclicNear_iff.2 fun U hU ξ ↦ ?_
    have h₁ := acyclicNear_iff.1 (acyclicNear_of_subset_source (hK a) a (hKs a) M (q + 1) (by lia))
      U (subset_union_left.trans hU) ξ
    have h₂ := acyclicNear_iff.1 ih U (subset_union_right.trans hU) ξ
    exact h₁.union h₂ (AcyclicNear.splitsNear (hK a) ht
      (acyclicNear_of_subset_source ((hK a).inter ht) a (inter_subset_left.trans (hKs a)) M q
        (by lia)))

/-- On compact complex points, the cohomology of every analytic module vanishes in degrees larger
than the real dimension plus one. -/
theorem coh_eq_zero [CompactSpace (space X)] (M : AnalyticModules X d) (q : ℕ)
    (hq : d * 2 + 1 ≤ q) (ξ : Coh ⊤ M (q + 1)) : ξ = 0 := by
  have h₁ (x : space X) :
      ∃ K ∈ nhds x, IsCompact K ∧ K ⊆ (chartAt (CoordinateSpace d) x).source := by
    obtain ⟨K, hK, hKs, hKc⟩ := LocallyCompactSpace.local_compact_nhds x _
      ((chartAt (CoordinateSpace d) x).open_source.mem_nhds (mem_chart_source _ x))
    exact ⟨K, hK, hKc, hKs⟩
  choose K hKn hKc hKs using h₁
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K fun x _ ↦ hKn x
  obtain ⟨V, hV, hVU, h⟩ := vanishesNear_iff.1 (acyclicNear_iff.1
    (acyclicNear_biUnion K hKc hKs M q hq t) ⊤ (fun _ _ ↦ trivial) ξ)
  obtain rfl : V = ⊤ := top_unique fun p _ ↦ hV (ht trivial)
  rwa [restrict_refl] at h

end MathlibExt.AlgebraicGeometry.AnalyticCohomologicalDimension
