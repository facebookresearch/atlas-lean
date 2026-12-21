/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

/-!
# Continuous Fréchet distance

We use the uniform distance on continuous maps from the closed unit interval. A pair of
endpoint-preserving continuous bijections changes the parameters of the two curves, and the
Fréchet distance is the infimum of the resulting uniform distances. This is the continuous
model, not a distance over walks on a discrete grid.

See S. Har-Peled, *Geometric Approximation Algorithms*, revised online Chapter 33,
§33.1.3 and Definition 33.1.6, p. 630.
-/

namespace Cslib.Algorithms.Lean.Geometry

open unitInterval

/-- A curve reparameterization is a continuous bijection of the unit interval that fixes
both endpoints. -/
public structure CurveReparameterization where
  toContinuousMap : C(I, I)
  bijective : Function.Bijective toContinuousMap
  map_zero : toContinuousMap 0 = 0
  map_one : toContinuousMap 1 = 1

namespace CurveReparameterization

/-- Traverse the curve at its original parameter. -/
public def id : CurveReparameterization where
  toContinuousMap := ContinuousMap.id I
  bijective := Function.bijective_id
  map_zero := rfl
  map_one := rfl

/-- The identity reparameterization leaves every time unchanged. -/
@[simp] public theorem id_apply (t : I) : id.toContinuousMap t = t := by
  simp only [id, ContinuousMap.id_apply]

end CurveReparameterization

variable {E : Type*} [PseudoMetricSpace E]

/-- The leash length of a pair of reparameterizations is the uniform distance of the
resulting curves. On the compact parameter interval this is the largest pointwise distance. -/
public noncomputable def frechetLeashLength (c₁ c₂ : C(I, E))
    (f g : CurveReparameterization) : ℝ :=
  dist (c₁.comp f.toContinuousMap) (c₂.comp g.toContinuousMap)

/-- The leash length bounds all synchronous pointwise distances of the reparameterized curves. -/
public theorem frechetLeashLength_le_iff (c₁ c₂ : C(I, E)) (f g : CurveReparameterization) (r : ℝ) :
    frechetLeashLength c₁ c₂ f g ≤ r ↔
      ∀ t, dist (c₁ (f.toContinuousMap t)) (c₂ (g.toContinuousMap t)) ≤ r := by
  simpa only [frechetLeashLength, ContinuousMap.comp_apply] using
    (ContinuousMap.dist_le_iff_of_nonempty (f := c₁.comp f.toContinuousMap)
      (g := c₂.comp g.toContinuousMap) (C := r))

/-- At some parameter the reparameterized pointwise distance reaches the leash length. -/
public theorem exists_dist_eq_frechetLeashLength (c₁ c₂ : C(I, E)) (f g : CurveReparameterization) :
    ∃ t, dist (c₁ (f.toContinuousMap t)) (c₂ (g.toContinuousMap t)) =
      frechetLeashLength c₁ c₂ f g := by
  have hcont : Continuous
      (fun t => dist (c₁ (f.toContinuousMap t)) (c₂ (g.toContinuousMap t))) :=
    (c₁.continuous.comp f.toContinuousMap.continuous).dist
      (c₂.continuous.comp g.toContinuousMap.continuous)
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  refine ⟨t, le_antisymm ?_ ?_⟩
  · exact (frechetLeashLength_le_iff c₁ c₂ f g _).mp le_rfl t
  · exact (frechetLeashLength_le_iff c₁ c₂ f g _).mpr fun s => ht (Set.mem_univ s)

/-- The continuous Fréchet distance is the infimum of the leash lengths over all pairs of
endpoint-preserving reparameterizations. The set of lengths is nonempty because identity
reparameterizations are allowed, and is bounded below by zero. -/
public noncomputable def continuousFrechetDistance (c₁ c₂ : C(I, E)) : ℝ :=
  sInf (Set.range fun p : CurveReparameterization × CurveReparameterization =>
    frechetLeashLength c₁ c₂ p.1 p.2)

/-- Every admissible pair of reparameterizations gives an upper bound for the distance. -/
public theorem continuousFrechetDistance_le (c₁ c₂ : C(I, E)) (f g : CurveReparameterization) :
    continuousFrechetDistance c₁ c₂ ≤ frechetLeashLength c₁ c₂ f g := by
  unfold continuousFrechetDistance
  refine csInf_le ?_ ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨⟨u, v⟩, rfl⟩
    exact dist_nonneg
  · exact ⟨(f, g), rfl⟩

/-- A common lower bound on the leash length of every admissible pair bounds the distance. -/
public theorem le_continuousFrechetDistance (c₁ c₂ : C(I, E)) (r : ℝ)
    (h : ∀ f g, r ≤ frechetLeashLength c₁ c₂ f g) : r ≤ continuousFrechetDistance c₁ c₂ := by
  unfold continuousFrechetDistance
  refine le_csInf ?_ ?_
  · exact ⟨_, ⟨(CurveReparameterization.id, CurveReparameterization.id), rfl⟩⟩
  · rintro _ ⟨⟨f, g⟩, rfl⟩
    exact h f g

end Cslib.Algorithms.Lean.Geometry
