/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

/-!
# Electrostatic shielding in a conductor

Let the cavity be a nonempty bounded open set, and let the potential be continuous on its closure
and harmonic in the cavity. By the weak maximum principle it attains its maximum and its minimum
on the boundary. If it is constant there, it is constant throughout the open cavity, even if
there is more than one component, and the electric field vanishes.

## References

* [R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
  Volume II (Section 5-10)][feynman2010lecturesII].
-/

open InnerProductSpace Set Filter Topology
open MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

namespace WantedExt.Physics

/-- Let `U ⊆ ℝ³`, with the Euclidean structure, be a nonempty bounded open set (the cavity), and let
`φ` be continuous on the closure of `U` and harmonic on `U` (`HarmonicOnNhd φ U`, so there is no
charge in the cavity). If `φ = V` is constant on the boundary `frontier U` (the inner surface of a
conductor in electrostatic equilibrium is an equipotential), then `φ = V` on the whole closure of
`U`, and the field `E = -∇φ`, with `∇φ = gradient φ`, vanishes on `U`.

No connectedness of `U` and no regularity of its boundary is needed; the conductor's outer surface
and any external charges enter only through the constant `V`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 5-10. -/
public theorem electricField_vanishes_in_emptyCavity (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hU : IsOpen U) (hne : U.Nonempty) (hb : Bornology.IsBounded U)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hc : ContinuousOn φ (closure U))
    (hφ : HarmonicOnNhd φ U) (V : ℝ) (hV : ∀ x ∈ frontier U, φ x = V) :
    (∀ x ∈ closure U, φ x = V) ∧ ∀ x ∈ U, -gradient φ x = 0 := by
  obtain ⟨y, hy, hmax⟩ := exists_mem_frontier_isMaxOn_of_harmonicOnNhd hU hb hne hc hφ
  obtain ⟨z, hz, hmin⟩ := exists_mem_frontier_isMinOn_of_harmonicOnNhd hU hb hne hc hφ
  have he x (hx : x ∈ closure U) : φ x = V :=
    le_antisymm ((hmax hx).trans (hV y hy).le) ((hV z hz).ge.trans (hmin hx))
  refine ⟨he, fun x hx => ?_⟩
  have h : φ =ᶠ[𝓝 x] Function.const _ V :=
    (eventually_mem_set.mpr (hU.mem_nhds hx)).mono fun y hy => he y (subset_closure hy)
  rw [h.gradient_eq, gradient_const, neg_zero]

end WantedExt.Physics
