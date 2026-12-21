/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.GateauxDeriv

open Filter Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {U : TopologicalSpace.Opens X} (x : U)

-- For a restriction, the two-sided difference quotients can use the original function.
example (g : X → Y) (D : X →ₗ[ℝ] Y) :
    HasGateauxDerivAt (fun y : U => g y) D x ↔
      ∀ h : X, Tendsto (fun t : ℝ => t⁻¹ • (g (x.val + t • h) - g x)) (𝓝[≠] 0) (𝓝 (D h)) := by
  have he : Function.extend Subtype.val (fun y : U => g y) 0 =ᶠ[𝓝 x.val] g := by
    filter_upwards [U.isOpen.mem_nhds x.property] with y hy
    exact Subtype.val_injective.extend_apply (fun z : U => g z) 0 (⟨y, hy⟩ : U)
  refine forall_congr' fun h => ?_
  rw [← hasLineDerivAt_iff_tendsto_slope_zero]
  exact ⟨fun hd => hd.congr_of_eventuallyEq he.symm, fun hd => hd.congr_of_eventuallyEq he⟩

-- The inclusion of any open set has the identity derivative.
example : HasGateauxDerivAt (Subtype.val : U → X) LinearMap.id x := by
  intro h
  apply ((hasFDerivAt_id (𝕜 := ℝ) x.val).hasLineDerivAt h).congr_of_eventuallyEq
  filter_upwards [U.isOpen.mem_nhds x.property] with y hy
  exact Subtype.val_injective.extend_apply (Subtype.val : U → X) 0 (⟨y, hy⟩ : U)

-- All directions, not just a single line, determine the linear map.
example {f : U → Y} {D E : X →ₗ[ℝ] Y} (hD : HasGateauxDerivAt f D x)
    (hE : HasGateauxDerivAt f E x) : D = E :=
  LinearMap.ext fun h => (hD h).unique (hE h)
