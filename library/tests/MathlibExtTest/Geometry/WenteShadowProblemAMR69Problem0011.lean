/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.Connected
import MathlibExt.Geometry.WenteShadowProblemAMR69Problem0011

/-!
# Path-connected shadows

Replacing connectedness by path connectedness also gives a false implication.
-/

open scoped ContDiff Manifold
open MathlibExt.Geometry.WenteShadowProblemAMR69Problem0011Wanted

namespace MathlibExtTest.Geometry.WenteShadowProblemAMR69Problem0011

example :
    ¬ ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
      [CompactSpace M] [ConnectedSpace M]
      (f n : M → EuclideanSpace ℝ (Fin 3)),
      ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f →
      (∀ p, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f p)) →
      Continuous n → (∀ p, ‖n p‖ = 1) →
      (∀ p v, inner ℝ (n p) (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f p v) = 0) →
      (∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → IsPathConnected {p | 0 < inner ℝ (n p) u}) →
      IsConvexEmbedding f := by
  intro h
  apply connectedShadowsImplyConvex_refuted
  intro M _ _ _ _ _ _ f n hf hi hn hnorm hperp hshadows
  apply h M f n hf hi hn hnorm hperp
  intro u hu
  let instLocallyPathConnected : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have hopen : IsOpen {p | 0 < inner ℝ (n p) u} :=
    isOpen_lt continuous_const (hn.inner continuous_const)
  exact hopen.isConnected_iff_isPathConnected.mp (hshadows u hu)

end MathlibExtTest.Geometry.WenteShadowProblemAMR69Problem0011
