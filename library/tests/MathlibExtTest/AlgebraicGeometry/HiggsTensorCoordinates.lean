/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HiggsTensorCoordinates

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.HiggsPresentationFrames

open CategoryTheory TopologicalSpace Opposite
open KahlerClassGeometry SmoothHarmonicBundleGeometry
open HarmonicHorizontalSheaves HarmonicReconstructionInterfaces HarmonicHolomorphicModuleModels
open HarmonicHolomorphicFrameModels HolomorphicCotangentModuleModels HolomorphicSheafHiggsModels
open HiggsSmoothRealizationModels HolomorphicSmoothScalarModels
open HarmonicHolomorphicSectionKernels HolomorphicCoefficientSheaves ManifoldDifferentialForms
open scoped Manifold ContDiff Matrix

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]

open scoped TensorProduct

variable [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

namespace Frames

variable {r : ℕ} {E : HolomorphicModules (n := n) (M := M)} (F : Frames E r)
  (G : HolomorphicModules (n := n) (M := M)) (i : Fin F.count) {U V : Opens M}

variable [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]

example (a : U ≤ F.domain i) (s : E.val.obj (op U)) (p : ℕ)
    (t : holomorphicFormModule (n := n) (M := M) U p) (k : Fin r) :
    F.tensorCoords (holomorphicOmega p) i a
      (holomorphicTensorSection E (holomorphicOmega p) U s t) k =
        scaleHolomorphicForm (n := n) (M := M) ((F.frame i).coordinates U a s k) t :=
  F.tensor_pure (holomorphicOmega p) i a s t k

example (a : U ≤ F.domain i) (h : V ≤ U)
    (z : (holomorphicTensor E (holomorphicOmega (n := n) (M := M) 1)).val.obj (op U))
    (x : V) (u : Coordinates n) (k : Fin r) :
    ((F.tensorCoords (holomorphicOmega 1) i (h.trans a)
      (res (holomorphicTensor E (holomorphicOmega 1)) h z) k).val x) ![u] =
    ((F.tensorCoords (holomorphicOmega 1) i a z k).val ⟨x.val, h x.property⟩) ![u] := by
  rw [tensor_res]
  rfl

end Frames

end MathlibExt.AlgebraicGeometry.HiggsPresentationFrames
