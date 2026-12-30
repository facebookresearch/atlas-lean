/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Linear.GeneralizedEigenKernelFunctor
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Data.ZMod.Basic

/-!
# Nonunit and zero-scalar controls for native eigen-kernel transport

The source operator on `(ZMod 6)²` is a Jordan block with eigenvalue three. Its target
is formed from two independent affine parameters. Scaling by two leaves extra target
eigenvectors, so the transport must not be treated as an isomorphism. A second actual
map is the nonzero first projection, with zero scaling and a scalar target operator.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Linear

namespace AffineEigenKernelsZMod6

local notation "R" => ZMod 6
local notation "V" => R × R
local notation "X" => ModuleCat.of R V
local notation "Y" => ModuleCat.of R R

attribute [local instance] ModuleCat.hasKernels_moduleCat

def jordanPart : Module.End R V :=
  (LinearMap.inl R R R).comp (LinearMap.snd R R R)

def sourceLinear : Module.End R V :=
  (3 : R) • LinearMap.id + jordanPart

def targetLinear (c d : R) : Module.End R V :=
  c • sourceLinear + d • LinearMap.id

def sourceEnd : End X := End.of (ModuleCat.ofHom sourceLinear)

def targetEnd (c d : R) : End X := End.of (ModuleCat.ofHom (targetLinear c d))

theorem affine_relation (c d : R) :
    AffineIntertwines (𝟙 X) sourceEnd (targetEnd c d) c d := by
  unfold AffineIntertwines
  apply ModuleCat.hom_ext
  simp [sourceEnd, targetEnd, targetLinear]

def affineKernelMap (c d r : R) (n : ℕ) :
    generalizedEigenKernel sourceEnd r n ⟶ generalizedEigenKernel (targetEnd c d) (c * r + d) n :=
  (affine_relation c d).kernelMap r n

example (c d r : R) (n : ℕ) :
    affineKernelMap c d r n ≫ kernel.ι ((targetEnd c d - (c * r + d) • 1) ^ n).asHom =
      kernel.ι ((sourceEnd - r • 1) ^ n).asHom := by
  simpa [affineKernelMap] using (affine_relation c d).kernelMap_ι r n

example : (2 : R) * 3 = 0 ∧ (3 : R) ≠ 0 := by decide

example : (2 : R) * 3 + 1 = 1 := by decide

example : (sourceLinear - (3 : R) • 1) (0, 1) = (1, 0) := by decide

example : (targetLinear 2 1 - (1 : R) • 1) (0, 1) = (2, 0) := by decide

example : (targetLinear 2 1 - (1 : R) • 1) (0, 1) =
    (2 : R) • ((sourceLinear - (3 : R) • 1) (0, 1)) := by decide

-- Dropping the scaling factor changes an actual value of the shifted operator.
example : (targetLinear 2 1 - (1 : R) • 1) (0, 1) ≠
    (sourceLinear - (3 : R) • 1) (0, 1) := by decide

-- The nonunit target has an eigenvector which is not a source eigenvector.
example : (targetLinear 2 1 - (1 : R) • 1) (0, 3) = 0 := by decide

example : (sourceLinear - (3 : R) • 1) (0, 3) ≠ 0 := by decide

def projection : X ⟶ Y := ModuleCat.ofHom (LinearMap.fst R R R)

def scalarTarget (d : R) : End Y :=
  End.of (ModuleCat.ofHom (d • (LinearMap.id : Module.End R R)))

theorem zero_scale_relation (d : R) :
    AffineIntertwines projection sourceEnd (scalarTarget d) (0 : R) d := by
  unfold AffineIntertwines
  change projection ≫ (d • 𝟙 Y) = (0 : R) • (sourceEnd.asHom ≫ projection) + d • projection
  simp only [zero_smul, zero_add, CategoryTheory.Linear.comp_smul, Category.comp_id]

def zeroScaleKernelMap (d r : R) (n : ℕ) :
    generalizedEigenKernel sourceEnd r n ⟶ generalizedEigenKernel (scalarTarget d) d n := by
  exact (zero_scale_relation d).kernelMap r n ≫
    (kernelIsoOfEq (congrArg (fun s : R => ((scalarTarget d - s • 1) ^ n).asHom)
      (show (0 : R) * r + d = d by simp only [zero_mul, zero_add]))).hom

example : projection (1, 0) = 1 := by decide

example (d : R) (n : ℕ) :
    zeroScaleKernelMap d 3 n ≫ kernel.ι ((scalarTarget d - d • 1) ^ n).asHom =
      kernel.ι ((sourceEnd - (3 : R) • 1) ^ n).asHom ≫ projection := by
  dsimp only [zeroScaleKernelMap]
  rw [Category.assoc, kernelIsoOfEq_hom_comp_ι]
  exact (zero_scale_relation d).kernelMap_ι (3 : R) n

example : (sourceLinear - (3 : R) • 1) (1, 0) = 0 := by decide

example (d : R) : (scalarTarget d - d • 1).asHom = 0 := by
  apply ModuleCat.hom_ext
  simp [scalarTarget]

end AffineEigenKernelsZMod6
