/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSubsheafDegree
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.StableBundleEndomorphisms

@[expose] public noncomputable section

/-!
# The pullback comparison for kernels of epimorphisms
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

-- The pullback of the kernel of a morphism maps to the kernel of the pulled-back morphism.
def pullbackKernelMap {X Y : Scheme.{u}} (q : Y ⟶ X) {P Q : X.Modules} (φ : P ⟶ Q) :
    (Scheme.Modules.pullback q).obj (kernel φ) ⟶ kernel ((Scheme.Modules.pullback q).map φ) :=
  kernel.lift _ ((Scheme.Modules.pullback q).map (kernel.ι φ)) (by
    rw [← Functor.map_comp, kernel.condition, Functor.map_zero])

-- Pullback preserves cokernels, so the pullback of the kernel of an epimorphism maps onto the
-- kernel of the pulled-back morphism.
theorem epi_pullbackKernelMap {X Y : Scheme.{u}} (q : Y ⟶ X) {P Q : X.Modules} (φ : P ⟶ Q)
    [Epi φ] : Epi (pullbackKernelMap q φ) := by
  let S : ShortComplex X.Modules := .mk (kernel.ι φ) φ (kernel.condition φ)
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  have hS' : (S.map (Scheme.Modules.pullback q)).Exact :=
    hS.map_of_epi_of_preservesCokernel _ (inferInstanceAs (Epi φ)) inferInstance
  exact (ShortComplex.exact_iff_epi_kernel_lift _).mp hS'

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
