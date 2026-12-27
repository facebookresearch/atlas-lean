/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-! The mapping cone of a monomorphism is compared with its cokernel. -/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex.mappingCone

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {F G : CochainComplex C ℤ} (φ : F ⟶ G)

/-- The canonical complex sequence of a map and its cokernel. -/
def cokernelSequence : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)

/-- The cone-to-cokernel map of the complex sequence. -/
def toCokernel : mappingCone φ ⟶ cokernel φ := descShortComplex (cokernelSequence φ)

/-- The inclusion of `G` into the cone, followed by the cone-to-cokernel map, is the cokernel
projection. -/
@[reassoc] lemma inr_toCokernel : inr φ ≫ toCokernel φ = cokernel.π φ :=
  inr_descShortComplex (cokernelSequence φ)

/-- In degree `i`, the inclusion of `G` into the cone, followed by the cone-to-cokernel map, is the
cokernel projection. -/
@[reassoc] lemma inr_f_toCokernel_f (i : ℤ) :
    (inr φ).f i ≫ (toCokernel φ).f i = (cokernel.π φ).f i :=
  congrArg (fun f : G ⟶ cokernel φ => f.f i) (inr_toCokernel φ)

/-- On homology, the inclusion of `G` into the cone, followed by the cone-to-cokernel map, induces
the same map as the cokernel projection. -/
@[reassoc] lemma homology_inr_toCokernel (i : ℤ) :
    homologyMap (inr φ) i ≫ homologyMap (toCokernel φ) i = homologyMap (cokernel.π φ) i := by
  rw [← HomologicalComplex.homologyMap_comp, inr_toCokernel]

/-- A monomorphism and its cokernel form a short exact sequence. -/
lemma cokernelSequence_shortExact [Mono φ] : (cokernelSequence φ).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel (cokernelSequence φ) (cokernelIsCokernel φ)
  mono_f := by change Mono φ; infer_instance
  epi_g := by change Epi (cokernel.π φ); infer_instance

/-- The cone-to-cokernel map of a monomorphism is a quasi-isomorphism. -/
lemma toCokernel_quasiIso [Mono φ] : QuasiIso (toCokernel φ) :=
  quasiIso_descShortComplex (S := cokernelSequence φ) (cokernelSequence_shortExact φ)

/-- The cone-to-cokernel map of a monomorphism induces an isomorphism on homology in every
degree. -/
lemma isIso_homologyMap_toCokernel [Mono φ] (i : ℤ) :
    IsIso (homologyMap (toCokernel φ) i) := by
  apply (quasiIsoAt_iff_isIso_homologyMap (toCokernel φ) i).mp
  exact (quasiIso_iff (toCokernel φ)).mp (toCokernel_quasiIso φ) i

/-- Homology of the cone is isomorphic to homology of the cokernel. -/
def homologyToCokernelIso [Mono φ] (i : ℤ) :
    (mappingCone φ).homology i ≅ (cokernel φ).homology i := by
  letI : IsIso (homologyMap (toCokernel φ) i) := isIso_homologyMap_toCokernel φ i
  exact asIso (homologyMap (toCokernel φ) i)

/-- The forward map of `homologyToCokernelIso` is the map induced on homology by the
cone-to-cokernel map. -/
@[simp] lemma homologyToCokernelIso_hom [Mono φ] (i : ℤ) :
    (homologyToCokernelIso φ i).hom = homologyMap (toCokernel φ) i := rfl

end CochainComplex.mappingCone
