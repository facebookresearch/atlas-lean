/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparisonMaps
public import MathlibExt.LinearAlgebra.Quotient.FilteredStrictnessFamilies

/-!
# Increasing families of filtered-range comparisons

An increasing target filtration gives a diagram of intersections with the
original range. Compatible increasing source filtrations give a diagram of
native comparison cokernels. Their projections form a natural transformation,
so strictness of the original map at every stage is precisely vanishing of
every object in its cokernel diagram.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM uI

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) {I : Type uI} [Preorder I]
  (F : I → Submodule R M) (G : I → Submodule R N)
  (hF : Monotone F) (hG : Monotone G)
  (h : ∀ i, F i ≤ (G i).comap f)

/-- The intersections of the original range with the increasing target filtration. -/
def filteredRangeDiagram : I ⥤ ModuleCat.{uM} R where
  obj i := ModuleCat.of R (f.range ⊓ G i)
  map {i j} a := ModuleCat.ofHom
    ((f.range ⊓ G i).inclusion (inf_le_inf_left _ (hG a.le)))
  map_id i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  map_comp a b := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

/-- The native cokernels of the original filtered-range comparisons at every stage. -/
def filteredRangeCokernelDiagram : I ⥤ ModuleCat.{uM} R where
  obj i := f.filteredRangeCokernel (F i) (G i) (h i)
  map {i j} a := (f.refinementSquare (hF a.le) (hG a.le)).filteredRangeCokernelMap
    (h i) (h j)
  map_id i := by
    change (f.refinementSquare (hF (le_refl i)) (hG (le_refl i))).filteredRangeCokernelMap
      (h i) (h i) = 𝟙 _
    have hs : f.refinementSquare (hF (le_refl i)) (hG (le_refl i)) =
        StrictnessSquare.identity f (F i) (G i) := by
      apply StrictnessSquare.ext <;> rfl
    rw [hs, StrictnessSquare.filteredRangeCokernelMap_identity]
  map_comp {i j k} a b := by
    change (f.refinementSquare (hF (a.le.trans b.le))
        (hG (a.le.trans b.le))).filteredRangeCokernelMap (h i) (h k) =
      (f.refinementSquare (hF a.le) (hG a.le)).filteredRangeCokernelMap (h i) (h j) ≫
        (f.refinementSquare (hF b.le) (hG b.le)).filteredRangeCokernelMap (h j) (h k)
    have hs : f.refinementSquare (hF (a.le.trans b.le)) (hG (a.le.trans b.le)) =
        (f.refinementSquare (hF a.le) (hG a.le)).comp
          (f.refinementSquare (hF b.le) (hG b.le)) := by
      apply StrictnessSquare.ext <;> rfl
    rw [hs, StrictnessSquare.filteredRangeCokernelMap_comp]

/-- The original filtered-range projections form a natural transformation. -/
def filteredRangeProjectionNatTrans : f.filteredRangeDiagram G hG ⟶
    f.filteredRangeCokernelDiagram F G hF hG h where
  app i := cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison (F i) (G i) (h i)))
  naturality {i j} a := by
    have he := (f.refinementSquare (hF a.le) (hG a.le)).filteredRangeCokernelMap_π
      (h i) (h j)
    exact he.symm

/-- Every component of the original projection transformation is an epimorphism. -/
instance filteredRangeProjectionNatTrans_app_epi (i : I) :
    Epi ((f.filteredRangeProjectionNatTrans F G hF hG h).app i) := by
  dsimp [filteredRangeProjectionNatTrans]
  infer_instance

/-- Strictness at every index is vanishing of every actual comparison-cokernel object. -/
theorem all_strict_iff_filteredRangeCokernelDiagram_isZero :
    (∀ i, f.IsStrictAt (F i) (G i)) ↔
      ∀ i, IsZero ((f.filteredRangeCokernelDiagram F G hF hG h).obj i) := by
  constructor
  · intro hs i
    exact (f.filteredRangeCokernel_isZero_iff (F i) (G i) (h i)).mpr (hs i)
  · intro hs i
    exact (f.filteredRangeCokernel_isZero_iff (F i) (G i) (h i)).mp (hs i)

end LinearMap
