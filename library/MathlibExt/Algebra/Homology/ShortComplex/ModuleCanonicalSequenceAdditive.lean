/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ModuleRangeComparisonSequences
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Comma

/-!
# Additivity of the actual canonical module sequence functors

For arbitrary Ring R, the original range map of a module-arrow square is
additive. Native kernel and cokernel characteristics then give additivity of
the existing kernel/range and range/cokernel sequence functors. These proofs
supply the missing prerequisites for their application to arbitrary-shape
complexes, without constructing new sequence or image functors.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v

variable {R : Type uR} [Ring R]

/-- **The original module range map preserves addition of actual arrow squares.**
For α,β:f→g in Arrow(ModuleCat R), moduleRangeMap(α+β)=moduleRangeMap α+
moduleRangeMap β. Postcomposition by the native range subtype is cancellable;
the subtype characteristic exposes the sum of the original right maps.
The ring is arbitrary and no commutative scalar action is used.

Source: derived here.
-/
theorem moduleRangeMap_add {f g : Arrow (ModuleCat.{v} R)} (α β : f ⟶ g) :
    moduleRangeMap (α + β) = moduleRangeMap α + moduleRangeMap β := by
  apply (cancel_mono (ModuleCat.ofHom g.hom.hom.range.subtype)).mp
  simp only [moduleRangeMap_subtype, Preadditive.add_comp,
    Preadditive.comp_add, Arrow.Hom.add_right]

/-- **The existing range-restriction arrow functor is additive.**
For arbitrary Ring R, moduleRangeRestrictArrowFunctor maps α+β to the sum
of its original arrow maps. The left component is the actual original left
map, and the right component follows moduleRangeMap_add.

Source: derived here.
-/
instance moduleRangeRestrictArrowFunctor_additive :
    (moduleRangeRestrictArrowFunctor .{uR, v} (R := R)).Additive where
  map_add {f g α β} := by
    apply Arrow.hom_ext
    · rfl
    · exact moduleRangeMap_add α β

/-- **The existing range-subtype arrow functor is additive.**
For arbitrary Ring R, moduleRangeSubtypeArrowFunctor preserves sums of
actual arrow squares. Its left component is the original additive range map,
and its right component is the sum of the original right maps.

Source: derived here.
-/
instance moduleRangeSubtypeArrowFunctor_additive :
    (moduleRangeSubtypeArrowFunctor .{uR, v} (R := R)).Additive where
  map_add {f g α β} := by
    apply Arrow.hom_ext
    · exact moduleRangeMap_add α β
    · rfl

end CategoryTheory.ShortComplex

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **The original canonical kernel-sequence functor is additive.**
For abelian C and α,β:f→g in Arrow C, the first component is the native
kernel map. Postcomposition by kernel.ι g cancels and exposes α.left+β.left.
The remaining two components are the original sums of arrow components.
This earns additivity of the existing kernelSequenceFunctor.

Source: derived here.
-/
instance kernelSequenceFunctor_additive : (kernelSequenceFunctor (C := C)).Additive where
  map_add {f g α β} := by
    apply ShortComplex.hom_ext
    · apply kernel.hom_ext
      simp only [kernelSequenceFunctor, kernelSequenceMap, kernel.map,
        kernel.lift_ι, ShortComplex.add_τ₁, Preadditive.add_comp,
        Preadditive.comp_add, Arrow.Hom.add_left]
    · rfl
    · rfl

/-- **The original canonical cokernel-sequence functor is additive.**
For abelian C and α,β:f→g, native cokernel.π cancellation proves the third
component sum using cokernel.map. The first and second components remain
the original sums of α.left and α.right. No replacement cokernel model appears.

Source: derived here.
-/
instance cokernelSequenceFunctor_additive : (cokernelSequenceFunctor (C := C)).Additive where
  map_add {f g α β} := by
    apply ShortComplex.hom_ext
    · rfl
    · rfl
    · apply cokernel.hom_ext
      simp only [cokernelSequenceFunctor, cokernelSequenceMap, cokernel.map,
        cokernel.π_desc, ShortComplex.add_τ₃, Preadditive.add_comp,
        Preadditive.comp_add, Arrow.Hom.add_right]

end CategoryTheory.ShortComplex

namespace CategoryTheory.ShortComplex

universe uR v

variable {R : Type uR} [Ring R]

/-- **The original module kernel/range sequence functor is additive.**
For arbitrary Ring R, the existing functor is the composition of the actual
range-restriction arrow functor and canonical kernelSequenceFunctor. Their
earned additivity gives additivity of the original moduleKernelRangeSequenceFunctor.

Source: derived here.
-/
instance moduleKernelRangeSequenceFunctor_additive :
    (moduleKernelRangeSequenceFunctor .{uR, v} (R := R)).Additive :=
  inferInstanceAs ((moduleRangeRestrictArrowFunctor .{uR, v} (R := R)) ⋙
    kernelSequenceFunctor).Additive

/-- **The original module range/cokernel sequence functor is additive.**
For arbitrary Ring R, the existing functor composes the additive original
range-subtype arrow functor with the native canonical cokernel-sequence functor.
The resulting additivity applies to the same original sequence values.

Source: derived here.
-/
instance moduleRangeCokernelSequenceFunctor_additive :
    (moduleRangeCokernelSequenceFunctor .{uR, v} (R := R)).Additive :=
  inferInstanceAs ((moduleRangeSubtypeArrowFunctor .{uR, v} (R := R)) ⋙
    cokernelSequenceFunctor).Additive

end CategoryTheory.ShortComplex
