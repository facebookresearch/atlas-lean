/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarProductDefectNaturality
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# The additive functor of signed scalar-product defect sequences

All six native torsion and coinvariant maps assemble into an additive functor on
the original object category. Arbitrary original diagrams may therefore use
ordinary functor composition. Original endomorphism rings act on the entire
signed sequence with their noncommutative multiplication order retained.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] (n m : ℤ)

/-- The signed scalar-product sequence is functorial in the original objects and maps. -/
def scalarProductDefectFunctor : C ⥤ ComposableArrows C 5 where
  obj M := scalarProductDefectSequence M n m
  map u := scalarProductDefectMap n m u
  map_id M := by
    ext i
    fin_cases i <;>
      simp [scalarProductDefectMap, scalarTorsionOriginalMap,
        scalarCoinvariantOriginalMap, kernel.map_id, cokernel.map_id]
  map_comp {M N P} u v := by
    ext i
    fin_cases i
    · apply (cancel_mono (kernel.ι (n • 𝟙 P))).1
      simp only [scalarProductDefectMap, scalarTorsionOriginalMap, Category.assoc,
        kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]
    · apply (cancel_mono (kernel.ι ((n * m) • 𝟙 P))).1
      simp only [scalarProductDefectMap, scalarTorsionOriginalMap, Category.assoc,
        kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]
    · apply (cancel_mono (kernel.ι (m • 𝟙 P))).1
      simp only [scalarProductDefectMap, scalarTorsionOriginalMap, Category.assoc,
        kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]
    · apply (cancel_epi (cokernel.π (n • 𝟙 M))).1
      simp only [scalarProductDefectMap, scalarCoinvariantOriginalMap, Category.assoc,
        cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc]
    · apply (cancel_epi (cokernel.π ((n * m) • 𝟙 M))).1
      simp only [scalarProductDefectMap, scalarCoinvariantOriginalMap, Category.assoc,
        cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc]
    · apply (cancel_epi (cokernel.π (m • 𝟙 M))).1
      simp only [scalarProductDefectMap, scalarCoinvariantOriginalMap, Category.assoc,
        cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc]

/-- The complete signed scalar-product functor is additive on all six components. -/
instance scalarProductDefectFunctor_additive :
    (scalarProductDefectFunctor (C := C) n m).Additive where
  map_add {M N u v} := by
    ext i
    fin_cases i
    · apply (cancel_mono (kernel.ι (n • 𝟙 N))).1
      simp only [scalarProductDefectFunctor, scalarProductDefectMap, scalarTorsionOriginalMap,
        kernel.map, kernel.lift_ι, Preadditive.add_comp, Preadditive.comp_add]
    · apply (cancel_mono (kernel.ι ((n * m) • 𝟙 N))).1
      simp only [scalarProductDefectFunctor, scalarProductDefectMap, scalarTorsionOriginalMap,
        kernel.map, kernel.lift_ι, Preadditive.add_comp, Preadditive.comp_add]
    · apply (cancel_mono (kernel.ι (m • 𝟙 N))).1
      simp only [scalarProductDefectFunctor, scalarProductDefectMap, scalarTorsionOriginalMap,
        kernel.map, kernel.lift_ι, Preadditive.add_comp, Preadditive.comp_add]
    · apply (cancel_epi (cokernel.π (n • 𝟙 M))).1
      simp only [scalarProductDefectFunctor, scalarProductDefectMap, scalarCoinvariantOriginalMap,
        cokernel.map, cokernel.π_desc, Preadditive.add_comp, Preadditive.comp_add]
    · apply (cancel_epi (cokernel.π ((n * m) • 𝟙 M))).1
      simp only [scalarProductDefectFunctor, scalarProductDefectMap, scalarCoinvariantOriginalMap,
        cokernel.map, cokernel.π_desc, Preadditive.add_comp, Preadditive.comp_add]
    · apply (cancel_epi (cokernel.π (m • 𝟙 M))).1
      simp only [scalarProductDefectFunctor, scalarProductDefectMap, scalarCoinvariantOriginalMap,
        cokernel.map, cokernel.π_desc, Preadditive.add_comp, Preadditive.comp_add]

variable (M : C)

/-- Original endomorphisms act as a ring on the entire native signed scalar-product sequence. -/
def scalarProductDefectEndRingHom : End M →+* End (scalarProductDefectSequence M n m) where
  toFun r := End.of ((scalarProductDefectFunctor (C := C) n m).map r.asHom)
  map_one' := by
    apply End.ext
    exact (scalarProductDefectFunctor (C := C) n m).map_id M
  map_mul' r s := by
    apply End.ext
    exact (scalarProductDefectFunctor (C := C) n m).map_comp s.asHom r.asHom
  map_zero' := by
    apply End.ext
    exact (scalarProductDefectFunctor (C := C) n m).map_zero M M
  map_add' r s := by
    apply End.ext
    exact (scalarProductDefectFunctor (C := C) n m).map_add

/-- Every original object's signed scalar-product sequence is exact. -/
theorem scalarProductDefectFunctor_exact :
    ((scalarProductDefectFunctor (C := C) n m).obj M).Exact :=
  scalarProductDefectSequence_exact M n m

end CategoryTheory.ShortComplex
