/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.ClosedRepresentativeDefect

/-!
# Additivity of the joint-cycle and representative-obstruction functors

The maps induced on the joint kernel, the B kernel on homology and the
representative obstruction preserve addition. Their inclusion and quotient
characteristics reduce these statements to additivity of the chain and
homology maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Joint-cycle maps preserve addition of mixed-complex morphisms. -/
lemma jointCyclesMap_add {M N : MixedComplex C}
    (f g : M ⟶ N) (n : ℕ) :
    jointCyclesMap (f + g) n = jointCyclesMap f n + jointCyclesMap g n := by
  apply (cancel_mono (kernel.ι (jointCyclesArrow N n))).1
  simp only [Preadditive.add_comp, jointCyclesMap_ι]
  change kernel.ι (jointCyclesArrow M n) ≫
      (f.underlying.f n + g.underlying.f n) =
    kernel.ι (jointCyclesArrow M n) ≫ f.underlying.f n +
      kernel.ι (jointCyclesArrow M n) ≫ g.underlying.f n
  exact Preadditive.comp_add _ _ _ _ _ _

/-- The joint-cycle functor is additive. -/
instance jointCyclesFunctor_additive (n : ℕ) :
    (jointCyclesFunctor C n).Additive where
  map_add f g := jointCyclesMap_add f g n

/-- B-kernel maps on homology preserve addition. -/
lemma homologyBKernelMap_add {M N : MixedComplex C}
    (f g : M ⟶ N) (n : ℕ) :
    homologyBKernelMap (f + g) n =
      homologyBKernelMap f n + homologyBKernelMap g n := by
  apply (cancel_mono (kernel.ι (N.homologyB n))).1
  simp only [Preadditive.add_comp, homologyBKernelMap_ι, add_underlying]
  rw [(HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n).map_add,
    Preadditive.comp_add]

/-- The B-kernel functor on homology is additive. -/
instance homologyBKernelFunctor_additive (n : ℕ) :
    (homologyBKernelFunctor C n).Additive where
  map_add f g := homologyBKernelMap_add f g n

/-- Representative-obstruction maps preserve addition. -/
lemma closedRepresentativeDefectMap_add {M N : MixedComplex C}
    (f g : M ⟶ N) (n : ℕ) :
    closedRepresentativeDefectMap (f + g) n =
      closedRepresentativeDefectMap f n + closedRepresentativeDefectMap g n := by
  apply (cancel_epi (cokernel.π (jointToHomologyBKernel M n))).1
  simp only [Preadditive.comp_add, closedRepresentativeDefectMap_π,
    homologyBKernelMap_add, Preadditive.add_comp]

/-- The representative-obstruction functor is additive. -/
instance closedRepresentativeDefectFunctor_additive (n : ℕ) :
    (closedRepresentativeDefectFunctor C n).Additive where
  map_add f g := closedRepresentativeDefectMap_add f g n

end MixedComplex
