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
  map_add := fun {M N} {f g : M ⟶ N} => by
    change jointCyclesMap (f + g) n = jointCyclesMap f n + jointCyclesMap g n
    exact jointCyclesMap_add f g n

/-- B-kernel maps on homology preserve addition. -/
lemma homologyBKernelMap_add {M N : MixedComplex C}
    (f g : M ⟶ N) (n : ℕ) :
    homologyBKernelMap (f + g) n =
      homologyBKernelMap f n + homologyBKernelMap g n := by
  apply (cancel_mono (kernel.ι (N.homologyB n))).1
  simp only [Preadditive.add_comp, homologyBKernelMap_ι, add_underlying]
  let H : ChainComplex C ℕ ⥤ C := HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n
  change kernel.ι (M.homologyB n) ≫ H.map (f.underlying + g.underlying) =
    kernel.ι (M.homologyB n) ≫ H.map f.underlying +
      kernel.ι (M.homologyB n) ≫ H.map g.underlying
  have hadd : H.map (f.underlying + g.underlying) =
      H.map f.underlying + H.map g.underlying := H.map_add
  calc
    _ = kernel.ι (M.homologyB n) ≫ (H.map f.underlying + H.map g.underlying) :=
      congrArg (fun h : H.obj M.underlying ⟶ H.obj N.underlying =>
        kernel.ι (M.homologyB n) ≫ h) hadd
    _ = _ := Preadditive.comp_add _ _ _ _ _ _

/-- The B-kernel functor on homology is additive. -/
instance homologyBKernelFunctor_additive (n : ℕ) :
    (homologyBKernelFunctor C n).Additive where
  map_add := fun {M N} {f g : M ⟶ N} => by
    change homologyBKernelMap (f + g) n = homologyBKernelMap f n + homologyBKernelMap g n
    exact homologyBKernelMap_add f g n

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
  map_add := fun {M N} {f g : M ⟶ N} => by
    change closedRepresentativeDefectMap (f + g) n = closedRepresentativeDefectMap f n + closedRepresentativeDefectMap g n
    exact closedRepresentativeDefectMap_add f g n

end MixedComplex
