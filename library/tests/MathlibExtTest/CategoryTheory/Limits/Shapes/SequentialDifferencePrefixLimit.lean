/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

import MathlibExt.CategoryTheory.Limits.Shapes.SequentialDifferencePrefixLimit
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Finite difference kernels for a constant integer tower

Each finite solution kernel surjects onto the head. The constant unit sequence
also lifts through the limit cone of all the finite kernels and reads back as
one at the head of the two-coordinate kernel.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace MathlibExtTest.SequentialDifferencePrefixLimit

private abbrev V : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev A : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ := (Functor.const ℕᵒᵖ).obj V

private def constantCone : Cone A where
  pt := V
  π := 𝟙 A

example (r : ℕ) :
    Epi (kernel.ι (sequentialDifferencePrefix A r) ≫ Pi.π (fun j : ℕ => A.obj (op j)) 0) :=
  epi_sequentialDifferencePrefix_kernel_head A (fun j => by
    change Epi (𝟙 V)
    infer_instance) r

example :
    ∃ f : V ⟶ limit A,
      (f ≫ (sequentialDifferencePrefixKernelCone A).π.app (op (2 : ℕ)) ≫
        kernel.ι (sequentialDifferencePrefix A 2) ≫ Pi.π (fun j : ℕ => A.obj (op j)) 0).hom 1 =
          (1 : ℤ) := by
  let a : V ⟶ limit A := limit.lift A constantCone
  have ha : a ≫ limit.π A (op (0 : ℕ)) = 𝟙 V := limit.lift_π constantCone (op (0 : ℕ))
  let c := sequentialDifferencePrefixKernelCone A
  let s : Cone (sequentialDifferencePrefixKernelTower A) :=
    ⟨V, (Functor.const ℕᵒᵖ).map a ≫ c.π⟩
  let hs := sequentialDifferencePrefixKernelConeIsLimit A
  let b : V ⟶ limit A := hs.lift s
  have hb : a = b := hs.uniq s a (fun j => by
    exact (NatTrans.comp_app ((Functor.const ℕᵒᵖ).map a) c.π j).symm)
  let p : limit A ⟶ V :=
    c.π.app (op (2 : ℕ)) ≫ kernel.ι (sequentialDifferencePrefix A 2) ≫
      Pi.π (fun j : ℕ => A.obj (op j)) 0
  have hp : p = limit.π A (op (0 : ℕ)) := sequentialDifferencePrefixKernelCone_head A 2
  have hread : b ≫ p = 𝟙 V :=
    (congrArg (fun f : V ⟶ limit A => f ≫ p) hb.symm).trans
      ((congrArg (fun f : limit A ⟶ V => a ≫ f) hp).trans ha)
  refine ⟨b, ?_⟩
  change (b ≫ p).hom 1 = (1 : ℤ)
  exact congrArg (fun f : V ⟶ V => f.hom (1 : ℤ)) hread

end MathlibExtTest.SequentialDifferencePrefixLimit
