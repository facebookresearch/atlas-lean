/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGRelativeConeClassOperators

/-!
# Tests for homogeneous cone matrices
-/

open CategoryTheory CochainComplex CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGRelativeConeClassOperators

universe u
variable {k : Type u} [Field k] {C : DGCat k} {M N V : RightModule k C} {f : M ⟶ N}
  (Q : ModuleConeModel f)

-- In degree zero a nullhomotopy gives the two prescribed lift components.
example (a : DGHom k 1 V M) (h : DGHom k 0 V N)
    (ha : dgDifferential k 1 a = 0)
    (hh : dgDifferential k 0 h = -dgComp k a (moduleCycle f) (add_zero _)) :
    ∃ l : DGHom k 0 V Q.module, dgDifferential k 0 l = 0 ∧
      ∀ (x : Cᵒᵖ) (r : ℤ),
        (DGFunctor.dgApp k 0 x l : Cochain _ _ 0).v r r (add_zero _) ≫ (Q.valueIso x).hom.f r =
          (DGFunctor.dgApp k 1 x a : Cochain _ _ 1).v r (r + 1) rfl ≫
            (mappingCone.inl (moduleComponent f x)).v (r + 1) r (by omega) +
          (DGFunctor.dgApp k 0 x h : Cochain _ _ 0).v r r (add_zero _) ≫
            (mappingCone.inr (moduleComponent f x)).f r := by
  obtain ⟨l, hl, e⟩ := exists_lift Q (by decide) a h ha hh
  exact ⟨l, hl, fun x r => e x r r (add_zero _)⟩

open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels

variable {A B : DGCat k} {S : NegativeTraceSystem k} {g : A ⟶ B}
  {DA : CYCategoryData S A} {DB : CYCategoryData S B}

-- With an odd primitive the shifted dual-counit block is its negative.
example (F : RelativeCYContext S g DA DB) (D : ModuleConeModel F.dualCounit.map)
    (b : DGHom k 2 F.dualPush.replacement.module DB.bar.module)
    (h : DGHom k 1 DB.inverse.replacement.module DB.bar.module)
    (hb : dgDifferential k 2 b = 0)
    (hh : dgDifferential k 1 h = -dgComp k (moduleCycle F.dualCounit.map) b (zero_add _)) :
    ∃ l : DGHom k 2 D.module DB.bar.module, dgDifferential k 2 l = 0 ∧
      ∀ (x : (enveloping B B)ᵒᵖ) (r : ℤ),
        (DGFunctor.dgApp k 2 x l : Cochain _ _ 2).v r (r + 2) rfl =
          (D.valueIso x).hom.f r ≫
            ((mappingCone.fst (moduleComponent F.dualCounit.map x)).val.v r (r + 1) rfl ≫
              (-(DGFunctor.dgApp k 1 x h : Cochain _ _ 1).v (r + 1) (r + 2) (by omega)) +
            (mappingCone.snd (moduleComponent F.dualCounit.map x)).v r r (add_zero _) ≫
              (DGFunctor.dgApp k 2 x b : Cochain _ _ 2).v r (r + 2) rfl) := by
  obtain ⟨l, hl, e⟩ := exists_desc F D (by decide) b h hb hh
  refine ⟨l, hl, fun x r => ?_⟩
  simpa only [Int.negOnePow_one, Units.neg_smul, one_smul] using e x r (r + 2) rfl
