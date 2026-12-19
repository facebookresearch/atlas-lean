/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Batteries.Tactic.Lint
import MathlibExt.CategoryTheory.DGBimoduleEnvelopingModule
import MathlibExt.CategoryTheory.DGAlgebraCategoryModels

/-!
# The enveloping action on a graded endomorphism algebra

Use the diagonal bimodule of the one-object DG category of endomorphisms of the complex
with one copy of `ℚ` in every degree and zero differential. The degree-one shift acts on both
sides. Its tensor square acts with opposite signs on the identity and on the shift itself.
-/

open CategoryTheory Opposite CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open WantedExt.AlgebraicGeometry.DGBimoduleEnvelopingModelsWanted

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev K : Cochains ℚ where
  X _ := ModuleCat.of ℚ ℚ
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private abbrev E : DGCat ℚ := algebraCategory (endomorphismAlgebra (k := ℚ) K)
private abbrev pt : E := PUnit.unit
private abbrev shift (n : ℤ) : Cochain K K n := Cochain.mk fun _ _ _ ↦ 𝟙 _
private abbrev step (n : ℤ) : DGHom ℚ n pt pt := shift n
private abbrev model := dg_bimodule_enveloping_module ℚ E E (diagonal E)
private abbrev F := model.module.toEnrichedFunctor
private abbrev atPoint := moduleIndex E E pt (op pt)

private theorem step_comp (p q r : ℤ) (h : p + q = r) :
    dgComp ℚ (step p) (step q) h = (p * q).negOnePow • step r := by
  calc
    _ = multiplyHomogeneous (endomorphismAlgebra (k := ℚ) K) (shift p) (shift q) h := by
      rw [← dgCompMap_tmul, dgCompMap_def]
      rfl
    _ = dgComp ℚ (C := Cochains ℚ) (shift p) (shift q) h := endomorphism_multiply K _ _ h
    _ = _ := by
      rw [dgComp_linearHomComplex]
      apply congrArg (fun f : Cochain K K r ↦ (p * q).negOnePow • f)
      refine Cochain.ext _ _ fun i j hij ↦ ?_
      rw [Cochain.comp_v _ _ h i (i + p) j rfl (by omega)]
      simp [shift]

private def squareAction : Cochain (dgHomComplex ℚ pt pt) (dgHomComplex ℚ pt pt) 2 :=
  cast (congrArg (fun T : Cochains ℚ ↦ DGHom ℚ 2 T T) (model.value_eq pt (op pt)))
    (F.dgMap 2 (X := atPoint) (Y := atPoint)
      (tensorArrow (C := E) (D := E) (x := pt) (x' := pt) (y := op pt) (y' := op pt)
        (step 1) (step 1) rfl))

private theorem squareAction_eq : squareAction =
    dgComp ℚ (dgPostcomp ℚ (op pt) 1 (step 1)) (dgPrecomp ℚ pt 1 (step 1)) rfl := by
  apply eq_of_heq
  refine (cast_heq _ _).trans ((model.action_eq pt pt (op pt) (op pt) 1 1 2
    (step 1) (step 1) rfl).trans ?_)
  apply heq_of_eq
  change dgComp ℚ (DGFunctor.dgApp ℚ 1 (op pt) ((dgYoneda ℚ).dgMap 1 (step 1)))
    ((dgRepresentable ℚ pt).dgMap 1 (X := op pt) (Y := op pt) (step 1)) rfl = _
  rw [dgYoneda_dgMap]
  erw [dgApp_dgPostcompHom ℚ (step 1) (op pt), dgRepresentable_dgMap ℚ pt (step 1)]

private theorem squareAction_apply (n : ℤ) :
    (squareAction.v n (n + 2) rfl).hom (step n) =
      -dgComp ℚ (step 1) ((n * 1).negOnePow • dgComp ℚ (step n) (step 1) rfl)
        (by omega : 1 + (n + 1) = n + 2) := by
  rw [squareAction_eq, dgComp_v ℚ _ _ rfl n (n + 1) (n + 2) rfl (by omega)]
  simp only [one_mul, Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one,
    neg_one_zsmul, ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [dgPostcomp_v ℚ pt (step 1) n (n + 1) rfl (step n), dgPrecomp_v]
  rfl

example : (squareAction.v 0 2 rfl).hom (step 0) = step 2 := by
  refine (squareAction_apply 0).trans ?_
  norm_num [dgComp_units_smul, step_comp, Units.smul_def]
  rfl

example : (squareAction.v 1 3 rfl).hom (step 1) = -step 3 := by
  refine (squareAction_apply 1).trans ?_
  have h₂ : (2 : ℤ).negOnePow = 1 := Int.negOnePow_even _ ⟨1, rfl⟩
  norm_num [dgComp_units_smul, step_comp, Units.smul_def, h₂]
  rfl

example : step 3 ≠ -step 3 := by
  intro h
  change shift 3 = -shift 3 at h
  have e := congrArg (fun f : Cochain K K 3 ↦ (f.v 0 3 rfl).hom (1 : ℚ)) h
  norm_num [Cochain.neg_v, shift] at e

#lint only unusedArguments in MathlibExt.CategoryTheory.DGBimoduleEnvelopingModule
#print axioms dg_bimodule_enveloping_module
