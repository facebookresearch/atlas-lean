/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
import MathlibExt.RingTheory.Kaehler.DeRhamDifferential

/-!
# Maps of simplicial de Rham models

For any map of simplicial commutative `k`-algebras, the induced maps between two
chosen de Rham models preserve the generators and commute with the differentials.
-/

noncomputable section

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open KaehlerDifferential.DeRham

universe u

namespace MathlibExt.AlgebraicGeometry.SimplicialDeRhamMap

variable {k : Type u} [CommRing k] {A B : SAlg k}
    (M : SimplicialDRModel A) (N : SimplicialDRModel B) (f : A ⟶ B)

private def gen (p : ℕ) (n : SimplexCategoryᵒᵖ) (b : Fin (p + 1) → A.obj n) :
    (M.forms p).obj n :=
  (M.termIso p n).inv (formGenerator A p n b)

private lemma forms_ext {p : ℕ} {n : SimplexCategoryᵒᵖ} {X : ModuleCat.{u} k}
    {g h : (M.forms p).obj n ⟶ X} (e : ∀ b, g (gen M p n b) = h (gen M p n b)) : g = h := by
  apply (cancel_epi (M.termIso p n).inv).mp
  apply ModuleCat.hom_ext
  apply LinearMap.toAddMonoidHom_injective
  apply additive_ext_differentialForms k (A.obj n) p
  intro a v
  simpa only [gen, formGenerator, Fin.cons_zero, Fin.cons_succ] using! e (Fin.cons a v)

private lemma map_gen (p : ℕ) {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m)
    (b : Fin (p + 1) → A.obj n) :
    (M.forms p).map g (gen M p n b) = gen M p m (fun i ↦ A.map g (b i)) := by
  apply (M.termIso p m).toLinearEquiv.injective
  exact (M.map_generator p n m g b).trans ((M.termIso p m).toLinearEquiv.apply_symm_apply _).symm

private lemma differential_gen (p : ℕ) (n : SimplexCategoryᵒᵖ) (b : Fin (p + 1) → A.obj n) :
    (M.differential p).app n (gen M p n b) = gen M (p + 1) n (Fin.cons 1 b) := by
  apply (M.termIso (p + 1) n).toLinearEquiv.injective
  change ((M.differential p).app n ≫ (M.termIso (p + 1) n).hom) (gen M p n b) =
    (M.termIso (p + 1) n).hom (gen M (p + 1) n (Fin.cons 1 b))
  rw [M.differential_eq, ModuleCat.comp_apply, gen, gen, Iso.inv_hom_id_apply,
    Iso.inv_hom_id_apply]
  simp only [formGenerator, Fin.cons_zero, Fin.cons_succ, one_smul]
  exact MathlibExt.DeRhamSource.KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := k) p b

private def component (p : ℕ) (n : SimplexCategoryᵒᵖ) :
    {g : (M.forms p).obj n ⟶ (N.forms p).obj n //
      ∀ b, g (gen M p n b) = gen N p n (fun i ↦ f.app n (b i))} := by
  letI : Algebra (A.obj n) (B.obj n) := (f.app n).hom.toAlgebra
  letI : IsScalarTower k (A.obj n) (B.obj n) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((f.app n).hom.commutes r).symm
  refine ⟨(M.termIso p n).hom ≫
    ModuleCat.ofHom ((formsMap k (A.obj n) (B.obj n) p).restrictScalars k) ≫
      (N.termIso p n).inv, fun b ↦ ?_⟩
  simp only [gen, ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  exact congrArg (N.termIso p n).inv
    (formsMap_smul_differentialForm k (A.obj n) (B.obj n) p (b 0) (fun i ↦ b i.succ))

private def formsHom (p : ℕ) : M.forms p ⟶ N.forms p where
  app n := (component M N f p n).val
  naturality n m g := by
    apply forms_ext M
    intro b
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, map_gen, (component M N f p m).property,
      (component M N f p n).property, map_gen]
    exact congrArg (gen N p m) (funext fun i ↦ ConcreteCategory.congr_hom (f.naturality g) (b i))

end MathlibExt.AlgebraicGeometry.SimplicialDeRhamMap

open MathlibExt.AlgebraicGeometry.SimplicialDeRhamMap

/-- The actual simplicial de Rham map sends every displayed generator to its image. -/
public def simplicial_deRham_map (k : Type u) [CommRing k] (A B : SAlg k)
    (M : SimplicialDRModel A) (N : SimplicialDRModel B) (f : A ⟶ B) :
  SimplicialDRMap M N f where
  map := formsHom M N f
  generator p n b := by
    change (N.termIso p n).hom ((component M N f p n).val (gen M p n b)) = _
    rw [(component M N f p n).property]
    exact (N.termIso p n).toLinearEquiv.apply_symm_apply _
  differential p := by
    apply NatTrans.ext
    funext n
    apply forms_ext M
    intro b
    simp only [NatTrans.comp_app, formsHom, ModuleCat.comp_apply, differential_gen,
      (component M N f (p + 1) n).property, (component M N f p n).property]
    apply congrArg (gen N (p + 1) n)
    funext i
    cases i using Fin.cases <;> simp
