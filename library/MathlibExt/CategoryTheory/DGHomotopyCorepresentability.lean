/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGQuasiFunctorModels

/-!
# Uniqueness of objects corepresenting a Hom functor up to quasi-isomorphism

Let `R` be a DG functor into right DG modules whose value at an object `x` is the Hom complex out
of `Z`. If the Hom complexes out of `X` are naturally quasi-isomorphic to the Hom complexes from
the module represented by `x` into the values of `R`, then `X` and `Z` are isomorphic in the
homotopy category.
-/

public section

open CategoryTheory Opposite CochainComplex.HomComplex MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open DGHomotopyCategory

namespace MathlibExt.CategoryTheory.DGHomotopyCorepresentability

universe u v
variable {k : Type u} [CommRing k] {C : Type v} [DGCategory k C] {D : Type u} [DGCategory k D]

private noncomputable abbrev evaluation (x : D) (N : RightModule k D) {A : Cochains k}
    (e : N.toEnrichedFunctor.obj (op x) = A) :
    dgHomComplex k (⟨dgRepresentable k x⟩ : RightModule k D) N ≅ A :=
  dgRepresentableHomIso k x N.toEnrichedFunctor ≪≫ eqToIso e

private lemma evaluation_comp (x : D) {N P : RightModule k D} {A B : Cochains k}
    (e : N.toEnrichedFunctor.obj (op x) = A) (f : P.toEnrichedFunctor.obj (op x) = B)
    (a : DGHom k 0 (⟨dgRepresentable k x⟩) N) (b : DGHom k 0 N P) (c : DGHom k 0 A B)
    (hb : HEq (DGFunctor.dgApp k 0 (op x) b) c) :
    ((evaluation x P f).hom.f 0) (dgComp k a b (add_zero 0)) =
      (c : Cochain A B 0).v 0 0 (add_zero 0) (((evaluation x N e).hom.f 0) a) := by
  subst A B
  have hc := eq_of_heq hb
  subst c
  unfold evaluation
  simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id]
  change ((dgRepresentableHomIso k x P.toEnrichedFunctor).hom.f 0).hom _ =
    ((DGFunctor.dgApp k 0 (op x) b : Cochain _ _ 0).v 0 0 (add_zero 0)).hom
      (((dgRepresentableHomIso k x N.toEnrichedFunctor).hom.f 0).hom a)
  erw [dgRepresentableHomIso_hom_f_apply, dgRepresentableHomIso_hom_f_apply,
    dgRepresentableHomEquiv_apply, dgRepresentableHomEquiv_apply, DGFunctor.dgApp_dgComp,
    dgComp_v k _ _ _ 0 0 0 (zero_add _) (zero_add _), zero_mul, Int.negOnePow_zero, one_smul]
  rfl

/-- Suppose that for all `Y` the value of `R Y` at `x` is the Hom complex from `Z` to `Y`, with
degree-zero maps acting by postcomposition, and that a quasi-isomorphism, natural in degree zero,
sends the Hom complex from `X` to `Y` to the one from the module represented by `x` to `R Y`; then
`Z` and `X` are isomorphic in the homotopy category. -/
lemma nonempty_iso_of_quasiIso {X Z : C}
    (R : EnrichedFunctor (Cochains k) C (RightModule k D)) (x : D)
    (e : ∀ Y, (R.obj Y).toEnrichedFunctor.obj (op x) = dgHomComplex k Z Y)
    (he : ∀ (Y W : C) (b : DGHom k 0 Y W),
      HEq (DGFunctor.dgApp k 0 (op x) (R.dgMap 0 b)) (dgPostcomp k (op Z) 0 b))
    (H : ∀ Y, dgHomComplex k X Y ⟶
      dgHomComplex k (⟨dgRepresentable k x⟩ : RightModule k D) (R.obj Y))
    (hq : ∀ Y, QuasiIso (H Y))
    (nat : ∀ (Y W : C) (a : DGHom k 0 X Y) (b : DGHom k 0 Y W),
      ((H W).f 0) (dgComp k a b (zero_add 0)) =
        dgComp k (((H Y).f 0) a) (R.dgMap 0 b) (zero_add 0)) :
    Nonempty (of k Z ≅ of k X) := by
  let F (Y : C) := H Y ≫ (evaluation x (R.obj Y) (e Y)).hom
  have (Y : C) : QuasiIso (H Y) := hq Y
  have (Y : C) : QuasiIso (F Y) := by unfold F; infer_instance
  let u := ((F X).f 0).hom (dgId k X)
  have hu : u ∈ dgCycles k Z X :=
    map_mem_dgCycles k (F X) ((mem_dgCycles k).mpr (dgDifferential_dgId k X))
  have hf (Y : C) (a : DGHom k 0 X Y) : ((F Y).f 0).hom a = dgCompZero k u a := by
    have h := evaluation_comp x (e X) (e Y) (((H X).f 0) (dgId k X)) (R.dgMap 0 a) _ (he X Y a)
    rw [← nat, dgId_dgComp] at h
    refine h.trans ((dgPostcomp_v k Z a 0 0 (zero_add 0) u).trans ?_)
    rw [mul_zero, Int.negOnePow_zero, one_smul, dgCompZero_def]
  let U := homOf k u hu
  have bij (Y : C) : Function.Bijective (fun g : of k X ⟶ of k Y => U ≫ g) := by
    have eq : (fun g : of k X ⟶ of k Y => U ≫ g) =
        fun g => (HomologicalComplex.homologyMap (F Y) 0).hom g := by
      funext g
      obtain ⟨a, ha, rfl⟩ := exists_homOf_eq k g
      unfold U
      rw [homOf_comp, homOf_def, homOf_def, homologyMap_dgHomotopyClass]
      exact (dgHomotopyClass_eq_iff k _ _).mpr (by rw [hf, sub_self]; exact Submodule.zero_mem _)
    rw [eq]
    exact ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap (F Y) 0)
  obtain ⟨v, hv⟩ := (bij Z).2 (𝟙 _)
  change U ≫ v = 𝟙 _ at hv
  refine ⟨⟨U, v, hv, (bij X).1 ?_⟩⟩
  dsimp only
  rw [← Category.assoc, hv, Category.id_comp, Category.comp_id]

end MathlibExt.CategoryTheory.DGHomotopyCorepresentability
