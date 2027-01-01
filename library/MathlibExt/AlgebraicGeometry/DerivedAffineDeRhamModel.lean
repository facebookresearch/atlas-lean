/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels

/-!
# The normalized affine de Rham model

Weight `p ≥ 0` is the shifted normalization of the simplicial `p`-forms, with the
mixed operator of degree `-1` and weight `1`. Negative weights vanish.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped ZeroObject
open CochainComplex CochainComplex.HomComplex
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.CategoryTheory.DGModelContracts

universe u

section

variable {k : Type u} [CommRing k] {A : SAlg k} (M : SimplicialDRModel A) (p : ℕ)

private lemma normalizedDifferential_square :
    normalizedDifferential M p ≫ normalizedDifferential M (p + 1) = 0 := by
  have h : M.differential p ≫ M.differential (p + 1) = 0 := by
    apply NatTrans.ext
    funext n
    have hd : termDifferential A p n ≫ termDifferential A (p + 1) n = 0 := by
      apply ModuleCat.hom_ext
      exact MathlibExt.DeRhamSource.KaehlerDifferential.deRhamDifferential_comp_deRhamDifferential
        (A := k) (B := A.obj n) p
    rw [NatTrans.comp_app, NatTrans.app_zero, ← cancel_mono (M.termIso (p + 1 + 1) n).hom,
      Category.assoc, M.differential_eq, ← Category.assoc, M.differential_eq,
      Category.assoc, hd, comp_zero, zero_comp]
  have hz : (normalizedMooreComplex (ModuleCat.{u} k)).map
      (0 : M.forms p ⟶ M.forms (p + 1 + 1)) = 0 := by
    apply HomologicalComplex.Hom.ext
    funext n
    simp only [normalizedMooreComplex_map, NormalizedMooreComplex.map_f, NatTrans.app_zero,
      comp_zero, Subobject.factorThru_zero, HomologicalComplex.zero_f]
    rfl
  let E := (ComplexShape.embeddingUpIntLE 0).extendFunctor (ModuleCat.{u} k)
  let N := normalizedMooreComplex (ModuleCat.{u} k)
  change E.map (N.map (M.differential p)) ≫ E.map (N.map (M.differential (p + 1))) = 0
  rw [← E.map_comp, ← N.map_comp, h, hz, E.map_zero]

private lemma mixedComponent_closed : δ (-1) 0 (Cochain.mk (mixedComponent M p)) = 0 := by
  apply Cochain.ext₀
  intro a
  rw [δ_v _ _ (by omega) _ a a _ (a - 1) (a + 1) rfl rfl]
  simp only [Cochain.mk_v, Cochain.zero_v, mixedComponent, shiftFunctor_obj_X',
    shiftFunctor_obj_X, shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp, shiftFunctor_obj_d',
    Int.negOnePow_zero, one_smul, Linear.comp_units_smul, Linear.units_smul_comp,
    Category.assoc, HomologicalComplex.XIsoOfEq_inv_comp_d,
    ← HomologicalComplex.Hom.comm_assoc, HomologicalComplex.d_comp_XIsoOfEq_inv]
  simp only [Nat.cast_succ, Int.negOnePow_succ, Units.neg_smul, neg_add_cancel]

private lemma mixedComponent_square :
    (Cochain.mk (mixedComponent M p)).comp (Cochain.mk (mixedComponent M (p + 1)))
      (show (-1 : ℤ) + -1 = -2 by omega) = 0 := by
  apply Cochain.ext
  intro a b h
  rw [Cochain.comp_v _ _ _ a (a - 1) b (by omega) (by omega)]
  simp only [Cochain.mk_v, Cochain.zero_v, mixedComponent, shiftFunctor_obj_X',
    shiftFunctor_obj_X, shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp, Category.assoc]
  rw [← HomologicalComplex.XIsoOfEq_inv_naturality_assoc, ← Category.assoc,
    ← HomologicalComplex.comp_f, normalizedDifferential_square, HomologicalComplex.zero_f,
    zero_comp]

end

@[expose] public noncomputable section

/-- Assemble the normalized affine graded mixed object in the fixed source convention. -/
def derived_affine_deRham_model (k : Type u) [CommRing k]
    (Q : AlgebraReplacementFunctor k) (A : SAlg k)
    (M : SimplicialDRModel (Q.functor.obj A)) : AffineDRModel Q A M :=
  let weight : ℤ → Cochains k
    | .ofNat p => (normalizedForms M p)⟦(p : ℤ)⟧
    | .negSucc _ => 0
  let epsilon : ∀ w : ℤ, Cochain (weight w) (weight (w + 1)) (-1)
    | .ofNat p => Cochain.mk (mixedComponent M p)
    | .negSucc _ => 0
  { graded := {
      weight := weight
      epsilon := epsilon
      closed := by
        rintro (p | n)
        · exact mixedComponent_closed M p
        · exact δ_zero _ _
      square := by
        rintro (p | n)
        · exact mixedComponent_square M p
        · exact Cochain.zero_comp _ _ }
    weightIso := fun _ => Iso.refl _
    negative := by
      rintro (p | n) h
      · exact False.elim (not_lt_of_ge (Int.natCast_nonneg p) h)
      · exact isZero_zero _
    epsilon_eq := by
      intro p a b h
      change (Cochain.mk (mixedComponent M p)).v a b h ≫ 𝟙 _ ≫ 𝟙 _ =
        𝟙 _ ≫ mixedComponent M p a b h
      simp }
