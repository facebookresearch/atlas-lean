/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels

/-!
# Maps of affine graded mixed de Rham models

Over a commutative ring, let `f : A ⟶ B` be a map of simplicial algebras and `Q` a replacement
functor. Given affine de Rham models on `Q(A)` and `Q(B)`, a simplicial de Rham map over
`Q.functor.map f` induces a map of their normalized graded mixed complexes.

## References

* [T. Pantev, B. Toën, M. Vaquié and G. Vezzosi, *Shifted Symplectic Structures*
  (arXiv:1111.3209v4, §1.1, Definitions 1.7–1.8)][ptvvShiftedSymplecticV4] (not read; unverified).
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels

universe u

noncomputable section

variable {k : Type u} [CommRing k]

private theorem mixedSquare {A B : SAlg k} {M : SimplicialDRModel A}
    {N : SimplicialDRModel B} {f : A ⟶ B} (g : SimplicialDRMap M N f) (p : ℕ)
    (a b : ℤ) (h : a + (-1 : ℤ) = b) :
    mixedComponent M p a b h ≫ ((normalizedFormMap g (p + 1))⟦((p + 1 : ℕ) : ℤ)⟧').f b =
      ((normalizedFormMap g p)⟦(p : ℤ)⟧').f a ≫ mixedComponent N p a b h := by
  simp only [mixedComponent, CochainComplex.shiftFunctor_map_f', CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.assoc]
  rw [← HomologicalComplex.XIsoOfEq_inv_naturality]
  let F := AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} k) ⋙
    (ComplexShape.embeddingUpIntLE 0).extendFunctor (ModuleCat.{u} k) ⋙
    HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) (a + p)
  have square : (normalizedDifferential M p).f (a + p) ≫ (normalizedFormMap g (p + 1)).f (a + p) =
      (normalizedFormMap g p).f (a + p) ≫ (normalizedDifferential N p).f (a + p) :=
    (F.map_commSq ⟨g.differential p⟩).w
  rw [reassoc_of% square]
  rfl

variable {Q : AlgebraReplacementFunctor k} {A B : SAlg k}
  {M : SimplicialDRModel (Q.functor.obj A)} {N : SimplicialDRModel (Q.functor.obj B)}
  (D : AffineDRModel Q A M) (E : AffineDRModel Q B N) {f : A ⟶ B}
  (g : SimplicialDRMap M N (Q.functor.map f))

private def weightMap : (w : ℤ) → D.graded.weight w ⟶ E.graded.weight w
  | .ofNat p => (D.weightIso p).hom ≫ (normalizedFormMap g p)⟦(p : ℤ)⟧' ≫ (E.weightIso p).inv
  | .negSucc _ => 0

private theorem weightSquare (p : ℕ) :
    weightMap D E g p ≫ (E.weightIso p).hom = (D.weightIso p).hom ≫
      (normalizedFormMap g p)⟦(p : ℤ)⟧' := by
  simp [weightMap]

private theorem epsilonSquare (p : ℕ) (a b : ℤ) (h : a + (-1 : ℤ) = b) :
    (D.graded.epsilon p).v a b h ≫ (weightMap D E g (p + 1 : ℕ)).f b =
      (weightMap D E g p).f a ≫ (E.graded.epsilon p).v a b h := by
  have sourceSquare : (D.graded.epsilon p).v a b h ≫ (D.weightIso (p + 1)).hom.f b =
      (D.weightIso p).hom.f a ≫ mixedComponent M p a b h := D.epsilon_eq p a b h
  have targetSquare : (E.graded.epsilon p).v a b h ≫ (E.weightIso (p + 1)).hom.f b =
      (E.weightIso p).hom.f a ≫ mixedComponent N p a b h := E.epsilon_eq p a b h
  have component (q : ℕ) (i : ℤ) : (weightMap D E g q).f i ≫ (E.weightIso q).hom.f i =
      (D.weightIso q).hom.f i ≫ ((normalizedFormMap g q)⟦(q : ℤ)⟧').f i :=
    HomologicalComplex.congr_hom (weightSquare D E g q) i
  rw [← cancel_mono ((E.weightIso (p + 1)).hom.f b), Category.assoc, Category.assoc,
    component, targetSquare, reassoc_of% sourceSquare, mixedSquare, reassoc_of% component]

end

public noncomputable section

/-- The actual affine form pullback is the corresponding normalized mixed map. -/
@[nolint defsWithUnderscore]
def derived_affine_deRham_map (k : Type u) [CommRing k]
    (Q : AlgebraReplacementFunctor k) (A B : SAlg k)
    (M : SimplicialDRModel (Q.functor.obj A)) (N : SimplicialDRModel (Q.functor.obj B))
    (D : AffineDRModel Q A M) (E : AffineDRModel Q B N) (f : A ⟶ B)
    (g : SimplicialDRMap M N (Q.functor.map f)) : AffineDRMap D E f g where
  map := {
    map := weightMap D E g
    epsilon := fun w a b h ↦ by
      cases w with
      | ofNat p => exact epsilonSquare D E g p a b h
      | negSucc n =>
        exact ((HomologicalComplex.eval (ModuleCat k) (.up ℤ) a).map_isZero
          (D.negative (.negSucc n) (by omega))).eq_of_src _ _ }
  weight_eq := weightSquare D E g
