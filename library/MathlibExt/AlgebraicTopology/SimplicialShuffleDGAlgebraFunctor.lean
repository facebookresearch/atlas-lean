/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra

/-!
# Functoriality of the normalized shuffle algebra

A map of simplicial commutative algebras takes each summand of the shuffle to the
corresponding summand in the target. In Moore coordinates this proves multiplicativity
for any two shuffle models. We transport the normalized map along the models' comparison
isomorphisms to obtain the functor on the previously constructed DG algebras.

## References

* [S. Eilenberg and J. A. Zilber, *On Products of Complexes*
  (§2)][eilenbergZilber1953products] (not read; unverified).
* [B. Toën and M. Vaquié, *Moduli of objects in dg-categories*
  (§2.1)][toenVaquie0503269v5] (not read; unverified).
-/

public noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex AlgebraicTopology
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.Algebra.Homology
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels MathlibExt.CategoryTheory.DGModelContracts

universe u

namespace MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

variable {k : Type u} [CommRing k] {A B : SAlg k} (f : A ⟶ B)

/-- A simplicial algebra map acts on a normalized degree `-p` coefficient by its component
in simplicial degree `p`. -/
lemma coefficient_normalizedMap (p : ℕ) (x : (normalizedComplex A).X (-(p : ℤ))) :
    coefficient B p ((normalizedMap f).f _ x) = (f.app (.op (.mk p))).hom (coefficient A p x) := by
  let g := Functor.whiskerRight f (toModules k)
  let e := (ComplexShape.embeddingUpIntLE 0).extendFunctorCompEvalIso (ModuleCat.{u} k)
    (i := p) (i' := -(p : ℤ)) (by simp)
  have h : (normalizedDegreeIso B p).hom ((normalizedMap f).f _ x) =
      ((normalizedMooreComplex _).map g).f p ((normalizedDegreeIso A p).hom x) :=
    e.hom.naturality_apply ((normalizedMooreComplex _).map g) x
  unfold coefficient
  rw [h]
  exact ModuleMooreComplex.termEquiv_map_value _ g p _

/-- The signed shuffle of two simplices commutes with maps of simplicial commutative
algebras over the same base ring. -/
lemma map_rawShuffle (p q : ℕ) (x : A.obj (.op (.mk p))) (y : A.obj (.op (.mk q))) :
    (f.app (.op (.mk (p + q)))).hom (rawShuffle A p q x y) =
      rawShuffle B p q (f.app (.op (.mk p)) x) (f.app (.op (.mk q)) y) := by
  unfold rawShuffle
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul, map_mul]
  exact congrArg ((-1 : k) ^ inversions s • ·) (congrArg₂ (· * ·)
    (f.naturality_apply (leftProjection s).op x) (f.naturality_apply (rightProjection s).op y))

variable {N M : DGAlgebra k} (a : ShuffleAlgebraModel A N) (b : ShuffleAlgebraModel B M)
  (φ : N.X ⟶ M.X) (hφ : φ ≫ b.complexIso.hom = a.complexIso.hom ≫ normalizedMap f)

include hφ in
private lemma map_coefficient (p : ℕ) (x : N.X.X (-(p : ℤ))) :
    coefficient B p (b.complexIso.hom.f _ (φ.f _ x)) =
      (f.app (.op (.mk p))).hom (coefficient A p (a.complexIso.hom.f _ x)) := by
  have h := congrArg (fun g ↦ g.f (-(p : ℤ)) x) hφ
  simp only [comp_f, ModuleCat.comp_apply] at h
  rw [h, coefficient_normalizedMap]

private lemma model_ext (p : ℕ) {x y : N.X.X (-(p : ℤ))}
    (h : coefficient A p (a.complexIso.hom.f _ x) =
      coefficient A p (a.complexIso.hom.f _ y)) : x = y := by
  apply (ModuleCat.mono_iff_injective (a.complexIso.hom.f (-(p : ℤ)))).mp inferInstance
  exact coeffAt_injective A (p := p) rfl h

include a in
private lemma model_positive_eq_zero {i : ℤ} (hi : 0 < i) (x : N.X.X i) : x = 0 := by
  apply (ModuleCat.mono_iff_injective (a.complexIso.hom.f i)).mp inferInstance
  rw [map_zero]
  exact positive_eq_zero A hi _

include hφ in
/-- A cochain map between shuffle models that realizes the normalized map of a simplicial
algebra morphism preserves the scalar unit and the shuffle multiplication. -/
lemma ShuffleAlgebraModel.isMonHom : IsMonHom φ where
  one_hom := by
    apply from_single_hom_ext (j := (0 : ℤ))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change φ.f 0 ((MonObj.one (X := N.X)).f 0 x) = (MonObj.one (X := M.X)).f 0 x
    apply model_ext b 0
    erw [map_coefficient f a b φ hφ 0, a.unit, b.unit, AlgHom.commutes]
  mul_hom := by
    ext n : 1
    apply mapBifunctor.hom_ext
    intro i j h
    change i + j = n at h
    rw [tensorHom_eq_mapBifunctorMap, comp_f, comp_f, ι_tensorHom_assoc]
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    by_cases hi : 0 < i
    · rw [model_positive_eq_zero a hi x]; simp
    by_cases hj : 0 < j
    · rw [model_positive_eq_zero a hj y]; simp
    obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = -(p : ℤ) := ⟨(-i).toNat, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = -(q : ℤ) := ⟨(-j).toNat, by omega⟩
    obtain rfl : n = -((p + q : ℕ) : ℤ) := by omega
    change φ.f _ (multiplyHomogeneous N x y h) = multiplyHomogeneous M (φ.f _ x) (φ.f _ y) h
    apply model_ext b (p + q)
    rw [map_coefficient f a b φ hφ, a.product, map_rawShuffle, b.product,
      map_coefficient f a b φ hφ, map_coefficient f a b φ hφ]

end MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

namespace WantedExt.AlgebraicGeometry.SimplicialAlgebraShuffleWanted

open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

/-- Assemble the same normalization on every actual simplicial-algebra map. -/
@[expose]
def simplicial_shuffle_dg_algebra_functor (k : Type u) [CommRing k] :
  ShuffleAlgebraFunctor k := by
  let S := simplicial_shuffle_dg_algebra k
  let e (A : SAlg k) := (S A).2.complexIso
  refine ⟨{ obj := fun A ↦ (S A).1
            map := fun {A B} f ↦
              { hom := (e A).hom ≫ normalizedMap f ≫ (e B).inv
                isMonHom_hom := ?_ }
            map_id := ?_
            map_comp := ?_ }, fun A ↦ (S A).2, ?_⟩
  · apply ShuffleAlgebraModel.isMonHom f (S A).2 (S B).2
    simp [e]
  · intro A
    apply Mon.Hom.ext'
    change (e A).hom ≫ normalizedMap (𝟙 A) ≫ (e A).inv = 𝟙 _
    have h : normalizedMap (𝟙 A) = 𝟙 (normalizedComplex A) := (normalizeFunctor k).map_id A
    rw [h, Category.id_comp, Iso.hom_inv_id]
  · intro A B C f g
    apply Mon.Hom.ext'
    change (e A).hom ≫ normalizedMap (f ≫ g) ≫ (e C).inv =
      ((e A).hom ≫ normalizedMap f ≫ (e B).inv) ≫ (e B).hom ≫ normalizedMap g ≫ (e C).inv
    have h : normalizedMap (f ≫ g) = normalizedMap f ≫ normalizedMap g :=
      (normalizeFunctor k).map_comp f g
    simp only [h, Category.assoc, Iso.inv_hom_id_assoc]
  · intro A B f
    change ((e A).hom ≫ normalizedMap f ≫ (e B).inv) ≫ (e B).hom = _
    simp [e]

end WantedExt.AlgebraicGeometry.SimplicialAlgebraShuffleWanted
