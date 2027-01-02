/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
import MathlibExt.CategoryTheory.SheafWittSource
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.CategoryTheory.Sites.Precoverage.Generates

/-!
# Base change of finite fpqc covers of perfect algebras

Frobenius on a tensor product has inverse given by applying the inverse Frobenius on both factors.
This includes a zero tensor product. In particular the usual affine intersections are still
objects of the perfect test site.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.RelativeWittLoopTests

open _root_.CategoryTheory Opposite
open MathlibExt.CategoryTheory.SheafWittSource
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k]

private def frobEquiv (R : PerfectAlgebra p k) : R.obj ≃+* R.obj :=
  RingEquiv.ofBijective (primeFrobenius p R.obj R.property.1) R.property.2

private theorem root_natural {R S : PerfectAlgebra p k} (f : R.obj →+* S.obj) :
    (frobEquiv S).symm.toRingHom.comp f = f.comp (frobEquiv R).symm.toRingHom := by
  ext r
  apply (frobEquiv S).injective
  change frobEquiv S ((frobEquiv S).symm (f r)) = (f ((frobEquiv R).symm r)) ^ p
  rw [RingEquiv.apply_symm_apply, ← map_pow]
  exact congrArg f ((frobEquiv R).apply_symm_apply r).symm

variable {R S T : PerfectAlgebra p k}

/-- A tensor product of two perfect test algebras over a third perfect test algebra has bijective
Frobenius; its inverse acts by taking a root in both tensor factors.

Sources: derived here from the universal property of tensor products and the Frobenius laws. -/
public theorem tensor_pow_bijective (R S T : PerfectAlgebra p k) [Algebra R.obj S.obj]
    [Algebra R.obj T.obj] : Function.Bijective (fun x : S.obj ⊗[R.obj] T.obj ↦ x ^ p) := by
  let e := Algebra.TensorProduct.mapRingHom (frobEquiv R).symm.toRingHom
    (frobEquiv S).symm.toRingHom (frobEquiv T).symm.toRingHom
    (root_natural (algebraMap R.obj S.obj)) (root_natural (algebraMap R.obj T.obj))
  have he (s : S.obj) (t : T.obj) : e (s ⊗ₜ[R.obj] t) =
      (frobEquiv S).symm s ⊗ₜ[R.obj] (frobEquiv T).symm t :=
    Algebra.TensorProduct.mapRingHom_tmul ..
  have hp0 : (p : S.obj ⊗[R.obj] T.obj) = 0 := by
    rw [← map_natCast (algebraMap S.obj (S.obj ⊗[R.obj] T.obj)) p, S.property.1, map_zero]
  let F := primeFrobenius p (S.obj ⊗[R.obj] T.obj) hp0
  have hF (s : S.obj) (t : T.obj) : F (s ⊗ₜ[R.obj] t) =
      frobEquiv S s ⊗ₜ[R.obj] frobEquiv T t := Algebra.TensorProduct.tmul_pow s t p
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨e, ?_, ?_⟩
  · intro x
    change e (F x) = x
    induction x using TensorProduct.inductionOn with
    | tmul s t => rw [hF, he, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · intro x
    change F (e x) = x
    induction x using TensorProduct.inductionOn with
    | tmul s t => rw [he, hF, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

section Covers

variable (R S T : PerfectAlgebra p k) [Algebra R.obj S.obj] [Algebra R.obj T.obj]
  [IsScalarTower k R.obj S.obj] [IsScalarTower k R.obj T.obj]

private abbrev overlap : PerfectAlgebra p k :=
  ⟨CommAlgCat.of k (S.obj ⊗[R.obj] T.obj),
    by rw [← map_natCast (algebraMap S.obj (S.obj ⊗[R.obj] T.obj)) p, S.property.1, map_zero],
    tensor_pow_bijective R S T⟩

private def inl : S ⟶ overlap R S T :=
  ObjectProperty.homMk (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)

private def inr : T ⟶ overlap R S T :=
  ObjectProperty.homMk (CommAlgCat.ofHom <|
    (Algebra.TensorProduct.includeRight (R := R.obj) (A := S.obj) (B := T.obj)).restrictScalars k)

end Covers

omit [Fact p.Prime] in
private theorem towerOfMap {R S : PerfectAlgebra p k} (f : R ⟶ S) :
    letI := f.hom.hom.toAlgebra
    IsScalarTower k R.obj S.obj := by
  let _ := f.hom.hom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun x ↦ (f.hom.hom.commutes x).symm

/-- Finite fpqc families of perfect algebras form a coverage: tensoring every member with a new
base preserves perfection, and the product of the new maps is again faithfully flat.

Sources: derived here from stability of faithful flatness under base change and commutation of
base change with finite products. -/
public def fpqcCoverage (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] :
    Coverage (PerfectAlgebra p k)ᵒᵖ where
  __ := fpqcPrecoverage p k
  pullback := by
    intro X Y g U hU
    obtain ⟨J, hJ, S, f, hflat, rfl⟩ := hU
    classical
    let _ := Fintype.ofFinite J
    let _ (i : J) := (f i).hom.hom.toAlgebra
    let _ := g.unop.hom.hom.toAlgebra
    have (i : J) : IsScalarTower k X.unop.obj (S i).obj := towerOfMap (f i)
    have : IsScalarTower k X.unop.obj Y.unop.obj := towerOfMap g.unop
    let Z (i : J) := overlap X.unop Y.unop (S i)
    let l (i : J) := inl X.unop Y.unop (S i)
    let r (i : J) := inr X.unop Y.unop (S i)
    refine ⟨Presieve.ofArrows (fun i ↦ op (Z i)) (fun i ↦ (l i).op),
      ⟨J, hJ, Z, l, ?_, rfl⟩, ?_⟩
    · have : Module.FaithfullyFlat X.unop.obj ((i : J) → (S i).obj) :=
        RingHom.faithfullyFlat_algebraMap_iff.mp hflat
      let e := Algebra.TensorProduct.piRight X.unop.obj Y.unop.obj Y.unop.obj
        (fun i : J ↦ (S i).obj)
      have hb : (algebraMap Y.unop.obj
          (Y.unop.obj ⊗[X.unop.obj] ((i : J) → (S i).obj))).FaithfullyFlat :=
        RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
      have he := RingHom.FaithfullyFlat.of_bijective (f := e.toRingHom) e.bijective
      exact RingHom.FaithfullyFlat.stableUnderComposition _ _ hb he
    · have comm (i : J) : f i ≫ r i = g.unop ≫ l i := by
        apply ObjectProperty.hom_ext
        apply CommAlgCat.hom_ext
        exact AlgHom.ext fun a ↦ (RingHom.congr_fun
          (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
            (R := X.unop.obj) (A := Y.unop.obj) (B := (S i).obj)) a).symm
      rintro _ _ ⟨i⟩
      exact ⟨op (S i), (r i).op, (f i).op, ⟨i⟩, Quiver.Hom.unop_inj (comm i)⟩

private theorem finiteFamilyEqualizer {A : Type} [CommRing A] {I : Type} [Finite I]
    (S : I → Type) [∀ i, CommRing (S i)] [∀ i, Algebra A (S i)]
    [Module.FaithfullyFlat A ((i : I) → S i)] (s : (i : I) → S i) :
    (∀ i j, s i ⊗ₜ[A] (1 : S j) = (1 : S i) ⊗ₜ[A] s j) ↔
      ∃ a : A, algebraMap A ((i : I) → S i) a = s := by
  classical
  let _ := Fintype.ofFinite I
  let P := (i : I) → S i
  let e : P ⊗[A] P ≃ₐ[A] ((i j : I) → S i ⊗[A] S j) :=
    (Algebra.TensorProduct.comm A P P).trans <|
      (Algebra.TensorProduct.piRight A A P S).trans <| AlgEquiv.piCongrRight fun i ↦
        (Algebra.TensorProduct.comm A P (S i)).trans (Algebra.TensorProduct.piRight A A (S i) S)
  have he (a b : P) (i j) : e (a ⊗ₜ[A] b) i j = a i ⊗ₜ[A] b j := rfl
  constructor
  · intro hs
    have eq : s ⊗ₜ[A] (1 : P) = (1 : P) ⊗ₜ[A] s := e.injective (funext fun i ↦
      funext fun j ↦ (he s 1 i j).trans ((hs i j).trans (he 1 s i j).symm))
    exact (Algebra.IsEffective.of_faithfullyFlat A P s).mp
      (by simpa only [Algebra.TensorProduct.includeLeftSubRight_apply, sub_eq_zero] using eq)
  · rintro ⟨a, rfl⟩ i j
    exact RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
      (R := A) (A := S i) (B := S j)) a

/-- The product of a family of perfect test algebras, including the zero ring as the empty product.

Sources: the product Frobenius acts coordinatewise. -/
public abbrev productTest {I : Type} (S : I → PerfectAlgebra p k) : PerfectAlgebra p k :=
  ⟨CommAlgCat.of k ((i : I) → (S i).obj), funext (fun i ↦ (S i).property.1),
    ⟨fun _ _ e ↦ funext fun i ↦ (S i).property.2.1 (congrFun e i), fun x ↦ by
      choose r hr using fun i ↦ (S i).property.2.2 (x i)
      exact ⟨r, funext hr⟩⟩⟩

/-- Evaluation on one factor of the product of perfect test algebras.

Sources: the usual projection of a product of algebras. -/
@[expose] public def factorMap {I : Type} (S : I → PerfectAlgebra p k) (i : I) :
    productTest S ⟶ S i := ObjectProperty.homMk (CommAlgCat.ofHom (Pi.evalAlgHom k _ i))

private def productMap {R : PerfectAlgebra p k} {I : Type} {S : I → PerfectAlgebra p k}
    (f : ∀ i, R ⟶ S i) : R ⟶ productTest S :=
  ObjectProperty.homMk (CommAlgCat.ofHom (AlgHom.pi fun i ↦ (f i).hom.hom))

/-- A functor on perfect test algebras is an fpqc sheaf if it carries finite test-ring products to
products and preserves elementwise equalizers of restriction maps.

Sources: the faithfully flat equalizer criterion (Stacks Project, Tag 03O6), applied to the
product of the members of each finite covering family. -/
public theorem fpqcSheaf_of_products_equalizers (P : PerfectAlgebra p k ⥤ Type*)
    (prod : ∀ (I : Type) [Finite I] (S : I → PerfectAlgebra p k),
      Function.Bijective (fun x : P.obj (productTest S) ↦ fun i ↦ P.map (factorMap S i) x))
    (eqs : ∀ {R S T : PerfectAlgebra p k} (f : R ⟶ S) (i j : S ⟶ T),
      Function.Injective f.hom.hom →
      (∀ x : S.obj, i.hom.hom x = j.hom.hom x ↔ ∃ y : R.obj, f.hom.hom y = x) →
      ∀ t : P.obj S, P.map i t = P.map j t → ∃! y, P.map f y = t) :
    Presieve.IsSheaf (fpqcTopology p k) ((opOpEquivalence (PerfectAlgebra p k)).functor ⋙ P) := by
  rw [show fpqcTopology p k = (fpqcCoverage p k).toGrothendieck from
    (fpqcCoverage p k).toGrothendieck_toPrecoverage]
  apply (fpqcCoverage p k).generates_toGrothendieck.isSheaf_of_forall
  rintro X U ⟨I, hI, S, f, hflat, rfl⟩
  classical
  let _ := Fintype.ofFinite I
  let _ (i : I) := (f i).hom.hom.toAlgebra
  have (i : I) : IsScalarTower k X.unop.obj (S i).obj := towerOfMap (f i)
  have : Module.FaithfullyFlat X.unop.obj ((i : I) → (S i).obj) :=
    RingHom.faithfullyFlat_algebraMap_iff.mp hflat
  let Z (i j : I) := overlap X.unop (S i) (S j)
  let left (i j : I) := inl X.unop (S i) (S j)
  let right (i j : I) := inr X.unop (S i) (S j)
  let c : X.unop ⟶ productTest S := productMap f
  let L : productTest S ⟶ productTest (fun i ↦ productTest (Z i)) :=
    productMap fun i ↦ productMap fun j ↦ factorMap S i ≫ left i j
  let D : productTest S ⟶ productTest (fun i ↦ productTest (Z i)) :=
    productMap fun i ↦ productMap fun j ↦ factorMap S j ≫ right i j
  have heq (s : (productTest S).obj) : L.hom.hom s = D.hom.hom s ↔
      ∃ y : X.unop.obj, c.hom.hom y = s := by
    refine Iff.trans ?_ (finiteFamilyEqualizer (A := X.unop.obj) (fun i ↦ (S i).obj) s)
    exact ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ funext fun i ↦ funext (h i)⟩
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  obtain ⟨s, hs⟩ := (prod I S).surjective x
  have proj (i : I) : P.map (factorMap S i) s = x i := congrFun hs i
  have hpair (i j : I) : P.map (left i j) (x i) = P.map (right i j) (x j) := by
    apply hx i j (op (Z i j)) (left i j).op (right i j).op
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    exact AlgHom.ext (RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
      (R := X.unop.obj) (A := (S i).obj) (B := (S j).obj)))
  have pm {A B C : PerfectAlgebra p k} (u : A ⟶ B) (v : B ⟶ C) (z : P.obj A) :
      P.map v (P.map u z) = P.map (u ≫ v) z := by rw [Functor.map_comp]; rfl
  have hagree : P.map L s = P.map D s := by
    apply (prod I _).injective
    funext i
    apply (prod I _).injective
    funext j
    change P.map (factorMap (Z i) j) (P.map (factorMap _ i) (P.map L s)) =
      P.map (factorMap (Z i) j) (P.map (factorMap _ i) (P.map D s))
    rw [pm, pm, pm, pm]
    change P.map (factorMap S i ≫ left i j) s = P.map (factorMap S j ≫ right i j) s
    rw [← pm, ← pm, proj, proj]
    exact hpair i j
  obtain ⟨v, hv, hu⟩ := eqs c L D hflat.injective heq s hagree
  refine ⟨v, ?_, ?_⟩
  · intro i
    change P.map (f i) v = x i
    calc P.map (f i) v = P.map (factorMap S i) (P.map c v) := (pm c (factorMap S i) v).symm
         _ = x i := hv ▸ proj i
  · intro w hw
    apply hu w
    apply (prod I S).injective
    funext i
    exact (pm c (factorMap S i) w).trans ((hw i).trans (proj i).symm)

end MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
