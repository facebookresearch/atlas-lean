/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierTowerModels
import MathlibExt.Algebra.HopfAlgebra.FiniteDual.Exactness
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # The geometric Cartier dual of a p-divisible group

Use the original division maps as transitions before applying finite Cartier duality. Their
factorization through multiplication determines the transition laws by cancellation. Duality
preserves the power map because the power of the identity in the coordinate Hopf algebra is
self-transpose. Finite-dual exactness gives the kernel and the flatness of the division map;
the level ranks agree with the original ones because dualizing preserves local rank.

Sources: Tate, *p-Divisible Groups* (1967); Scholze and Weinstein, *Moduli of p-divisible
groups*, arXiv:1211.6357v2, Sections 1–3.3.
-/

noncomputable section

namespace MathlibExt.GeometricCartierTower

open _root_.CategoryTheory
open _root_.AlgebraicGeometry
open MathlibExt
open MathlibExt.AlgebraicGeometry.PDivisibleGroupSchemes
open MathlibExt.AlgebraicGeometry.PDivisibleCartierTowerModels
open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

section Diagram

open _root_.Opposite
open MathlibExt.FiniteLocallyFreeCommAffineGroupSchemeCat
open scoped _root_.CategoryTheory.MonObj

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
  (G : PDivisibleGroup (Spec (.of R)) p)

private theorem divisionFactor {n m : ℕ} (h : n ≤ m) :
    divisionBetween (G := G) n m h ≫ G.levels.map (homOfLE h) =
      (𝟙 (G.levels.obj m)) ^ (p ^ (m - n)) := by
  suffices ∀ (k : ℕ) (e : m = k + n),
      (G.levels.map (homOfLE e.le) ≫ G.divide k n) ≫ G.levels.map (homOfLE h) =
        (𝟙 (G.levels.obj m)) ^ (p ^ k) from this _ (Nat.sub_add_cancel h).symm
  intro k e
  subst m
  change (G.levels.map (𝟙 (k + n)) ≫ G.divide k n) ≫ _ = _
  rw [G.levels.map_id, Category.id_comp]
  exact G.factor k n

private theorem divisionId (n : ℕ) : divisionBetween (G := G) n n le_rfl = 𝟙 _ := by
  simpa [homOfLE_refl] using divisionFactor p R G (le_refl n)

private theorem divisionComp {n m k : ℕ} (h : n ≤ m) (j : m ≤ k) :
    divisionBetween (G := G) m k j ≫ divisionBetween (G := G) n m h =
      divisionBetween (G := G) n k (h.trans j) := by
  have : IsClosedImmersion (G.levels.map (homOfLE (h.trans j))).left := G.closed (h.trans j)
  have : Mono (G.levels.map (homOfLE (h.trans j))) := Over.mono_of_mono_left _
  have hi : G.levels.map (homOfLE h) ≫ G.levels.map (homOfLE j) =
      G.levels.map (homOfLE (h.trans j)) := by rw [← G.levels.map_comp]; rfl
  apply (cancel_mono (G.levels.map (homOfLE (h.trans j)))).mp
  calc
    _ = (divisionBetween (G := G) m k j ≫
        (divisionBetween (G := G) n m h ≫ G.levels.map (homOfLE h))) ≫
          G.levels.map (homOfLE j) := by rw [← hi]; simp only [Category.assoc]
    _ = (divisionBetween (G := G) m k j ^ (p ^ (m - n))) ≫ G.levels.map (homOfLE j) := by
      rw [divisionFactor, MonObj.comp_pow, Category.comp_id]
    _ = ((𝟙 (G.levels.obj k)) ^ (p ^ (k - m))) ^ (p ^ (m - n)) := by
      rw [MonObj.pow_comp, divisionFactor]
    _ = (𝟙 (G.levels.obj k)) ^ (p ^ (k - n)) := by
      rw [← pow_mul, ← pow_add, show k - m + (m - n) = k - n by omega]
    _ = _ := (divisionFactor p R G (h.trans j)).symm

private theorem finiteDivisionId (n : ℕ) :
    finiteDivisionBetween (G := G) n n le_rfl = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  apply Grp.hom_ext
  exact divisionId p R G n

private theorem finiteDivisionComp {n m k : ℕ} (h : n ≤ m) (j : m ≤ k) :
    finiteDivisionBetween (G := G) m k j ≫ finiteDivisionBetween (G := G) n m h =
      finiteDivisionBetween (G := G) n k (h.trans j) := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  apply Grp.hom_ext
  exact divisionComp p R G h j

private def divisionDiagram : ℕ ⥤ (MathlibExt.FiniteLocallyFreeCommAffineGroupSchemeCat
    (.of R))ᵒᵖ where
  obj n := op (finiteLevel p R G n)
  map f := (finiteDivisionBetween (G := G) _ _ (leOfHom f)).op
  map_id n := congrArg Quiver.Hom.op (finiteDivisionId p R G n)
  map_comp f g := congrArg Quiver.Hom.op (finiteDivisionComp p R G (leOfHom f) (leOfHom g)).symm

private def dualLevels : ℕ ⥤ Over (Spec (.of R)) :=
  divisionDiagram p R G ⋙ cartierDualFunctor R ⋙ finiteForget R

end Diagram

section Retraction

private theorem existsRetraction (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [Module.Projective A B] : ∃ f : B →ₗ[A] A, f 1 = 1 := by
  let I : Ideal A := LinearMap.range (LinearMap.applyₗ (1 : B) : (B →ₗ[A] A) →ₗ[A] A)
  obtain ⟨s, hs⟩ := Module.Projective.out (R := A) (P := B)
  have h : (1 : B) ∈ I.map (algebraMap A B) := by
    rw [← hs (1 : B)]
    change ∑ b ∈ (s 1).support, (s 1) b • b ∈ I.map (algebraMap A B)
    apply Submodule.sum_mem
    intro b _
    rw [Algebra.smul_def]
    have hb : (s 1) b ∈ I := ⟨(Finsupp.lapply b).comp s, rfl⟩
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hb)
  have h' : (1 : A) ∈ (I.map (algebraMap A B)).comap (algebraMap A B) := by
    simpa only [Ideal.mem_comap, map_one] using h
  rw [I.comap_map_eq_self_of_faithfullyFlat] at h'
  exact h'

private theorem dualRestrictionSurjective (R A B : Type*) [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] [Module.Projective A B] :
    Function.Surjective (IsScalarTower.toAlgHom R A B).toLinearMap.dualMap := by
  obtain ⟨s, hs⟩ := existsRetraction A B
  intro f
  refine ⟨f.comp (s.restrictScalars R), ?_⟩
  ext x
  change f (s (algebraMap A B x)) = f x
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hs, smul_eq_mul, mul_one]

end Retraction

section Rank

open _root_.Opposite _root_.CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.FiniteCartierCharacterModels
open MathlibExt.FiniteLocallyFreeCommAffineGroupSchemeCat

private theorem rankDual (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (q : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (Module.Dual R M) q = Module.rankAtStalk (R := R) M q := by
  let S := q.asIdeal.primeCompl
  let A := Localization.AtPrime q.asIdeal
  let V := LocalizedModule S M
  have : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  let loc := IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S M)
    (Algebra.linearMap R A) A
  let e := (IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S (Module.Dual R M))
    loc).extendScalarsOfIsLocalization S A
  have : Module.Free A V := Module.free_of_flat_of_isLocalRing
  change Module.finrank A (LocalizedModule S (Module.Dual R M)) = Module.finrank A V
  exact e.finrank_eq.trans (Module.Free.chooseBasis A V).toDualEquiv.symm.finrank_eq

private theorem rankOverIso {S : Scheme} {X Y : Over S} [Flat Y.hom] [IsFinite Y.hom]
    (e : X ≅ Y) (q : S) : X.hom.finrank q = Y.hom.finrank q := by
  have h := congrFun (Scheme.Hom.finrank_comp_left_of_isIso e.hom.left Y.hom) q
  rwa [Over.w e.hom] at h

private theorem coordRank (R : Type) [CommRing R]
    (H : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)) (q : PrimeSpectrum R) :
    H.obj.obj.X.hom.finrank q = Module.rankAtStalk (R := R) (Coordinate R H) q := by
  let e := (Grp.forget _).mapIso (coordinateSchemeIso R H)
  exact (rankOverIso (Y := H.obj.obj.X) e q).symm.trans (finrank_hopfSpec R (Coordinate R H).obj q)

private theorem dualRank (R : Type) [CommRing R]
    (H : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)) (q : PrimeSpectrum R) :
    (cartierDual R H).obj.obj.X.hom.finrank q = H.obj.obj.X.hom.finrank q := by
  let K := Coordinate R H
  let L := FiniteLocallyFreeBicommutativeHopfAlgCat.dual K
  let e := (finiteForget R).mapIso
    (functorObjIso
      R (op L))
  calc
    _ = (((hopfSpec (.of R)).obj (op L.obj)).X.hom).finrank q :=
      (rankOverIso (Y := (cartierDual R H).obj.obj.X) e.symm q).symm
    _ = Module.rankAtStalk (R := R) L q := finrank_hopfSpec R L.obj q
    _ = Module.rankAtStalk (R := R) (Module.Dual R K) q :=
      congrFun (Module.rankAtStalk_eq_of_equiv (WithConv.linearEquiv R (Module.Dual R K))) q
    _ = Module.rankAtStalk (R := R) K q := rankDual R K q
    _ = _ := (coordRank R H q).symm

private theorem levelZero (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (G : PDivisibleGroup (Spec (.of R)) p) :
    Nonempty ((dualLevel p R G 0).obj.obj.X ≅ 𝟙_ (Over (Spec (.of R)))) := by
  let H := dualLevel p R G 0
  have : IsIso H.obj.obj.X.hom := (Scheme.Hom.isIso_iff_finrank_eq _).mpr (by
    funext q
    have h := (dualRank R (finiteLevel p R G 0) q).trans (G.rank 0 q)
    simpa only [Nat.zero_mul, pow_zero, Pi.one_apply] using h)
  exact ⟨Over.isoMk (asIso H.obj.obj.X.hom) (Category.comp_id _)⟩

end Rank

section Coordinates

open _root_.Opposite
open MathlibExt.AlgebraicGeometry.FiniteCartierCharacterModels
open MathlibExt.FiniteLocallyFreeCommAffineGroupSchemeCat
open MathlibExt.FiniteLocallyFreeBicommutativeHopfAlgCat

private abbrev E (R : Type) [CommRing R] :=
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R

private abbrev U (R : Type) [CommRing R] := finiteForget R ⋙ Over.forget _

private abbrev ringMap {R : Type} [CommRing R] {A B : FiniteLocallyFreeBicommutativeHopfAlgCat R}
    (f : A ⟶ B) := (toBialgHom f).toAlgHom.toRingHom

private theorem mapSpecIff (R : Type) [CommRing R] (P : MorphismProperty Scheme.{0}) [P.RespectsIso]
    {A B : FiniteLocallyFreeBicommutativeHopfAlgCat R} (f : A ⟶ B) :
    P ((U R).map ((E R).functor.map f.op)) ↔ P (Spec.map (CommRingCat.ofHom (ringMap f))) := by
  let T := Grp.forget (Over (Spec (.of R))) ⋙ Over.forget _
  let e := functorCompιIso R
  apply P.arrow_mk_iso_iff (Arrow.isoMk' _ _ (T.mapIso (e.app (op B))) (T.mapIso (e.app (op A))) ?_)
  have h := congrArg T.map (e.hom.naturality f.op).symm
  rw [T.map_comp, T.map_comp] at h
  exact h

private theorem coordIff (R : Type) [CommRing R] (P : MorphismProperty Scheme.{0}) [P.RespectsIso]
    {X Y : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)} (f : X ⟶ Y) :
    P ((U R).map f) ↔ P (Spec.map (CommRingCat.ofHom (ringMap (coordinateMap R X f)))) := by
  refine Iff.trans ?_ (mapSpecIff R P (coordinateMap R X f))
  symm
  let e := (E R).counitIso
  apply P.arrow_mk_iso_iff (Arrow.isoMk' _ _ ((U R).mapIso (e.app X)) ((U R).mapIso (e.app Y)) ?_)
  have h := congrArg ((U R).map) (e.hom.naturality f).symm
  rw [(U R).map_comp, (U R).map_comp] at h
  exact h

private theorem dualIff (R : Type) [CommRing R] (P : MorphismProperty Scheme.{0}) [P.RespectsIso]
    {X Y : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)} (f : X ⟶ Y) :
    P ((U R).map ((cartierDualFunctor R).map f.op)) ↔
      P (Spec.map (CommRingCat.ofHom (ringMap (dualMap (coordinateMap R X f))))) :=
  mapSpecIff R P (dualMap (coordinateMap R X f))

end Coordinates

section Morphisms

open _root_.Opposite
open MathlibExt.AlgebraicGeometry.FiniteCartierCharacterModels
open MathlibExt.FiniteLocallyFreeCommAffineGroupSchemeCat
open MathlibExt.FiniteLocallyFreeBicommutativeHopfAlgCat

private theorem dualMapEval {R : Type} [CommRing R]
    {A B : FiniteLocallyFreeBicommutativeHopfAlgCat R} (u : A ⟶ B)
    (φ : ConvolutionDual R B) (a : A) :
    (ringMap (dualMap u) φ).ofConv a = φ.ofConv (ringMap u a) :=
  ConvolutionDual.map_apply_apply R (toBialgHom u) φ a

private theorem finiteMorphism (R : Type) [CommRing R]
    {X Y : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)} (f : X ⟶ Y) :
        IsFinite ((U R).map f) := by
  let u := (toBialgHom (coordinateMap R X f)).toAlgHom
  apply (coordIff R (@IsFinite) f).mpr
  apply (IsFinite.SpecMap_iff _).mpr
  apply RingHom.Finite.of_comp_finite (f := algebraMap R (Coordinate R Y))
  change (u.toRingHom.comp (algebraMap R (Coordinate R Y))).Finite
  exact (congrArg RingHom.Finite u.comp_algebraMap).mpr (RingHom.finite_algebraMap.mpr
      inferInstance)

private theorem finitePresentationMorphism (R : Type) [CommRing R]
    {X Y : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)} (f : X ⟶ Y) :
    LocallyOfFinitePresentation ((U R).map f) := by
  let A := Coordinate R Y
  let B := Coordinate R X
  let u : A ⟶ B := coordinateMap R X f
  let v := ringMap u
  let : Algebra A B := v.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r =>
      ((toBialgHom u).toAlgHom.commutes r).symm
  have : Algebra.FinitePresentation R B := ((moduleProjective_iff_flat_and_finitePresentation R
      B).mp inferInstance).2
  apply (coordIff R (@LocallyOfFinitePresentation) f).mpr
  apply (LocallyOfFinitePresentation.SpecMap_iff _).mpr
  exact Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R A B

private theorem dualClosed (R : Type) [CommRing R]
    {X Y : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)} (f : X ⟶ Y)
    (h1 : Flat ((U R).map f)) (h2 : Surjective ((U R).map f))
    (h3 : LocallyOfFinitePresentation ((U R).map f)) :
    IsClosedImmersion ((U R).map ((cartierDualFunctor R).map f.op)) := by
  let A := Coordinate R Y
  let B := Coordinate R X
  let u : A ⟶ B := coordinateMap R X f
  let v := ringMap u
  let : Algebra A B := v.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r =>
      ((toBialgHom u).toAlgHom.commutes r).symm
  have : Module.Finite A B := (IsFinite.SpecMap_iff _).mp ((coordIff R (@IsFinite) f).mp
      (finiteMorphism R f))
  have : Module.FaithfullyFlat A B := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom v)).mp
    ⟨(coordIff R (@Flat) f).mp h1, (coordIff R (@Surjective) f).mp h2⟩
  have : Module.Projective A B := (moduleProjective_iff_flat_and_finitePresentation A B).mpr
    ⟨inferInstance, (LocallyOfFinitePresentation.SpecMap_iff _).mp ((coordIff R
        (@LocallyOfFinitePresentation) f).mp h3)⟩
  apply (dualIff R (@IsClosedImmersion) f).mpr
  apply IsClosedImmersion.spec_of_surjective
  intro φ
  obtain ⟨ψ, hψ⟩ := dualRestrictionSurjective R A B φ.ofConv
  refine ⟨WithConv.toConv ψ, WithConv.ofConv_injective ?_⟩
  ext a
  change (ringMap (dualMap u) (WithConv.toConv ψ)).ofConv a = φ.ofConv a
  rw [dualMapEval]
  exact DFunLike.congr_fun hψ a

private theorem dualSurjective (R : Type) [CommRing R]
    {X Y : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)} (f : X ⟶ Y)
    (h : IsClosedImmersion ((U R).map f)) : Surjective ((U R).map ((cartierDualFunctor R).map
        f.op)) := by
  let u := coordinateMap R X f
  let v := ringMap u
  let w := ringMap (dualMap u)
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom v)) :=
      (coordIff R (@IsClosedImmersion) f).mp h
  have hv : Function.Surjective v :=
    (RingHom.surjective_respectsIso.arrow_mk_iso_iff (arrowIsoΓSpecOfIsAffine (CommRingCat.ofHom
        v))).mpr
      (IsClosedImmersion.isAffine_surjective_of_isAffine _).2
  have hw : Function.Injective w := by
    intro x y H
    apply WithConv.ofConv_injective
    ext a
    obtain ⟨b, rfl⟩ := hv a
    exact (dualMapEval u x b).symm.trans ((congrArg
      (fun z => (WithConv.ofConv z : Module.Dual R (Coordinate R Y)) b) H).trans (dualMapEval u y
          b))
  have hfin : w.Finite := (IsFinite.SpecMap_iff _).mp ((dualIff R (@IsFinite) f).mp
    (finiteMorphism R ((cartierDualFunctor R).map f.op)))
  apply (dualIff R (@Surjective) f).mpr
  exact ⟨hfin.to_isIntegral.comap_surjective hw⟩

end Morphisms

section Transitions

open _root_.CategoryTheory.Limits _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj

private theorem betweenProp (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (G : PDivisibleGroup (Spec (.of R)) p) (P : MorphismProperty Scheme.{0})
    (prop : ∀ d n, P (G.divide d n).left) {n m : ℕ} (h : n ≤ m) :
    P (divisionBetween (G := G) n m h).left := by
  suffices ∀ d (e : m = d + n), P (G.levels.map (homOfLE e.le) ≫ G.divide d n).left
    from this _ (Nat.sub_add_cancel h).symm
  intro d e
  subst m
  change P (G.levels.map (𝟙 (d + n)) ≫ G.divide d n).left
  rw [G.levels.map_id, Category.id_comp]
  exact prop _ _

private theorem transitionClosed (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (G : PDivisibleGroup (Spec (.of R)) p) {n m : ℕ} (h : n ≤ m) :
    IsClosedImmersion ((finiteForget R).map (dualTransition p R G n m h)).left :=
  dualClosed R (finiteDivisionBetween (G := G) n m h)
    (betweenProp p R G (@Flat) G.divide_flat h)
    (betweenProp p R G (@Surjective) (fun d n => ⟨G.divide_surjective d n⟩) h)
    (betweenProp p R G (@LocallyOfFinitePresentation) G.divide_presentation h)

end Transitions

section PowerPairing

open _root_.Opposite WithConv
open scoped TensorProduct _root_.Coalgebra _root_.CategoryTheory.MonObj
open MathlibExt.FiniteLocallyFreeBicommutativeHopfAlgCat
open MathlibExt.FiniteLocallyFreeCommAffineGroupSchemeCat
open MathlibExt.AlgebraicGeometry.FiniteCartierCharacterModels

private abbrev linPow (R A : Type) [CommRing R] [CommRing A] [Bialgebra R A] (n : ℕ) : A →ₗ[R] A :=
  (toConv (LinearMap.id : A →ₗ[R] A) ^ n).ofConv

private theorem linPowSucc (R A : Type) [CommRing R] [CommRing A] [Bialgebra R A]
    (n : ℕ) (a : A) : linPow R A (n + 1) a =
      ∑ i ∈ (ℛ R a).index, linPow R A n ((ℛ R a).left i) * (ℛ R a).right i := by
  unfold linPow
  rw [pow_succ]
  exact (ℛ R a).convMul_apply _ _

private theorem dualReprMul {R A : Type} [CommRing R] [CommRing A] [Bialgebra R A]
    [Module.Finite R A] [Module.Projective R A] (φ : ConvolutionDual R A) (a b : A) :
    φ.ofConv (a * b) = ∑ j ∈ (ℛ R φ).index, ((ℛ R φ).left j).ofConv a * ((ℛ R φ).right j).ofConv
        b := by
  rw [← ConvolutionDual.dualDistribEquiv_comul_apply R A, ← (ℛ R φ).eq]
  simp only [map_sum, LinearMap.sum_apply, ConvolutionDual.dualDistribEquiv_tmul_apply]

private theorem sumEval {R A Idx : Type} [CommRing R] [CommRing A] [Algebra R A]
    (s : Finset Idx) (f : Idx → ConvolutionDual R A) (a : A) :
    (∑ j ∈ s, f j).ofConv a = ∑ j ∈ s, (f j).ofConv a :=
  map_sum ((LinearMap.applyₗ a : Module.Dual R A →ₗ[R] R).comp (WithConv.linearEquiv R
      _).toLinearMap) f s

private theorem powerTranspose (R A : Type) [CommRing R] [CommRing A] [Bialgebra R A]
    [Coalgebra.IsCocomm R A] [Module.Finite R A] [Module.Projective R A] (n : ℕ) :
    ∀ (φ : ConvolutionDual R A) (a : A),
      (linPow R (ConvolutionDual R A) n φ).ofConv a = φ.ofConv (linPow R A n a) := by
  induction n with
  | zero =>
    intro φ a
    change (algebraMap R (ConvolutionDual R A) (Coalgebra.counit φ)).ofConv a =
      φ.ofConv (algebraMap R A (Coalgebra.counit a))
    rw [ConvolutionDual.counit_apply, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one,
      map_smul, smul_eq_mul]
    change φ.ofConv 1 * (1 : ConvolutionDual R A).ofConv a = _
    rw [LinearMap.ofConv_one_eq_counit, mul_comm]
  | succ n ih =>
    intro φ a
    rw [linPowSucc, linPowSucc, sumEval, map_sum]
    calc
      _ = ∑ j ∈ (ℛ R φ).index, ∑ i ∈ (ℛ R a).index,
          ((ℛ R φ).left j).ofConv (linPow R A n ((ℛ R a).left i)) *
            ((ℛ R φ).right j).ofConv ((ℛ R a).right i) := by
        apply Finset.sum_congr rfl
        intro j _
        exact ((ℛ R a).convMul_apply _ _).trans (Finset.sum_congr rfl fun i _ =>
          congrArg (· * _) (ih ((ℛ R φ).left j) ((ℛ R a).left i)))
      _ = ∑ i ∈ (ℛ R a).index, ∑ j ∈ (ℛ R φ).index,
          ((ℛ R φ).left j).ofConv (linPow R A n ((ℛ R a).left i)) *
            ((ℛ R φ).right j).ofConv ((ℛ R a).right i) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => (dualReprMul φ _ _).symm

private abbrev hopfPower {R : Type} [CommRing R] (A : FiniteLocallyFreeBicommutativeHopfAlgCat R)
    (n : ℕ) : A ⟶ A := ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
      ((toConv (BialgHom.id R A)) ^ n).ofConv)

private theorem hopfPowerVal {R : Type} [CommRing R] (A : FiniteLocallyFreeBicommutativeHopfAlgCat
    R)
    (n : ℕ) (a : A) : toBialgHom (hopfPower A n) a = linPow R A n a :=
  congrArg (fun f : WithConv (A →ₗ[R] A) => f.ofConv a)
    (BialgHom.toLinearMap_convPow (toConv (BialgHom.id R A)) n)

private theorem dualHopfPower {R : Type} [CommRing R] (A : FiniteLocallyFreeBicommutativeHopfAlgCat
    R)
    (n : ℕ) : dualMap (hopfPower A n) = hopfPower (dual A) n := by
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
  ext φ a
  exact (ConvolutionDual.map_apply_apply R (toBialgHom (hopfPower A n)) φ a).trans
    ((congrArg φ.ofConv (hopfPowerVal A n a)).trans ((powerTranspose R A n φ a).symm.trans
      (congrArg (fun z : ConvolutionDual R A => z.ofConv a) (hopfPowerVal (dual A) n φ).symm)))

end PowerPairing

section PowerOnSchemes

open _root_.Opposite WithConv
open scoped _root_.CategoryTheory.MonObj
open MathlibExt.FiniteLocallyFreeBicommutativeHopfAlgCat
open MathlibExt.FiniteLocallyFreeCommAffineGroupSchemeCat
open MathlibExt.AlgebraicGeometry.FiniteCartierCharacterModels

private abbrev raw (R : Type) [CommRing R] :=
  (finiteLocallyFreeCommAffineGroupSchemeProperty (.of R)).ι ⋙ (affineGroupSchemeProperty (.of R)).ι

private theorem powConjugate {S : Scheme.{0}} {X Y : Grp (Over S)}
    (e : X ≅ Y) (f : X ⟶ X) (g : Y ⟶ Y) (w : f ≫ e.hom = e.hom ≫ g) (n : ℕ) :
    f.hom.hom = (𝟙 X.X) ^ n ↔ g.hom.hom = (𝟙 Y.X) ^ n := by
  let t := (Grp.forget (Over S)).mapIso e
  have h : f.hom.hom ≫ t.hom = t.hom ≫ g.hom.hom := congrArg (Grp.forget (Over S)).map w
  have z : ((𝟙 X.X) ^ n) ≫ t.hom = t.hom ≫ ((𝟙 Y.X) ^ n) := by
    change ((𝟙 X.X) ^ n) ≫ e.hom.hom.hom = e.hom.hom.hom ≫ ((𝟙 Y.X) ^ n)
    rw [MonObj.pow_comp, MonObj.comp_pow, Category.id_comp, Category.comp_id]
  constructor
  · intro hf
    apply (cancel_epi t.hom).mp
    rw [← h, hf, z]
  · intro hg
    apply (cancel_mono t.hom).mp
    exact h.trans ((congrArg (fun k : Y.X ⟶ Y.X => t.hom ≫ k) hg).trans z.symm)

private theorem specPower {R : Type} [CommRing R]
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat R) (n : ℕ) :
    ((hopfSpec (.of R)).map (hopfPower A n).hom.op).hom.hom =
      (𝟙 ((hopfSpec (.of R)).obj (op A.obj)).X) ^ n := by
  let e := Spec.mapMulEquiv (R := R) (S := A) (T := A)
  let idA := toConv (AlgHom.id R A)
  have h : e idA = 𝟙 _ := by
    ext1
    exact Spec.map_id _
  have hp := _root_.map_pow e idA n
  rw [h] at hp
  have ht := BialgHom.toAlgHom_convPow (toConv (BialgHom.id R A)) n
  exact (congrArg e ht).trans hp

private theorem realizedPower {R : Type} [CommRing R]
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat R) (f : A ⟶ A) (n : ℕ) :
    (finiteForget R).map ((E R).functor.map f.op) =
        (𝟙 ((E R).functor.obj (op A)).obj.obj.X) ^ n ↔ f = hopfPower A n := by
  let e := functorCompιIso R
  have w := powConjugate (e.app (op A)) ((raw R).map ((E R).functor.map f.op))
    ((hopfSpec (.of R)).map f.hom.op) (e.hom.naturality f.op) n
  refine w.trans ⟨?_, ?_⟩
  · intro h
    have e' : (hopfSpec (.of R)).map f.hom.op = (hopfSpec (.of R)).map (hopfPower A n).hom.op :=
      Grp.hom_ext _ _ (h.trans (specPower A n).symm)
    have : (hopfSpec (.of R)).Faithful := (hopfSpec.fullyFaithful (R := CommRingCat.of R)).faithful
    apply ObjectProperty.hom_ext
    exact Quiver.Hom.op_inj ((hopfSpec (.of R)).map_injective e')
  · rintro rfl
    exact specPower A n

private theorem coordinatePower {R : Type} [CommRing R]
    (X : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)) (f : X ⟶ X) (n : ℕ) :
    (finiteForget R).map f = (𝟙 X.obj.obj.X) ^ n ↔ coordinateMap R X f = hopfPower _ n := by
  let e := (E R).counitIso
  let c := (raw R).mapIso (e.app X)
  have h := congrArg (raw R).map (e.hom.naturality f)
  rw [(raw R).map_comp, (raw R).map_comp] at h
  have w := powConjugate c ((raw R).map ((E R).functor.map (coordinateMap R X f).op))
    ((raw R).map f) h n
  exact w.symm.trans (realizedPower (Coordinate R X) (coordinateMap R X f) n)

private theorem dualPower {R : Type} [CommRing R]
    (X : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)) (f : X ⟶ X) (n : ℕ)
    (h : (finiteForget R).map f = (𝟙 X.obj.obj.X) ^ n) :
    (finiteForget R).map ((cartierDualFunctor R).map f.op) = (𝟙 (cartierDual R X).obj.obj.X) ^ n :=
  (realizedPower (dual (Coordinate R X)) (dualMap (coordinateMap R X f)) n).mpr
    ((congrArg dualMap ((coordinatePower X f n).mp h)).trans (dualHopfPower _ n))

private theorem divisionFactorization (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (G : PDivisibleGroup (Spec (.of R)) p) (n m : ℕ) :
    (finiteForget R).map (dualDivision p R G n m) ≫
      (finiteForget R).map (dualTransition p R G m (n + m) (Nat.le_add_left m n)) =
      multiply (Spec (.of R)) (dualLevel p R G (n + m)).obj.obj.X (p ^ n) := by
  let h := Nat.le_add_left m n
  let f := finiteDivisionBetween (G := G) m (n + m) h ≫ finiteInclusion (G := G) m (n + m) h
  have src : (finiteForget R).map f = (𝟙 (G.levels.obj (n + m))) ^ (p ^ n) := by
    change divisionBetween m (n + m) h ≫ G.levels.map (homOfLE h) = _
    simpa only [Nat.add_sub_cancel_right] using divisionFactor p R G h
  unfold dualDivision dualTransition
  rw [← (finiteForget R).map_comp, ← (cartierDualFunctor R).map_comp]
  exact dualPower (finiteLevel p R G (n + m)) f (p ^ n) src

end PowerOnSchemes

section Kernels

open _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj

private theorem kernelMono {S : Scheme.{0}} {K X Y Z : Over S} [GrpObj Y] [GrpObj Z]
    (i : K ⟶ X) (q : X ⟶ Y) (j : Y ⟶ Z) [IsMonHom j] [Mono j] :
    IsPullback i (toUnit K) (q ≫ j) η[Z] ↔ IsPullback i (toUnit K) q η[Y] := by
  have bottom : IsPullback η[Y] (𝟙 (𝟙_ (Over S))) j η[Z] :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  constructor
  · intro h
    apply IsPullback.of_bot (v₂₁ := 𝟙 _) (v₂₂ := j) ?_ ?_ bottom
    · simpa only [Category.comp_id] using h
    · apply (cancel_mono j).mp
      simpa only [Category.assoc, IsMonHom.one_hom] using h.w
  · intro h
    simpa only [Category.comp_id] using h.paste_vert bottom

private theorem sourceKernel (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (G : PDivisibleGroup (Spec (.of R)) p) (n m : ℕ) :
    IsPullback (G.levels.map (homOfLE (Nat.le_add_right n m))) (toUnit (G.levels.obj n))
      (G.divide n m) η[G.levels.obj m] := by
  let j := G.levels.map (homOfLE (Nat.le_add_left m n))
  have : IsClosedImmersion j.left := G.closed _
  have : Mono j := Over.mono_of_mono_left _
  apply (kernelMono _ _ j).mp
  rw [show G.divide n m ≫ j = _ from G.factor n m]
  exact G.kernel n m

private theorem dualKernelIff (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (G : PDivisibleGroup (Spec (.of R)) p) (n m : ℕ) :
    IsPullback ((finiteForget R).map (dualTransition p R G n (n + m) (Nat.le_add_right n m)))
      (toUnit (dualLevel p R G n).obj.obj.X)
      (multiply (Spec (.of R)) (dualLevel p R G (n + m)).obj.obj.X (p ^ n))
      η[(dualLevel p R G (n + m)).obj.obj.X] ↔
    IsPullback ((finiteForget R).map (dualTransition p R G n (n + m) (Nat.le_add_right n m)))
      (toUnit (dualLevel p R G n).obj.obj.X) ((finiteForget R).map (dualDivision p R G n m))
      η[(dualLevel p R G m).obj.obj.X] := by
  let j : (dualLevel p R G m).obj.obj.X ⟶ (dualLevel p R G (n + m)).obj.obj.X :=
    (finiteForget R).map (dualTransition p R G m (n + m) (Nat.le_add_left m n))
  have : IsMonHom j := inferInstanceAs (IsMonHom (dualTransition p R G m (n + m) _).hom.hom.hom.hom)
  have : IsClosedImmersion j.left := transitionClosed p R G _
  have : Mono j := Over.mono_of_mono_left _
  rw [← divisionFactorization p R G n m]
  exact kernelMono _ _ j

end Kernels

section CoordinateFibers

open _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.AlgebraicGeometry.FiniteCartierCharacterModels
open MathlibExt.FiniteLocallyFreeBicommutativeHopfAlgCat
open _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory.MonObj

private abbrev specObj {R : Type} [CommRing R] (X : FiniteLocallyFreeCommAffineGroupSchemeCat
    (.of R)) :=
  (hopfSpec (.of R)).obj (op (Coordinate R X).obj)

private abbrev specMap {R : Type} [CommRing R] {X Y : FiniteLocallyFreeCommAffineGroupSchemeCat
    (.of R)}
    (f : X ⟶ Y) : specObj X ⟶ specObj Y := (hopfSpec (.of R)).map (coordinateMap R X f).hom.op

private abbrev coordIso {R : Type} [CommRing R] (X : FiniteLocallyFreeCommAffineGroupSchemeCat
    (.of R)) :
    X.obj.obj ≅ specObj X :=
  (raw R).mapIso ((E R).counitIso.app X).symm ≪≫
    (functorCompιIso R).app
      (op (Coordinate R X))

private theorem coordNat {R : Type} [CommRing R] {X Y : FiniteLocallyFreeCommAffineGroupSchemeCat
    (.of R)}
    (f : X ⟶ Y) : (raw R).map f ≫ (coordIso Y).hom = (coordIso X).hom ≫ specMap f := by
  let t := raw R
  let e := (E R).counitIso
  let a := functorCompιIso R
  have h₁ := congrArg t.map (e.inv.naturality f)
  rw [t.map_comp, t.map_comp] at h₁
  have h₂ := a.hom.naturality (coordinateMap R X f).op
  calc
    _ = (t.map f ≫ t.map (e.inv.app Y)) ≫ a.hom.app (op (Coordinate R Y)) :=
        (Category.assoc _ _ _).symm
    _ = (t.map (e.inv.app X) ≫ t.map ((E R).functor.map (coordinateMap R X f).op)) ≫ _ :=
      congrArg (fun k => k ≫ _) h₁
    _ = _ := (Category.assoc _ _ _).trans ((congrArg (fun k => t.map (e.inv.app X) ≫ k) h₂).trans
      (Category.assoc _ _ _).symm)

private abbrev reg {R : Type} [CommRing R] {X Y : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)}
    (f : X ⟶ Y) := CommRingCat.ofHom (ringMap (coordinateMap R X f))

private abbrev eps {R : Type} [CommRing R] (X : FiniteLocallyFreeCommAffineGroupSchemeCat
    (.of R)) :=
  CommRingCat.ofHom (Bialgebra.counitAlgHom R (Coordinate R X)).toRingHom

private abbrev unitAlg {R : Type} [CommRing R] (X : FiniteLocallyFreeCommAffineGroupSchemeCat
    (.of R)) :=
  CommRingCat.ofHom (algebraMap R (Coordinate R X))

private theorem coordFiberIff {R : Type} [CommRing R] {K X Y :
    FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)}
    (i : K ⟶ X) (q : X ⟶ Y) :
    IsPullback (i.hom.hom.hom.hom) (toUnit K.obj.obj.X) q.hom.hom.hom.hom η[Y.obj.obj.X] ↔
      IsPushout (reg q) (eps Y) (reg i) (unitAlg K) := by
  let T := Grp.forget (Over (Spec (.of R))) ⋙ Over.forget _
  let eo := fun (H : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)) => T.mapIso (coordIso H)
  have nat {K' X' : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)} (g : K' ⟶ X') :
      g.hom.hom.hom.hom.left ≫ (eo X').hom = (eo K').hom ≫ Spec.map (reg g) := by
    have h := congrArg T.map (coordNat g)
    rw [T.map_comp, T.map_comp] at h
    exact h
  have hw : (toUnit K.obj.obj.X).left ≫ 𝟙 _ = (eo K).hom ≫ Spec.map (unitAlg K) := by
    exact (Category.comp_id _).trans (Over.w ((Grp.forget _).map (coordIso K).hom)).symm
  have he : η[Y.obj.obj.X].left ≫ (eo Y).hom = (𝟙 _) ≫ Spec.map (eps Y) := by
    rw [Category.id_comp]
    exact congrArg Over.Hom.left (IsMonHom.one_hom (coordIso Y).hom.hom.hom)
  let F := Over.forget (Spec (.of R))
  constructor
  · intro h
    have h' := (h.map F).of_iso (eo K) (eo X) (Iso.refl _) (eo Y) (nat i) hw (nat q) he
    apply IsPullback.op_iff.mp
    apply IsPullback.of_map_of_faithful Scheme.Spec
    exact h'.flip
  · intro h
    have h' := (h.op.map Scheme.Spec).flip
    apply IsPullback.of_map_of_faithful F
    exact h'.of_iso' (eo K) (eo X) (Iso.refl _) (eo Y) (nat i).symm hw.symm (nat q).symm he.symm

end CoordinateFibers

section DualSequence

open _root_.CategoryTheory.Limits _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.Opposite
open MathlibExt.AlgebraicGeometry.FiniteCartierCharacterModels
open MathlibExt.FiniteLocallyFreeBicommutativeHopfAlgCat
open MathlibExt.FiniteLocallyFreeCommAffineGroupSchemeCat
open scoped _root_.CategoryTheory.MonObj

private def hopfRings (R : Type) [CommRing R] : FiniteLocallyFreeBicommutativeHopfAlgCat R ⥤
    CommRingCat where
  obj A := .of A
  map f := CommRingCat.ofHom (ringMap f)
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem dualExact {R : Type} [CommRing R]
    {K X Y : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)} (i : K ⟶ X) (q : X ⟶ Y)
    (hf : IsPullback i.hom.hom.hom.hom (toUnit K.obj.obj.X) q.hom.hom.hom.hom η[Y.obj.obj.X])
    (fl : Flat ((U R).map q)) (surj : Surjective ((U R).map q))
    (closed : IsClosedImmersion ((U R).map i)) :
    IsPullback (((cartierDualFunctor R).map q.op).hom.hom.hom.hom) (toUnit (cartierDual R
        Y).obj.obj.X)
      (((cartierDualFunctor R).map i.op).hom.hom.hom.hom) η[(cartierDual R K).obj.obj.X] ∧
      Flat ((U R).map ((cartierDualFunctor R).map i.op)) := by
  let A := Coordinate R Y
  let B := Coordinate R X
  let u : A ⟶ B := coordinateMap R X q
  let v := ringMap u
  let : Algebra A B := v.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r =>
      ((toBialgHom u).toAlgHom.commutes r).symm
  have : Module.Finite A B := (IsFinite.SpecMap_iff _).mp ((coordIff R (@IsFinite) q).mp
      (finiteMorphism R q))
  have : Module.FaithfullyFlat A B := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom v)).mp
    ⟨(coordIff R (@Flat) q).mp fl, (coordIff R (@Surjective) q).mp surj⟩
  have : Module.Projective A B := (moduleProjective_iff_flat_and_finitePresentation A B).mpr
    ⟨inferInstance, (LocallyOfFinitePresentation.SpecMap_iff _).mp ((coordIff R
        (@LocallyOfFinitePresentation) q).mp
      (finitePresentationMorphism R q))⟩
  obtain ⟨s, hs⟩ := existsRetraction A B
  let π := toBialgHom (coordinateMap R K i)
  have : IsClosedImmersion (Spec.map (reg i)) := (coordIff R (@IsClosedImmersion) i).mp closed
  have hπ : Function.Surjective π :=
    (RingHom.surjective_respectsIso.arrow_mk_iso_iff (arrowIsoΓSpecOfIsAffine (reg i))).mpr
      (IsClosedImmersion.isAffine_surjective_of_isAffine _).2
  obtain ⟨h, hflat⟩ := MathlibExt.FiniteCartierDuality.dualFiberAndFlat (toBialgHom u) π
    ((coordFiberIff i q).mp hf) hπ (fun _ => rfl) s hs
  refine ⟨?_, (dualIff R (@Flat) i).mpr (Flat.SpecMap_iff.mpr hflat)⟩
  apply (coordFiberIff _ _).mpr
  let e := coordinateHopfAlgebraCartierDualNatIso R
  let F := hopfRings R
  let c (H : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)) := F.mapIso (e.app H)
  refine h.of_iso' (c K) (c X) (Iso.refl _) (c Y) ?_ ?_ ?_ ?_
  · have hw := congrArg F.map (e.hom.naturality i).symm
    rw [F.map_comp, F.map_comp] at hw
    exact hw
  · ext a
    exact DFunLike.congr_fun (BialgHom.counitAlgHom_comp (toBialgHom (e.app K).hom)) a
  · have hw := congrArg F.map (e.hom.naturality q).symm
    rw [F.map_comp, F.map_comp] at hw
    exact hw
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact ((toBialgHom (e.app Y).hom).toAlgHom.commutes r).symm

private theorem complementaryFiber (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (G : PDivisibleGroup (Spec (.of R)) p) (m n k : ℕ) (e : k = m + n) :
    IsPullback (G.levels.map (homOfLE (show m ≤ k by omega))) (toUnit (G.levels.obj m))
      (divisionBetween (G := G) n k (by omega)) η[G.levels.obj n] := by
  subst k
  let h := Nat.le_add_left n m
  have : IsClosedImmersion (G.levels.map (homOfLE h)).left := G.closed h
  have : Mono (G.levels.map (homOfLE h)) := Over.mono_of_mono_left _
  have eq : divisionBetween (G := G) n (m + n) h = G.divide m n := by
    apply (cancel_mono (G.levels.map (homOfLE h))).mp
    exact (divisionFactor p R G h).trans ((by rw [Nat.add_sub_cancel_right] :
      (𝟙 (G.levels.obj (m + n))) ^ (p ^ (m + n - n)) = (𝟙 _) ^ (p ^ m)).trans (G.factor m n).symm)
  rw [eq]
  exact sourceKernel p R G m n

private theorem dualLevelExact (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (G : PDivisibleGroup (Spec (.of R)) p) (n m : ℕ) :
    IsPullback ((finiteForget R).map (dualTransition p R G n (n + m) (Nat.le_add_right n m)))
      (toUnit (dualLevel p R G n).obj.obj.X) ((finiteForget R).map (dualDivision p R G n m))
      η[(dualLevel p R G m).obj.obj.X] ∧ Flat ((finiteForget R).map (dualDivision p R G n
          m)).left :=
  dualExact (finiteInclusion (G := G) m (n + m) (Nat.le_add_left m n))
    (finiteDivisionBetween (G := G) n (n + m) (Nat.le_add_right n m))
    (complementaryFiber p R G m n (n + m) (Nat.add_comm n m))
    (betweenProp p R G (@Flat) G.divide_flat (Nat.le_add_right n m))
    (betweenProp p R G (@Surjective) (fun a b => ⟨G.divide_surjective a b⟩) (Nat.le_add_right n m))
    (G.closed (Nat.le_add_left m n))

end DualSequence

end MathlibExt.GeometricCartierTower

namespace WantedExt.AlgebraicGeometry.PDivisibleCartierTower

open _root_.AlgebraicGeometry _root_.CategoryTheory MathlibExt
open MathlibExt.AlgebraicGeometry.PDivisibleGroupSchemes
open MathlibExt.AlgebraicGeometry.PDivisibleCartierTowerModels
open MathlibExt.GeometricCartierTower
open scoped _root_.CategoryTheory.MonObj

/-- **The Cartier dual of a p-divisible group.** For a prime $p$, a commutative ring $R$ and a
$p$-divisible group $G$ over $\operatorname{Spec} R$, there is a $p$-divisible group $G^∨$ over
$\operatorname{Spec} R$ with isomorphisms $G^∨[p^n] ≅ G[p^n]^∨$ to the Cartier duals of the levels
of $G$, under which the inclusions of $G^∨$ correspond to the duals of the division maps of $G$, and
the division maps of $G^∨$ to the duals of the inclusions of $G$ (`CartierDualTower`). -/
public def geometricCartierDualTower
    (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (G : PDivisibleGroup (Spec (.of R)) p) : CartierDualTower p R G := by
  let H : PDivisibleGroup (Spec (.of R)) p := {
    levels := dualLevels p R G
    group := fun n => (dualLevel p R G n).obj.obj.grp
    commutative := fun n => ((finiteLocallyFreeCommAffineGroupSchemeProperty_iff _ _).mp
      (dualLevel p R G n).property).2.2.2
    finite := fun n => ((finiteLocallyFreeCommAffineGroupSchemeProperty_iff _ _).mp
      (dualLevel p R G n).property).1
    flat := fun n => ((finiteLocallyFreeCommAffineGroupSchemeProperty_iff _ _).mp
      (dualLevel p R G n).property).2.1
    presentation := fun n => ((finiteLocallyFreeCommAffineGroupSchemeProperty_iff _ _).mp
      (dualLevel p R G n).property).2.2.1
    height := G.height
    rank := fun n q => (dualRank R (finiteLevel p R G n) q).trans (G.rank n q)
    zero := levelZero p R G
    transition_group := fun {n m} h => inferInstanceAs (IsMonHom (dualTransition p R G n m
        h).hom.hom.hom.hom)
    closed := fun h => transitionClosed p R G h
    kernel := fun n m => (dualKernelIff p R G n m).mpr (dualLevelExact p R G n m).1
    divide := fun n m => (finiteForget R).map (dualDivision p R G n m)
    divide_group := fun n m => inferInstanceAs (IsMonHom (dualDivision p R G n m).hom.hom.hom.hom)
    factor := divisionFactorization p R G
    divide_finite := fun n m => finiteMorphism R (dualDivision p R G n m)
    divide_flat := fun n m => (dualLevelExact p R G n m).2
    divide_presentation := fun n m => finitePresentationMorphism R (dualDivision p R G n m)
    divide_surjective := fun n m => (dualSurjective R
      (finiteInclusion (G := G) m (n + m) (Nat.le_add_left m n)) (G.closed _)).1 }
  exact { group := H
          finiteIso := fun n => Iso.refl _
          inclusions := fun n m h => by
            change dualTransition p R G n m h ≫ 𝟙 _ = 𝟙 _ ≫ dualTransition p R G n m h
            rw [Category.comp_id, Category.id_comp]
          divisions := fun n m => by
            change dualDivision p R G n m ≫ 𝟙 _ = 𝟙 _ ≫ dualDivision p R G n m
            rw [Category.comp_id, Category.id_comp] }

end WantedExt.AlgebraicGeometry.PDivisibleCartierTower
