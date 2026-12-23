/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicStandardSchemes
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Standard affine, torus and simplex schemes for motivic cycles

Let `k` be a field and let `P` be a system of products of smooth `k`-schemes. This module constructs
`motivic_standard_schemes`, which consists of the following smooth `k`-schemes and maps:

* the affine spaces with their origins, the open complements of the origins and the coordinate
  projections, which identify the affine space of dimension `q + r` with the product in `P` of those
  of dimensions `q` and `r`;
* the split tori with the insertions of a unit, where the torus of dimension zero is isomorphic to
  the unit of `P`;
* the algebraic simplices with all their simplicial structure maps, where the simplex of dimension
  zero is isomorphic to the unit of `P`.

The ring maps of the simplices and of the unit insertions are `motivic_simplex_ring_maps` and
`motivic_torus_unit_ring_maps`.

Source: derived here. The sources of the definitions are listed in
`MathlibExt.AlgebraicGeometry.MotivicStandardSchemes`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
open MathlibExt.AlgebraicGeometry.FiniteTransferProductModels
open MathlibExt.AlgebraicGeometry.MotivicStandardSchemes

/-! ### Coordinate rings -/

section Rings

variable (k : Type) [Field k]

private instance smooth_self : Algebra.Smooth k k := {}

private instance smooth_affineRing (q : ℕ) : Algebra.Smooth k (affineRing k q) := {}

/-- The next torus ring is the ring of Laurent polynomials over the previous one. -/
private instance smooth_torusRing : ∀ q : ℕ, Algebra.Smooth k (torusRing k q)
  | 0 => .of_equiv (AddMonoidAlgebra.uniqueAlgEquiv k (Fin 0 → ℤ)).symm
  | q + 1 => by
    let R := torusRing k q
    have : Algebra.Smooth k R := smooth_torusRing q
    have : Algebra.Smooth R (Polynomial R) := {}
    have : Algebra.Smooth (Polynomial R) (LaurentPolynomial R) :=
      .of_isLocalization_Away (Polynomial.X : Polynomial R)
    have : IsScalarTower R (Polynomial R) (LaurentPolynomial R) :=
      .of_algebraMap_eq fun r => (Polynomial.toLaurent_C r).symm
    have : Algebra.Smooth R (LaurentPolynomial R) := .comp R (Polynomial R) _
    have : Algebra.Smooth k (LaurentPolynomial R) := .comp k R _
    exact .of_equiv ((AddMonoidAlgebra.curryAlgEquiv k).symm.trans
      (AddMonoidAlgebra.domCongr k k (Fin.consLinearEquiv ℤ fun _ => ℤ).toAddEquiv))

private theorem sum_simplexVariable (n : ℕ) : ∑ i, simplexVariable k n i = 1 := by
  have h : Ideal.Quotient.mk (simplexRelation k n) (∑ i, MvPolynomial.X i) = 1 :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
  simpa [simplexVariable] using h

variable {n : ℕ} {A : Type} [CommRing A] [Algebra k A]

/-- The map from a simplex ring that sends the coordinates to given elements with sum one. -/
private def simplexLift (x : Fin (n + 1) → A) (hx : ∑ i, x i = 1) : simplexRing k n →ₐ[k] A :=
  Ideal.Quotient.liftₐ (simplexRelation k n) (MvPolynomial.aeval x) fun _ ha =>
    (Ideal.span_singleton_le_iff_mem (RingHom.ker (MvPolynomial.aeval x))).mpr (by simp [hx]) ha

private theorem simplexLift_variable (x : Fin (n + 1) → A) (hx : ∑ i, x i = 1)
    (i : Fin (n + 1)) : simplexLift k x hx (simplexVariable k n i) = x i :=
  MvPolynomial.aeval_X x i

variable {k}

private theorem simplexRing_algHom_ext {f g : simplexRing k n →ₐ[k] A}
    (h : ∀ i, f (simplexVariable k n i) = g (simplexVariable k n i)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

private theorem simplexRingMaps_id (S : SimplexRingMaps k) (n : SimplexCategory) :
    S.map (𝟙 n) = .id k _ :=
  simplexRing_algHom_ext fun j => by simp [S.variable_eq]

private theorem simplexRingMaps_comp (S : SimplexRingMaps k) {l m n : SimplexCategory}
    (a : l ⟶ m) (b : m ⟶ n) : S.map (a ≫ b) = (S.map a).comp (S.map b) := by
  refine simplexRing_algHom_ext fun j => ?_
  simp only [AlgHom.comp_apply, S.variable_eq, map_sum, apply_ite (S.map a), map_zero,
    Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (a.toOrderHom i)] <;> simp +contextual [eq_comm]

variable (k)

/-- The relation of a simplex ring eliminates its first coordinate. -/
private def simplexEquiv (n : ℕ) : affineRing k n ≃ₐ[k] simplexRing k n :=
  .ofAlgHom (MvPolynomial.aeval fun j : Fin n => simplexVariable k n j.succ)
    (simplexLift k (Fin.cons (1 - ∑ j, .X j) MvPolynomial.X) (by simp [Fin.sum_univ_succ]))
    (simplexRing_algHom_ext fun i => by
      rw [AlgHom.comp_apply, simplexLift_variable]
      cases i using Fin.cases with
      | zero => simp [← sum_simplexVariable k n, Fin.sum_univ_succ]
      | succ j => simp)
    (MvPolynomial.algHom_ext fun j => by simp [simplexLift_variable])

private instance smooth_simplexRing (n : ℕ) : Algebra.Smooth k (simplexRing k n) :=
  .of_equiv (simplexEquiv k n)

private theorem affineRing_isPushout (q r : ℕ) :
    IsPushout (CommRingCat.ofHom (algebraMap k (affineRing k q)))
      (CommRingCat.ofHom (algebraMap k (affineRing k r)))
      (CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd r)).toRingHom)
      (CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.natAdd q)).toRingHom) :=
  (CommRingCat.isPushout_tensorProduct k (affineRing k q) (affineRing k r)).of_iso
    (.refl _) (.refl _) (.refl _)
    ((MvPolynomial.tensorEquivSum k (Fin q) (Fin r) k).trans
      (MvPolynomial.renameEquiv k finSumFinEquiv)).toRingEquiv.toCommRingCatIso
    (by simp) (by simp) (by ext <;> simp) (by ext <;> simp)

end Rings

/-! ### Ring maps of the simplices and of the unit insertions -/

public def motivic_simplex_ring_maps (k : Type) [Field k] : SimplexRingMaps k where
  map a := simplexLift k (fun j => ∑ i, if a.toOrderHom i = j then simplexVariable k _ i else 0)
    (by rw [Finset.sum_comm]; simp [sum_simplexVariable])
  variable_eq _ j := simplexLift_variable k _ _ j

public def motivic_torus_unit_ring_maps (k : Type) [Field k] : TorusRingMaps k where
  insert _ i := AddMonoidAlgebra.mapDomainAlgHom k k
    (LinearMap.funLeft ℤ ℤ i.succAbove).toAddMonoidHom
  monomial_eq _ _ _ _ := AddMonoidAlgebra.mapDomain_single

/-! ### Smooth schemes over the field -/

section Schemes

variable {k : Type} [Field k]

/-- The smooth scheme with a given structure morphism. -/
private def smoothOver {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [IsNoetherian X] [Smooth f]
    [IsSeparated f] : SmoothScheme k where
  scheme := Over.mk f
  finiteType := inferInstanceAs (LocallyOfFiniteType f)
  quasiCompact := inferInstanceAs (QuasiCompact f)
  noetherian := inferInstanceAs (IsNoetherian X)
  smooth := inferInstanceAs (Smooth f)
  separated := inferInstanceAs (IsSeparated f)

private def smoothIso {X Y : SmoothScheme k} (e : X.scheme ≅ Y.scheme) : X ≅ Y :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

variable (P : SmoothProductSystem k) {X Y Z : SmoothScheme k} {f : Z ⟶ X} {g : Z ⟶ Y}

/-- A pullback square of smooth schemes over the field is a product in the given system. -/
private def productIso (h : IsPullback f.left g.left X.scheme.hom Y.scheme.hom) :
    P.obj X Y ≅ Z :=
  smoothIso (Over.isoMk ((P.geometry X Y).iso ≪≫ h.isoPullback.symm) (by
    have hZ : h.isoPullback.inv ≫ Z.scheme.hom = pullback.fst _ _ ≫ X.scheme.hom := by
      rw [← Over.w f, IsPullback.isoPullback_inv_fst_assoc]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hZ).trans (P.geometry X Y).base_eq)))

private theorem productIso_fst (h : IsPullback f.left g.left X.scheme.hom Y.scheme.hom) :
    (productIso P h).hom ≫ f = (P.geometry X Y).fst :=
  Over.OverMorphism.ext ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h.isoPullback_inv_fst))

private theorem productIso_snd (h : IsPullback f.left g.left X.scheme.hom Y.scheme.hom) :
    (productIso P h).hom ≫ g = (P.geometry X Y).snd :=
  Over.OverMorphism.ext ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h.isoPullback_inv_snd))

variable (k) in
/-- The spectrum of a smooth algebra. -/
private def specScheme (A : Type) [CommRing A] [Algebra k A] [Algebra.Smooth k A] :
    SmoothScheme k :=
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr ‹_›)
  smoothOver (Spec.map (CommRingCat.ofHom (algebraMap k A)))

/-- The unit of a product system is the spectrum of the field. -/
private def unitIso : P.unit ≅ specScheme k k :=
  smoothIso (Over.isoMk P.unitIso (by
    rw [P.unit_base]
    exact (congrArg _ (Spec.map_id _)).trans (Category.comp_id _)))

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]
  [Algebra.Smooth k A] [Algebra.Smooth k B] [Algebra.Smooth k C]

private def specMap (f : A →ₐ[k] B) : specScheme k B ⟶ specScheme k A :=
  (algSpec (.of k)).map (CommAlgCat.ofHom f).op

private theorem specMap_id : specMap (.id k A) = 𝟙 _ :=
  (algSpec (.of k)).map_id _

private theorem specMap_comp (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    specMap (g.comp f) = specMap g ≫ specMap f :=
  (algSpec (.of k)).map_comp (CommAlgCat.ofHom g).op (CommAlgCat.ofHom f).op

private def specIso (e : A ≃ₐ[k] B) : specScheme k B ≅ specScheme k A :=
  smoothIso ((algSpec (.of k)).mapIso (CommAlgCat.isoMk e).op)

/-- The algebraic simplices with their structure maps. -/
private def simplexFunctor (S : SimplexRingMaps k) : SimplexCategory ⥤ SmoothScheme k where
  obj n := specScheme k (simplexRing k n.len)
  map a := specMap (S.map a)
  map_id n := by rw [simplexRingMaps_id, specMap_id]
  map_comp a b := by rw [simplexRingMaps_comp, specMap_comp]

private theorem affine_isPullback (q r : ℕ) :
    IsPullback (specMap (MvPolynomial.rename (R := k) (Fin.castAdd r))).left
      (specMap (MvPolynomial.rename (R := k) (Fin.natAdd q))).left
      (specScheme k (affineRing k q)).scheme.hom (specScheme k (affineRing k r)).scheme.hom :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (affineRing_isPushout k q r)

variable (q : ℕ)

/-- The origin of an affine space. -/
private def origin : P.unit ⟶ specScheme k (affineRing k q) :=
  (unitIso P).hom ≫ specMap (MvPolynomial.aeval fun _ => 0)

private theorem isClosed_range_origin : IsClosed (Set.range (origin P q).left) := by
  let f : affineRing k q →ₐ[k] k := MvPolynomial.aeval fun _ => 0
  have : IsClosedImmersion (specMap f).left :=
    .spec_of_surjective (CommRingCat.ofHom f.toRingHom) fun a => ⟨.C a, MvPolynomial.aeval_C _ a⟩
  have : IsIso (unitIso P).hom.left := inferInstanceAs (IsIso P.unitIso.hom)
  exact ((unitIso P).hom.left ≫ (specMap f).left).isClosedEmbedding.isClosed_range

private def originComplement : (specScheme k (affineRing k q)).scheme.left.Opens :=
  ⟨(Set.range (origin P q).left)ᶜ, (isClosed_range_origin P q).isOpen_compl⟩

private instance isNoetherian_originComplement :
    IsNoetherian (originComplement P q).toScheme where
  toCompactSpace :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)

end Schemes

/-- Smooth affine, torus and simplex presentations are normalized on all actual coordinate maps. -/
public def motivic_standard_schemes (k : Type) [Field k] (P : SmoothProductSystem k) :
    StandardSchemes P where
  affine q := specScheme k (affineRing k q)
  affineIso _ := Iso.refl _
  affine_base _ := (Category.id_comp _).symm
  zero := origin P
  zero_eq _ := (congrArg _ (Category.comp_id _)).trans (P.unitIso.inv_hom_id_assoc _)
  complement q :=
    smoothOver ((originComplement P q).ι ≫ (specScheme k (affineRing k q)).scheme.hom)
  complementInclusion q := Over.homMk (originComplement P q).ι rfl
  open_immersion q := inferInstanceAs (IsOpenImmersion (originComplement P q).ι)
  complement_eq q := (originComplement P q).range_ι
  firstProjection _ r := specMap (MvPolynomial.rename (Fin.castAdd r))
  secondProjection q _ := specMap (MvPolynomial.rename (Fin.natAdd q))
  firstProjection_eq _ _ := (Category.id_comp _).trans (Category.comp_id _)
  secondProjection_eq _ _ := (Category.id_comp _).trans (Category.comp_id _)
  affineProduct q r := productIso P (affine_isPullback q r)
  affineProduct_fst q r := productIso_fst P (affine_isPullback q r)
  affineProduct_snd q r := productIso_snd P (affine_isPullback q r)
  torus q := specScheme k (torusRing k q)
  torusIso _ := Iso.refl _
  torus_base _ := (Category.id_comp _).symm
  torusUnit := specIso (AddMonoidAlgebra.uniqueAlgEquiv k (Fin 0 → ℤ)).symm ≪≫ (unitIso P).symm
  torusMaps := motivic_torus_unit_ring_maps k
  unitInsertion q i := specMap ((motivic_torus_unit_ring_maps k).insert q i)
  unitInsertion_eq _ _ := (Category.id_comp _).trans (Category.comp_id _)
  simplexMaps := motivic_simplex_ring_maps k
  simplex := simplexFunctor (motivic_simplex_ring_maps k)
  simplexIso _ := Iso.refl _
  simplex_base _ := (Category.id_comp _).symm
  simplex_map _ := (Category.id_comp _).trans (Category.comp_id _)
  simplexUnit := specIso ((MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.trans
    (simplexEquiv k 0)) ≪≫ (unitIso P).symm
