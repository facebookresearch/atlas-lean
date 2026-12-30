/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VirtualLocalizationModels
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.LinearAlgebra.Lagrange
import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders

/-!
# The obstruction theory induced on a component of the fixed scheme

Let `X` be a scheme of finite type over `ℂ` with an action of the multiplicative group, let
`φ : E ⟶ L_X` be an equivariant perfect obstruction theory whose source is a two-term complex of
vector bundles in degrees `-1` and `0`, and let `Z` be a component of the fixed scheme of `X`. The
weight-zero part `E^f` of the restriction of `E` to `Z` maps to `L_Z` by the composite of the
inclusion of `E^f`, the derived restriction of `φ` and the cotangent map of `Z ⟶ X`. This composite
is an isomorphism on `H⁰` and an epimorphism on `H⁻¹`, and near every point of `Z` the complex `E^f`
is isomorphic in the derived category to a two-term complex of finite free modules in degrees `-1`
and `0` (`induced_fixed_pot_properties`). So `E^f ⟶ L_Z` is a perfect obstruction theory on `Z`.

The statement also supposes an equivariant closed embedding of `X` into a smooth separated scheme of
finite type over `ℂ`. The proof does not use it.

Reference: Graber--Pandharipande alg-geom/9708001v2, Section1, Proposition1 (not read; unverified).
-/

set_option autoImplicit false

namespace WantedExt.AlgebraicGeometry.VirtualLocalizationSources

/-! ### Two-term complexes as mapping cones -/

noncomputable section

open CategoryTheory Limits Opposite Category CochainComplex

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] {A B : C} (d : A ⟶ B)

/-- The two-term complex of a map. -/
private abbrev coneC : CochainComplex C ℤ := mappingCone ((singleFunctor C 0).map d)

/-- The inclusion in degree zero. -/
private abbrev incl0 : B ⟶ (coneC d).X 0 :=
  (HomologicalComplex.singleObjXSelf (.up ℤ) 0 B).inv ≫
    (mappingCone.inr ((singleFunctor C 0).map d)).f 0

/-- The inclusion in degree minus one. -/
private abbrev incl1 : A ⟶ (coneC d).X (-1) :=
  (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).inv ≫
    (mappingCone.inl ((singleFunctor C 0).map d)).v 0 (-1) (by omega)

private theorem isZero_single (M : C) (i : ℤ) (hi : i ≠ 0) :
    IsZero (((singleFunctor C 0).obj M).X i) :=
  HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i hi

private theorem isIso_incl0 : IsIso (incl0 d) := by
  refine ⟨(mappingCone.snd ((singleFunctor C 0).map d)).v 0 0 (add_zero 0) ≫
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 B).hom, ?_, ?_⟩
  · simp
  · have h := mappingCone.id_X ((singleFunctor C 0).map d) 0 1 rfl
    have h1 : (mappingCone.fst ((singleFunctor C 0).map d)).1.v 0 1 rfl = 0 :=
      (isZero_single A 1 one_ne_zero).eq_of_tgt _ _
    rw [h1, zero_comp, zero_add] at h
    simpa using h

private theorem isIso_incl1 : IsIso (incl1 d) := by
  refine ⟨(mappingCone.fst ((singleFunctor C 0).map d)).1.v (-1) 0 rfl ≫
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).hom, ?_, ?_⟩
  · simp
  · have h := mappingCone.id_X ((singleFunctor C 0).map d) (-1) 0 rfl
    have h1 : (mappingCone.snd ((singleFunctor C 0).map d)).v (-1) (-1) (add_zero _) = 0 :=
      (isZero_single B (-1) (by lia)).eq_of_tgt _ _
    rw [h1, zero_comp, add_zero] at h
    simpa using h

private instance instConeCLE : (coneC d).IsStrictlyLE 0 := by
  rw [isStrictlyLE_iff]
  intro i hi
  rw [IsZero.iff_id_eq_zero, ← mappingCone.id_X _ i (i + 1) rfl]
  have h1 : (mappingCone.fst ((singleFunctor C 0).map d)).1.v i (i + 1) rfl = 0 :=
    (isZero_single A (i + 1) (by lia)).eq_of_tgt _ _
  have h2 : (mappingCone.snd ((singleFunctor C 0).map d)).v i i (add_zero i) = 0 :=
    (isZero_single B i (by lia)).eq_of_tgt _ _
  rw [h1, h2, zero_comp, zero_comp, add_zero]

private instance instConeCGE : (coneC d).IsStrictlyGE (-1) := by
  rw [isStrictlyGE_iff]
  intro i hi
  rw [IsZero.iff_id_eq_zero, ← mappingCone.id_X _ i (i + 1) rfl]
  have h1 : (mappingCone.fst ((singleFunctor C 0).map d)).1.v i (i + 1) rfl = 0 :=
    (isZero_single A (i + 1) (by lia)).eq_of_tgt _ _
  have h2 : (mappingCone.snd ((singleFunctor C 0).map d)).v i i (add_zero i) = 0 :=
    (isZero_single B i (by lia)).eq_of_tgt _ _
  rw [h1, h2, zero_comp, zero_comp, add_zero]

end

/-! ### Local finite free models of a two-term complex of bundles -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPOTVirtualClass
open MathlibExt.AlgebraicGeometry.AlgebraicBundleGeometry
open MathlibExt.AlgebraicGeometry.CurveVectorBundles

attribute [local instance] HasDerivedCategory.standard

section cone
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]

/-- Isomorphic maps have isomorphic two-term complexes. -/
private theorem coneC_iso {A B A' B' : C} (d : A ⟶ B) (d' : A' ⟶ B') (α : A ≅ A') (β : B ≅ B')
    (h : d ≫ β.hom = α.hom ≫ d') : Nonempty (coneC d ≅ coneC d') := by
  have h' : d' ≫ β.inv = α.inv ≫ d := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  let G := CochainComplex.singleFunctor C 0
  have e1 : G.map d ≫ G.map β.hom = G.map α.hom ≫ G.map d' := by
    rw [← G.map_comp, h, G.map_comp]
  have e2 : G.map d' ≫ G.map β.inv = G.map α.inv ≫ G.map d := by
    rw [← G.map_comp, h', G.map_comp]
  refine ⟨⟨CochainComplex.mappingCone.map _ _ _ _ e1, CochainComplex.mappingCone.map _ _ _ _ e2,
    ?_, ?_⟩⟩
  · rw [← CochainComplex.mappingCone.map_comp]
    refine Eq.trans ?_ (CochainComplex.mappingCone.map_id (G.map d))
    congr 1
    · rw [← G.map_comp, Iso.hom_inv_id, G.map_id]
    · rw [← G.map_comp, Iso.hom_inv_id, G.map_id]
  · rw [← CochainComplex.mappingCone.map_comp]
    refine Eq.trans ?_ (CochainComplex.mappingCone.map_id (G.map d'))
    congr 1
    · rw [← G.map_comp, Iso.inv_hom_id, G.map_id]
    · rw [← G.map_comp, Iso.inv_hom_id, G.map_id]

/-- Additive functors preserve two-term complexes. -/
private theorem coneC_map (F : C ⥤ D) [F.Additive] {A B : C} (d : A ⟶ B) :
    Nonempty ((F.mapHomologicalComplex (.up ℤ)).obj (coneC d) ≅ coneC (F.map d)) := by
  let G := CochainComplex.singleFunctor C 0
  let G' := CochainComplex.singleFunctor D 0
  let s := HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) (0 : ℤ)
  let e0 := CochainComplex.mappingCone.mapHomologicalComplexIso (G.map d) F
  have hs : (F.mapHomologicalComplex (.up ℤ)).map (G.map d) ≫ s.hom.app B =
      s.hom.app A ≫ G'.map (F.map d) := s.hom.naturality d
  have hs' : G'.map (F.map d) ≫ s.inv.app B =
      s.inv.app A ≫ (F.mapHomologicalComplex (.up ℤ)).map (G.map d) := s.inv.naturality d
  refine ⟨e0 ≪≫ ⟨CochainComplex.mappingCone.map _ _ _ _ hs,
    CochainComplex.mappingCone.map _ _ _ _ hs', ?_, ?_⟩⟩
  · rw [← CochainComplex.mappingCone.map_comp]
    refine Eq.trans ?_ (CochainComplex.mappingCone.map_id _)
    congr 1
    · exact s.hom_inv_id_app A
    · exact s.hom_inv_id_app B
  · rw [← CochainComplex.mappingCone.map_comp]
    refine Eq.trans ?_ (CochainComplex.mappingCone.map_id _)
    congr 1
    · exact s.inv_hom_id_app A
    · exact s.inv_hom_id_app B

end cone

/-- Pullbacks of trivial bundles are trivial. -/
private theorem pullback_trivial {X Y : Scheme.{0}} (f : X ⟶ Y) (r : ℕ) :
    Nonempty ((Scheme.Modules.pullback f).obj (trivialBundle Y r) ≅ freeModule X r) :=
  ⟨PreservesCoproduct.iso (Scheme.Modules.pullback f) _ ≪≫
    Sigma.mapIso (fun _ => pullbackUnit X Y f)⟩

private theorem trivial_smaller {X : Scheme.{0}} {M : X.Modules} {r : ℕ} {U V : X.Opens} (h : V ≤ U)
    (e : (Scheme.Modules.pullback U.ι).obj M ≅ trivialBundle U r) :
    Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ freeModule V r) := by
  obtain ⟨e'⟩ := pullback_trivial (X.homOfLE h) r
  exact ⟨(Scheme.Modules.pullbackCongr (X.homOfLE_ι h).symm).app M ≪≫
    ((Scheme.Modules.pullbackComp (X.homOfLE h) U.ι).app M).symm ≪≫
      (Scheme.Modules.pullback (X.homOfLE h)).mapIso e ≪≫ e'⟩

/-- Two-term complexes of bundles have local perfect amplitude. -/
private theorem amplitude_model {X : Scheme.{0}} (M : TwoTermModel X) :
    LocallyPerfectAmplitude (sourceComplex M) := by
  intro x
  obtain ⟨U, hU, ⟨e⟩⟩ := M.negative_bundle x
  obtain ⟨U', hU', ⟨e'⟩⟩ := M.zero_bundle x
  obtain ⟨a⟩ := trivial_smaller (inf_le_left : U ⊓ U' ≤ U) e
  obtain ⟨b⟩ := trivial_smaller (inf_le_right : U ⊓ U' ≤ U') e'
  let V := U ⊓ U'
  let d := (Scheme.Modules.pullback V.ι).map M.differential
  obtain ⟨c1⟩ := coneC_map (Scheme.Modules.pullback V.ι) M.differential
  obtain ⟨c2⟩ := coneC_iso d (a.inv ≫ d ≫ b.hom) a b
    (Iso.hom_inv_id_assoc a (d ≫ b.hom)).symm
  exact ⟨V, ⟨hU, hU'⟩, M.negativeRank, M.zeroRank, a.inv ≫ d ≫ b.hom,
    ⟨DerivedCategory.Q.mapIso (c1 ≪≫ c2)⟩⟩

end

/-! ### The multiplicative group acting on points with values in an algebra -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open LaurentPolynomial CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.TorusFixedSchemeModels

section points
variable (R : Type) [CommRing R] [Algebra ℂ R] {R' : Type} [CommRing R'] [Algebra ℂ R']

/-- The spectrum of a complex algebra over the base. -/
private abbrev SpO : Over base := (Spec (.of R)).asOver (Spec (.of ℂ))

variable {R}

/-- Evaluation of Laurent polynomials at a unit. -/
private def evA (g : Rˣ) : ℂ[T;T⁻¹] →ₐ[ℂ] R where
  __ := LaurentPolynomial.eval₂ (algebraMap ℂ R) g
  commutes' r := LaurentPolynomial.eval₂_C _ _ r

private theorem evA_T (g : Rˣ) (n : ℤ) : evA g (T n) = (g ^ n : Rˣ) :=
  LaurentPolynomial.eval₂_T _ _ n

private theorem laurent_ringHom_ext {A S : Type} [CommRing A] [CommRing S] {f f' : A[T;T⁻¹] →+* S}
    (hC : ∀ a, f (LaurentPolynomial.C a) = f' (LaurentPolynomial.C a)) (hT : f (T 1) = f' (T 1)) :
    f = f' := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial A)) ?_
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simpa [algebraMap_eq_toLaurent] using hC a
  · simpa [algebraMap_eq_toLaurent] using hT

private theorem laurent_algHom_ext {f f' : ℂ[T;T⁻¹] →ₐ[ℂ] R} (h : f (T 1) = f' (T 1)) : f = f' := by
  have h1 : f.toRingHom = f'.toRingHom := laurent_ringHom_ext
    (fun r => (f.commutes r).trans (f'.commutes r).symm) h
  exact AlgHom.ext fun p => congr($h1 p)

/-- The point of the torus attached to a unit. -/
private def pt (g : Rˣ) : SpO R ⟶ Gm := Spec.mapMulEquiv (R := ℂ) (S := ℂ[T;T⁻¹]) (T := R) ⟨evA g⟩

private theorem pt_mul (g h : Rˣ) : pt (g * h) = pt g * pt h := by
  rw [pt, pt, pt, ← map_mul]
  congr 1
  apply WithConv.ofConv_injective
  refine laurent_algHom_ext ?_
  rw [AlgHom.convMul_apply, LaurentPolynomial.comul_T]
  simp [evA_T]

private theorem pt_one : pt (1 : Rˣ) = 1 := by
  rw [pt, ← map_one (Spec.mapMulEquiv (R := ℂ) (S := ℂ[T;T⁻¹]) (T := R))]
  congr 1
  apply WithConv.ofConv_injective
  refine laurent_algHom_ext ?_
  rw [AlgHom.convOne_apply, LaurentPolynomial.counit_T]
  simp [evA_T]

/-- The map of spectra attached to an algebra map. -/
private def mapO (φ : R →ₐ[ℂ] R') : SpO R' ⟶ SpO R :=
  (Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver _

private theorem mapO_pt (φ : R →ₐ[ℂ] R') (g : Rˣ) : mapO φ ≫ pt g = pt (Units.map φ g) := by
  ext1
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine congrArg AlgHom.toRingHom (?_ : φ.comp (evA g) = evA (Units.map φ g))
  refine laurent_algHom_ext ?_
  rw [AlgHom.comp_apply, evA_T, evA_T, zpow_one, zpow_one]
  rfl

private theorem mapO_comp {R'' : Type} [CommRing R''] [Algebra ℂ R''] (φ : R →ₐ[ℂ] R')
    (φ' : R' →ₐ[ℂ] R'') : mapO φ' ≫ mapO φ = mapO (φ'.comp φ) := by
  ext1
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

private theorem mapO_id : mapO (AlgHom.id ℂ R) = 𝟙 (SpO R) := by
  ext1
  exact Spec.map_id _

/-- The Laurent coordinate over an algebra. -/
private def tU (R : Type) [CommRing R] : (R[T;T⁻¹])ˣ := (isUnit_T (R := R) 1).unit

omit [Algebra ℂ R] in
private theorem tU_zpow (n : ℤ) : ((tU R ^ n : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) = T n := by
  have h : ∀ n : ℕ, ((tU R ^ n : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) = T n := fun n => by
    rw [Units.val_pow_eq_pow_val]
    change (T 1 : R[T;T⁻¹]) ^ n = _
    rw [T_pow, _root_.mul_one]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast, ← Units.mul_eq_one_iff_inv_eq, h, ← T_add]
    simp

/-- The constants. -/
private def cO (R : Type) [CommRing R] [Algebra ℂ R] : R →ₐ[ℂ] R[T;T⁻¹] where
  __ := (LaurentPolynomial.C : R →+* R[T;T⁻¹])
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply ℂ R R[T;T⁻¹]]
    rfl

/-- The coordinate chart of the product with the torus. -/
private def chartO (R : Type) [CommRing R] [Algebra ℂ R] : SpO R[T;T⁻¹] ⟶ Gm ⊗ SpO R :=
  lift (pt (tU R)) (mapO (cO R))

private theorem isPushout_laurent (R : Type) [CommRing R] [Algebra ℂ R] :
    IsPushout (CommRingCat.ofHom (algebraMap ℂ ℂ[T;T⁻¹])) (CommRingCat.ofHom (algebraMap ℂ R))
      (CommRingCat.ofHom (evA (tU R)).toRingHom) (CommRingCat.ofHom (cO R).toRingHom) := by
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => CommRingCat.ofHom
    (LaurentPolynomial.eval₂ s.inr.hom (Units.map s.inl.hom.toMonoidHom (tU ℂ)))) ?_ ?_ ?_⟩⟩
  · rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 1
    exact RingHom.ext fun r => ((evA (tU R)).commutes r).trans ((cO R).commutes r).symm
  · intro s
    ext1
    refine laurent_ringHom_ext (fun a => ?_) ?_
    · have h1 : evA (tU R) (LaurentPolynomial.C a) = LaurentPolynomial.C (algebraMap ℂ R a) :=
        ((evA (tU R)).commutes a).trans ((cO R).commutes a).symm
      change LaurentPolynomial.eval₂ _ _ (evA (tU R) (LaurentPolynomial.C a)) = _
      rw [h1, eval₂_C]
      exact congr($(s.condition.symm) a)
    · change LaurentPolynomial.eval₂ _ _ (evA (tU R) (T 1)) = _
      rw [evA_T, tU_zpow, eval₂_T, zpow_one]
      rfl
  · intro s
    ext a
    exact eval₂_C _ _ a
  · intro s m h1 h2
    ext1
    refine laurent_ringHom_ext (fun a => ?_) ?_
    · change _ = LaurentPolynomial.eval₂ _ _ _
      rw [eval₂_C]
      exact congr($h2 a)
    · change _ = LaurentPolynomial.eval₂ _ _ _
      rw [eval₂_T, zpow_one]
      have h3 : evA (tU R) (T 1) = T 1 := by rw [evA_T, tU_zpow]
      have h4 := congr($h1 (T 1))
      change m.hom (evA (tU R) (T 1)) = _ at h4
      rw [h3] at h4
      exact h4

private theorem chartO_epi {R : Type} [CommRing R] [Algebra ℂ R] {X : Over base}
    {f f' : Gm ⊗ SpO R ⟶ X}
    (h : chartO R ≫ f = chartO R ≫ f') : f = f' := by
  have hp := isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_laurent R)
  have hi : IsIso (chartO R).left := by
    let e := hp.isoPullback
    have he : IsIso e.hom := e.isIso_hom
    have : (chartO R).left = e.hom := by
      refine pullback.hom_ext ?_ ?_
      · refine Eq.trans ?_ hp.isoPullback_hom_fst.symm
        exact congrArg Over.Hom.left (lift_fst (pt (tU R)) (mapO (cO R)))
      · refine Eq.trans ?_ hp.isoPullback_hom_snd.symm
        exact congrArg Over.Hom.left (lift_snd (pt (tU R)) (mapO (cO R)))
    rw [this]
    exact he
  ext1
  rw [← cancel_epi (chartO R).left]
  exact congrArg Over.Hom.left h

section act
variable {X : Over base} [ModObj Gm X]

/-- The action of a unit on a point. -/
private def act (g : Rˣ) (x : SpO R ⟶ X) : SpO R ⟶ X := lift (pt g) x ≫ γ[Gm, X]

private theorem act_one (x : SpO R ⟶ X) : act 1 x = x := by
  rw [act, pt_one]
  have h : (η[Gm] ▷ X) ≫ γ[Gm,X] = (λ_ X).hom := ModObj.one_smul (M := Gm) (X := X)
  have h1 : lift (1 : SpO R ⟶ Gm) x = lift (toUnit _) x ≫ (η[Gm] ▷ X) := by
    rw [lift_whiskerRight]
    rfl
  rw [h1, Category.assoc, h, lift_leftUnitor_hom]

private theorem act_mul (g h : Rˣ) (x : SpO R ⟶ X) : act g (act h x) = act (g * h) x := by
  have e : (μ[Gm] ▷ X) ≫ γ[Gm,X] = (α_ Gm Gm X).hom ≫ (Gm ◁ γ[Gm,X]) ≫ γ[Gm,X] :=
    ModObj.mul_smul (M := Gm) (X := X)
  have h1 : lift (pt (g * h)) x = lift (lift (pt g) (pt h)) x ≫ (μ[Gm] ▷ X) := by
    rw [lift_whiskerRight, pt_mul, Hom.mul_def]
  rw [act, act, act, h1, Category.assoc, e, lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc]

private theorem act_nat (φ : R →ₐ[ℂ] R') (g : Rˣ) (x : SpO R ⟶ X) :
    mapO φ ≫ act g x = act (Units.map φ g) (mapO φ ≫ x) := by
  rw [act, act, comp_lift_assoc, mapO_pt]

private theorem act_fixed (g : Rˣ) (x : SpO R ⟶ X) (hx : FixedPoint Gm X x) : act g x = x := by
  have h1 : lift (pt g) x = lift (pt g) (𝟙 _) ≫ (Gm ◁ x) := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [act, h1, Category.assoc, hx, lift_snd_assoc, Category.id_comp]

/-- A point of an algebra is fixed when the coordinate acts trivially on it. -/
private theorem fixed_of_act (x : SpO R ⟶ X) (h : act (tU R) (mapO (cO R) ≫ x) = mapO (cO R) ≫ x) :
    FixedPoint Gm X x := by
  refine chartO_epi ?_
  rw [chartO, lift_whiskerLeft_assoc, lift_snd_assoc]
  exact h

end act

end points

end

/-! ### Square-zero ideals without weight-zero part -/

section

open LaurentPolynomial

private theorem laurent_mem_map_C {R : Type*} [CommRing R] (N : Ideal R) (p : R[T;T⁻¹])
    (h : ∀ n, p.coeff n ∈ N) : p ∈ N.map (LaurentPolynomial.C : R →+* R[T;T⁻¹]) := by
  rw [← AddMonoidAlgebra.sum_coeff_single p]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [LaurentPolynomial.single_eq_C_mul_T]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (h n))

/-- Square-zero ideal of a comodule algebra over `k[T;T⁻¹]` generated by nonzero weights:
no nonzero element is fixed by a point of infinite order. -/
private theorem noInvariantsOfWeights {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (N : Ideal R) (hN : N * N = ⊥)
    (ρ : R →ₐ[k] R[T;T⁻¹])
    (cong : ∀ c n, n ≠ 0 → (ρ c).coeff n ∈ N)
    (unit : ∀ c, eval₂ (RingHom.id R) 1 (ρ c) = c)
    (assoc : ∀ c n, ρ ((ρ c).coeff n) = C ((ρ c).coeff n) * T n)
    (univ : N ≤ Ideal.span {x | ∃ c n, n ≠ 0 ∧ x = (ρ c).coeff n})
    (t : kˣ) (ht : ∀ n : ℤ, n ≠ 0 → t ^ n ≠ 1)
    (u : R) (hu : u ∈ N)
    (fixed : eval₂ (RingHom.id R) (Units.map (algebraMap k R).toMonoidHom t) (ρ u) = u) :
    u = 0 := by
  classical
  -- the weight-zero coefficient of an element of `N` vanishes
  have zero0 : ∀ u ∈ N, (ρ u).coeff 0 = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (univ hu)
    · rintro x ⟨c, n, hn, rfl⟩
      rw [assoc, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne hn.symm]
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      simp [hx, hy]
    · intro a x hx hx0
      have hxN : x ∈ N := by
        refine Submodule.span_le.2 ?_ hx
        rintro _ ⟨c, n, hn, rfl⟩
        exact cong c n hn
      have h1 : ρ x ∈ N.map (C : R →+* R[T;T⁻¹]) := by
        refine laurent_mem_map_C N _ fun n => ?_
        by_cases hn : n = 0
        · rw [hn, hx0]; exact zero_mem _
        · exact cong x n hn
      have h2 : ρ a - C ((ρ a).coeff 0) ∈ N.map (C : R →+* R[T;T⁻¹]) := by
        refine laurent_mem_map_C N _ fun n => ?_
        by_cases hn : n = 0
        · subst hn; simp
        · simpa [hn] using cong a n hn
      have h3 : (ρ a - C ((ρ a).coeff 0)) * ρ x = 0 := by
        have := Ideal.mul_mem_mul h2 h1
        rwa [← Ideal.map_mul, hN, Ideal.map_bot, Ideal.mem_bot] at this
      rw [sub_mul, sub_eq_zero] at h3
      rw [smul_eq_mul, map_mul, h3, ← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
      simp [hx0]
  have hsum : ∀ (x : Rˣ) (p : R[T;T⁻¹]), eval₂ (RingHom.id R) x p =
      ∑ n ∈ p.coeff.support, p.coeff n * (x ^ n : Rˣ) := by
    intro x p
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [single_eq_C_mul_T, eval₂_C_mul_T]
    rfl
  have e1 := unit u
  rw [hsum] at e1 fixed
  have e2 : ∑ n ∈ (ρ u).coeff.support, (t ^ n - 1 : k) • (ρ u).coeff n = 0 := by
    simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
    have h1 : ∑ n ∈ (ρ u).coeff.support, (ρ u).coeff n = u := by simpa using e1
    have h2 : ∑ n ∈ (ρ u).coeff.support, (t ^ n : k) • (ρ u).coeff n = u := by
      refine Eq.trans ?_ fixed
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Algebra.smul_def, mul_comm]
      congr 1
      simp [← map_zpow]
    rw [h1, h2, sub_self]
  have e3 : ∀ m, m ≠ 0 → (ρ u).coeff m = 0 := by
    intro m hm
    have := congrArg (fun p : R[T;T⁻¹] => p.coeff m) (congrArg ρ e2)
    simp only [map_sum, map_smul, assoc, map_zero, ← single_eq_C_mul_T] at this
    by_cases hms : m ∈ (ρ u).coeff.support
    · have h4 : (t ^ m - 1 : k) • (ρ u).coeff m = 0 := by
        have : ((∑ n ∈ (ρ u).coeff.support,
          (t ^ n - 1 : k) •
            (AddMonoidAlgebra.single n ((ρ u).coeff n) : R[T;T⁻¹])).coeff) m = 0 := by
          simpa using this
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single m] at this
        · rwa [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_same] at this
        · intro b _ hb
          rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne hb.symm, smul_zero]
        · intro h; exact absurd hms h
      have h5 : (t ^ m - 1 : k) ≠ 0 := by
        intro h
        apply ht m hm
        ext
        simpa [sub_eq_zero] using h
      exact (smul_eq_zero_iff_right h5).1 h4
    · simpa using hms
  rw [← e1]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases hn : n = 0
  · subst hn; rw [zero0 u hu, zero_mul]
  · rw [e3 n hn, zero_mul]

end

/-! ### The coaction on a first-order neighbourhood of the fixed locus -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open LaurentPolynomial CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.TorusFixedSchemeModels

section laurent
variable {R S : Type} [CommRing R] [CommRing S]

private theorem coeff_CT (a : R) (n m : ℤ) : (LaurentPolynomial.C a * T n : R[T;T⁻¹]).coeff m =
    if n = m then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Evaluation at the coordinate acts on coefficients. -/
private theorem coeff_eval₂_tU (f : R →+* S) (x : R[T;T⁻¹]) (m : ℤ) :
    (eval₂ ((LaurentPolynomial.C : S →+* S[T;T⁻¹]).comp f) (tU S) x).coeff m = f (x.coeff m) := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy => simp [hx, hy]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, tU_zpow, RingHom.comp_apply, coeff_CT, coeff_CT]
    split_ifs <;> simp

private theorem coeff_eval₂_two (x : R[T;T⁻¹]) (m : ℤ) :
    (eval₂ ((LaurentPolynomial.C : R[T;T⁻¹] →+* R[T;T⁻¹][T;T⁻¹]).comp
      (LaurentPolynomial.C : R →+* R[T;T⁻¹]))
      (tU R[T;T⁻¹] * Units.map (LaurentPolynomial.C : R[T;T⁻¹] →+* R[T;T⁻¹][T;T⁻¹]).toMonoidHom
        (tU R)) x).coeff m = LaurentPolynomial.C (x.coeff m) * T m := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
    rw [map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hx, hy]
    ring
  | C_mul_T n a =>
    have h1 : ((tU R[T;T⁻¹] * Units.map (LaurentPolynomial.C : R[T;T⁻¹] →+*
        R[T;T⁻¹][T;T⁻¹]).toMonoidHom (tU R)) ^ n : (R[T;T⁻¹][T;T⁻¹])ˣ).val =
        LaurentPolynomial.C (T n) * T n := by
      rw [mul_zpow, Units.val_mul, tU_zpow, ← map_zpow, _root_.mul_comm]
      change LaurentPolynomial.C ((tU R ^ n : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) * _ = _
      rw [tU_zpow]
    rw [eval₂_C_mul_T, h1, RingHom.comp_apply, ← _root_.mul_assoc, ← map_mul, coeff_CT, coeff_CT]
    split_ifs with h
    · rw [h]
    · simp

end laurent

section chart
variable {X : Over base} {C₀ : Type} [CommRing C₀] [Algebra ℂ C₀] (j : SpO C₀ ⟶ X)
  [IsOpenImmersion j.left] {R : Type} [CommRing R] [Algebra ℂ R]

private theorem gO_inj {r r' : C₀ →ₐ[ℂ] R} (h : mapO r ≫ j = mapO r' ≫ j) : r = r' := by
  have h1 : (mapO r).left ≫ j.left = (mapO r').left ≫ j.left := congrArg Over.Hom.left h
  rw [cancel_mono] at h1
  have h2 := Spec.map_injective h1
  exact AlgHom.ext fun c => congr($h2 c)

private theorem exists_gO (g : SpO R ⟶ X) (h : Set.range g.left ⊆ Set.range j.left) :
    ∃ r : C₀ →ₐ[ℂ] R, g = mapO r ≫ j := by
  let l : (SpO R).left ⟶ (SpO C₀).left := IsOpenImmersion.lift j.left g.left h
  have hl : l ≫ j.left = g.left := IsOpenImmersion.lift_fac _ _ _
  let r0 : CommRingCat.of C₀ ⟶ CommRingCat.of R :=
    Spec.preimage (show Spec (.of R) ⟶ Spec (.of C₀) from l)
  have hr0 : Spec.map r0 = l := Spec.map_preimage _
  have hc : CommRingCat.ofHom (algebraMap ℂ C₀) ≫ r0 = CommRingCat.ofHom (algebraMap ℂ R) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hr0]
    have h1 : j.left ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ C₀)) := Over.w j
    have h2 : g.left ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := Over.w g
    refine (congrArg (l ≫ ·) h1.symm).trans (Eq.trans ?_ h2)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.hom) hl)
  refine ⟨{ r0.hom with commutes' := fun a => congr($hc a) }, ?_⟩
  ext1
  exact (hl.symm.trans (congrArg (· ≫ j.left) hr0.symm))

/-- Surjections with nilpotent kernel are surjective on points. -/
private theorem range_of_nilpotent {R' : Type} [CommRing R'] [Algebra ℂ R'] (φ : R →ₐ[ℂ] R')
    (hs : Function.Surjective φ) (hk : RingHom.ker φ.toRingHom ≤ nilradical R) (g : SpO R ⟶ X)
    {Z : Set X.left} (h : Set.range (mapO φ ≫ g).left ⊆ Z) : Set.range g.left ⊆ Z := by
  rintro _ ⟨y, rfl⟩
  have h1 : (y : PrimeSpectrum R) ∈ Set.range (PrimeSpectrum.comap φ.toRingHom) := by
    rw [range_comap_of_surjective _ _ hs]
    intro a ha
    have hp : (y : PrimeSpectrum R).asIdeal.IsPrime := (y : PrimeSpectrum R).isPrime
    exact nilradical_le_prime (y : PrimeSpectrum R).asIdeal (hk ha)
  obtain ⟨y', rfl⟩ := h1
  exact h ⟨y', rfl⟩

section main
variable [ModObj Gm X] {B₀ : Type} [CommRing B₀] [Algebra ℂ B₀] {F : Over base} (i : F ⟶ X)
  (hi : FixedPoint Gm X i) (jF : SpO B₀ ⟶ F) (π : C₀ →ₐ[ℂ] B₀) (hπ : Function.Surjective π)
  (hj : jF ≫ i = mapO π ≫ j)
  (HU : ∀ (D : Type) [CommRing D] [Algebra ℂ D] (q : C₀ →ₐ[ℂ] D), Function.Surjective q →
    (∀ c, q c = 0 → π c = 0) → (∀ a b, π a = 0 → π b = 0 → q (a * b) = 0) →
      FixedPoint Gm X (mapO q ≫ j) → ∀ c, π c = 0 → q c = 0)

/-- The first-order neighbourhood ring. -/
private abbrev Nb (π : C₀ →ₐ[ℂ] B₀) : Type := C₀ ⧸ (RingHom.ker π.toRingHom) ^ 2

/-- Its projection. -/
private abbrev mkN (π : C₀ →ₐ[ℂ] B₀) : C₀ →ₐ[ℂ] Nb π := Ideal.Quotient.mkₐ ℂ _

/-- Restriction to the fixed locus. -/
private def resN (π : C₀ →ₐ[ℂ] B₀) : Nb π →ₐ[ℂ] B₀ := Ideal.Quotient.liftₐ _ π (fun a ha => by
  have : a ∈ RingHom.ker π.toRingHom := Ideal.pow_le_self two_ne_zero ha
  exact this)

private theorem resN_mk (c : C₀) : resN π (mkN π c) = π c := rfl

private theorem mkN_eq_zero (c : C₀) : mkN π c = 0 ↔ c ∈ (RingHom.ker π.toRingHom) ^ 2 :=
  Ideal.Quotient.eq_zero_iff_mem

/-- The ideal of the fixed locus in its first-order neighbourhood. -/
private abbrev idN (π : C₀ →ₐ[ℂ] B₀) : Ideal (Nb π) := RingHom.ker (resN π).toRingHom

private theorem idN_sq : idN π * idN π = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.mem_bot, ← map_mul]
  refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
  rw [pow_two]
  exact Ideal.mul_mem_mul ha hb

include hi hj hπ in
private theorem exists_coaction : ∃ ρ : C₀ →ₐ[ℂ] (Nb π)[T;T⁻¹],
    act (tU (Nb π)) (mapO (cO (Nb π)) ≫ mapO (mkN π) ≫ j) = mapO ρ ≫ j ∧
      ∀ c n, resN π ((ρ c).coeff n) = if n = 0 then π c else 0 := by
  let φ : (Nb π)[T;T⁻¹] →ₐ[ℂ] B₀[T;T⁻¹] :=
    { __ := eval₂ ((LaurentPolynomial.C : B₀ →+* B₀[T;T⁻¹]).comp (resN π).toRingHom) (tU B₀)
      commutes' := fun r => by
        change eval₂ _ _ (algebraMap ℂ (Nb π)[T;T⁻¹] r) = _
        rw [← (cO (Nb π)).commutes, ← (cO B₀).commutes]
        refine (eval₂_C _ _ _).trans ?_
        exact congrArg LaurentPolynomial.C ((resN π).commutes r) }
  have hφc : ∀ x n, (φ x).coeff n = resN π (x.coeff n) := fun x n =>
    coeff_eval₂_tU (resN π).toRingHom x n
  have hφs : Function.Surjective φ := by
    intro y
    induction y using LaurentPolynomial.induction_on' with
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩
    | C_mul_T n a =>
      obtain ⟨c, rfl⟩ := hπ a
      refine ⟨LaurentPolynomial.C (mkN π c) * T n, ?_⟩
      refine (eval₂_C_mul_T _ _ _ _).trans ?_
      rw [tU_zpow]
      rfl
  have hφk : RingHom.ker φ.toRingHom ≤ nilradical (Nb π)[T;T⁻¹] := by
    intro x hx
    have hx' : ∀ n, x.coeff n ∈ idN π := fun n => by
      have h1 : (φ x).coeff n = 0 := by rw [show φ x = 0 from hx]; simp
      rw [hφc] at h1
      exact h1
    have h2 := laurent_mem_map_C (idN π) x hx'
    have h3 := Ideal.mul_mem_mul h2 h2
    rw [← Ideal.map_mul, idN_sq, Ideal.map_bot, Ideal.mem_bot] at h3
    exact ⟨2, (pow_two x).trans h3⟩
  have hφu : Units.map φ (tU (Nb π)) = tU B₀ := by
    ext1
    refine (eval₂_T _ _ 1).trans ?_
    rw [zpow_one]
  have hφT : (Units.map (φ : (Nb π)[T;T⁻¹] →* B₀[T;T⁻¹]) (tU (Nb π))) = tU B₀ := hφu
  have hφC : (φ.comp (cO (Nb π))).comp (mkN π) = (cO B₀).comp π :=
    AlgHom.ext fun c => eval₂_C _ _ _
  let y := act (tU (Nb π)) (mapO (cO (Nb π)) ≫ mapO (mkN π) ≫ j)
  have hy : mapO φ ≫ y = mapO ((cO B₀).comp π) ≫ j := by
    simp only [y]
    rw [act_nat, hφT]
    have h1 : mapO φ ≫ mapO (cO (Nb π)) ≫ mapO (mkN π) ≫ j = (mapO (cO B₀) ≫ jF) ≫ i := by
      rw [Category.assoc, hj, ← Category.assoc, ← Category.assoc, mapO_comp, mapO_comp,
        ← Category.assoc, mapO_comp, ← hφC]
    rw [h1, act_fixed _ _ (fixedReindex Gm X _ i hi), Category.assoc, hj, ← Category.assoc,
      mapO_comp]
  obtain ⟨ρ, hρ⟩ := exists_gO j y (range_of_nilpotent φ hφs hφk y (by
    rw [hy]
    rintro _ ⟨p, rfl⟩
    exact ⟨(mapO ((cO B₀).comp π)).left p, rfl⟩))
  refine ⟨ρ, hρ, fun c n => ?_⟩
  have h2 : φ.comp ρ = (cO B₀).comp π := by
    refine gO_inj j ?_
    rw [← mapO_comp, Category.assoc, ← hρ, hy]
  rw [← hφc]
  have h3 : φ (ρ c) = LaurentPolynomial.C (π c) * T 0 := by
    rw [T_zero, _root_.mul_one]
    exact congr($h2 c)
  rw [h3, coeff_CT]
  simp only [eq_comm]

omit [IsOpenImmersion j.left] in
/-- Evaluations of the coaction. -/
private theorem exists_act_eval {ρ : C₀ →ₐ[ℂ] (Nb π)[T;T⁻¹]}
    (hρ : act (tU (Nb π)) (mapO (cO (Nb π)) ≫ mapO (mkN π) ≫ j) = mapO ρ ≫ j)
    (ψ : Nb π →ₐ[ℂ] R) (g : Rˣ) : ∃ r : C₀ →ₐ[ℂ] R,
      act g (mapO ψ ≫ mapO (mkN π) ≫ j) = mapO r ≫ j ∧
        ∀ c, r c = eval₂ ψ.toRingHom g (ρ c) := by
  let ev : (Nb π)[T;T⁻¹] →ₐ[ℂ] R :=
    { __ := eval₂ ψ.toRingHom g
      commutes' := fun r => by
        change eval₂ _ _ (algebraMap ℂ (Nb π)[T;T⁻¹] r) = _
        rw [← (cO (Nb π)).commutes]
        refine (eval₂_C _ _ _).trans ?_
        exact ψ.commutes r }
  have hu : (Units.map (ev : (Nb π)[T;T⁻¹] →* R) (tU (Nb π))) = g := by
    ext1
    refine (eval₂_T _ _ 1).trans ?_
    rw [zpow_one]
  have hC : ev.comp (cO (Nb π)) = ψ := AlgHom.ext fun c => eval₂_C _ _ _
  have hC' : mapO ev ≫ mapO (cO (Nb π)) = mapO ψ := by rw [mapO_comp, hC]
  refine ⟨ev.comp ρ, ?_, fun c => rfl⟩
  rw [← mapO_comp, Category.assoc, ← hρ, act_nat, hu, ← Category.assoc (mapO ev), hC']

private theorem act_eval {ρ : C₀ →ₐ[ℂ] (Nb π)[T;T⁻¹]}
    (hρ : act (tU (Nb π)) (mapO (cO (Nb π)) ≫ mapO (mkN π) ≫ j) = mapO ρ ≫ j)
    (ψ : Nb π →ₐ[ℂ] R) (g : Rˣ) (r : C₀ →ₐ[ℂ] R)
    (h : act g (mapO ψ ≫ mapO (mkN π) ≫ j) = mapO r ≫ j) (c : C₀) :
    r c = eval₂ ψ.toRingHom g (ρ c) := by
  obtain ⟨r', h', hr'⟩ := exists_act_eval j π hρ ψ g
  rw [← hr', gO_inj j (h.symm.trans h')]

include hi hj hπ HU in
/-- No nonzero element of the conormal module of the fixed locus is fixed by a general point. -/
private theorem KBgeo (t : ℂˣ) (ht : ∀ n : ℤ, n ≠ 0 → t ^ n ≠ 1) (rt : C₀ →ₐ[ℂ] Nb π)
    (hrt : act (Units.map (algebraMap ℂ (Nb π)).toMonoidHom t) (mapO (mkN π) ≫ j) = mapO rt ≫ j)
    (c : C₀) (hc : π c = 0) (s : C₀) (hs : mkN π s * (rt c - mkN π c) = 0) :
    s * c ∈ (RingHom.ker π.toRingHom) ^ 2 := by
  classical
  obtain ⟨ρ₀, hρ₀, hρc⟩ := exists_coaction j i hi jF π hπ hj
  have hker : ∀ a ∈ (RingHom.ker π.toRingHom) ^ 2, ρ₀ a = 0 := by
    have h1 : ∀ a ∈ RingHom.ker π.toRingHom, ρ₀ a ∈ (idN π).map
        (LaurentPolynomial.C : Nb π →+* (Nb π)[T;T⁻¹]) := fun a ha =>
      laurent_mem_map_C _ _ fun n => by
        change resN π _ = 0
        rw [hρc, show π a = 0 from ha, ite_self]
    have h2 : (RingHom.ker π.toRingHom).map ρ₀.toRingHom ≤ (idN π).map
        (LaurentPolynomial.C : Nb π →+* (Nb π)[T;T⁻¹]) := Ideal.map_le_iff_le_comap.2 h1
    intro a ha
    have ha' : a ∈ RingHom.ker π.toRingHom * RingHom.ker π.toRingHom := by rwa [← pow_two]
    have h3 := Ideal.mem_map_of_mem ρ₀.toRingHom ha'
    rw [Ideal.map_mul] at h3
    have h4 := Ideal.mul_mono h2 h2 h3
    rw [← Ideal.map_mul, idN_sq, Ideal.map_bot, Ideal.mem_bot] at h4
    exact h4
  let ρ : Nb π →ₐ[ℂ] (Nb π)[T;T⁻¹] := Ideal.Quotient.liftₐ _ ρ₀ hker
  have hρ : ∀ a, ρ (mkN π a) = ρ₀ a := fun a => rfl
  have hρρ : ρ.comp (mkN π) = ρ₀ := AlgHom.ext hρ
  have hunit : ∀ a, eval₂ (RingHom.id (Nb π)) 1 (ρ₀ a) = mkN π a := fun a =>
    (act_eval j π hρ₀ (AlgHom.id ℂ _) 1 (mkN π) (by
      rw [act_one, mapO_id, Category.id_comp]) a).symm
  have hsum : ∀ (x : (Nb π)ˣ) (p : (Nb π)[T;T⁻¹]), eval₂ (RingHom.id (Nb π)) x p =
      ∑ n ∈ p.coeff.support, p.coeff n * (x ^ n : (Nb π)ˣ) := by
    intro x p
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [single_eq_C_mul_T, eval₂_C_mul_T]
    rfl
  have hassoc : ∀ a n, ρ ((ρ₀ a).coeff n) = LaurentPolynomial.C ((ρ₀ a).coeff n) * T n := by
    intro a n
    obtain ⟨r, hr, hrc⟩ := exists_act_eval j π hρ₀ ((cO (Nb π)[T;T⁻¹]).comp ρ) (tU (Nb π)[T;T⁻¹])
    have h1 : act (tU (Nb π)[T;T⁻¹]) (mapO ((cO (Nb π)[T;T⁻¹]).comp ρ) ≫ mapO (mkN π) ≫ j) =
        act (tU (Nb π)[T;T⁻¹] * Units.map ((cO (Nb π)[T;T⁻¹] : (Nb π)[T;T⁻¹] →*
          (Nb π)[T;T⁻¹][T;T⁻¹])) (tU (Nb π)))
          (mapO ((cO (Nb π)[T;T⁻¹]).comp (cO (Nb π))) ≫ mapO (mkN π) ≫ j) := by
      rw [← mapO_comp, Category.assoc, ← Category.assoc (mapO ρ), mapO_comp, hρρ, ← hρ₀, act_nat,
        act_mul, ← Category.assoc (mapO (cO (Nb π)[T;T⁻¹])), mapO_comp]
    have h2 := act_eval j π hρ₀ _ _ r (h1.symm.trans hr) a
    rw [hrc] at h2
    have h3 := congrArg (fun p : (Nb π)[T;T⁻¹][T;T⁻¹] => p.coeff n) h2
    refine Eq.trans ?_ (h3.trans ?_)
    · exact (coeff_eval₂_tU ρ.toRingHom (ρ₀ a) n).symm
    · exact coeff_eval₂_two (ρ₀ a) n
  have hrt' : ∀ a, rt a = eval₂ (RingHom.id (Nb π)) (Units.map (algebraMap ℂ (Nb π)).toMonoidHom t)
      (ρ₀ a) := fun a => act_eval j π hρ₀ (AlgHom.id ℂ _) _ rt (by
        rw [mapO_id, Category.id_comp, hrt]) a
  have hcon : ∀ (g : (Nb π)ˣ) a, resN π (eval₂ (RingHom.id (Nb π)) g (ρ₀ a)) = π a := by
    intro g a
    rw [hsum, map_sum]
    by_cases h0 : (0 : ℤ) ∈ (ρ₀ a).coeff.support
    · rw [Finset.sum_eq_single_of_mem 0 h0]
      · rw [zpow_zero, Units.val_one, _root_.mul_one, hρc, ite_eq_left rfl]
      · intro n _ hn
        rw [map_mul, hρc, ite_eq_right hn, zero_mul]
    · have h1 : π a = 0 := by
        have h2 := hρc a 0
        rw [Finsupp.notMem_support_iff.1 h0, map_zero, ite_eq_left rfl] at h2
        exact h2.symm
      rw [h1]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn0 : n ≠ 0 := fun h => h0 (h ▸ hn)
      rw [map_mul, hρc, ite_eq_right hn0, zero_mul]
  have huniv : idN π ≤ Ideal.span {x | ∃ c n, n ≠ 0 ∧ x = (ρ c).coeff n} := by
    let N' : Ideal (Nb π) := Ideal.span {x | ∃ c n, n ≠ 0 ∧ x = (ρ c).coeff n}
    have hN' : N' ≤ idN π := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨a, n, hn, rfl⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      change resN π ((ρ₀ a).coeff n) = 0
      rw [hρc, ite_eq_right hn]
    let q' : Nb π →ₐ[ℂ] (Nb π ⧸ N') := Ideal.Quotient.mkₐ ℂ N'
    have hq' : ∀ a n, n ≠ 0 → q' ((ρ₀ a).coeff n) = 0 := fun a n hn =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨mkN π a, n, hn, rfl⟩)
    have hq0 : ∀ a, q' ((ρ₀ a).coeff 0) = q' (mkN π a) := by
      intro a
      rw [← hunit a, hsum, map_sum]
      by_cases h0 : (0 : ℤ) ∈ (ρ₀ a).coeff.support
      · rw [Finset.sum_eq_single_of_mem 0 h0]
        · simp
        · intro n _ hn
          rw [map_mul, hq' a n hn, zero_mul]
      · rw [Finsupp.notMem_support_iff.1 h0, map_zero]
        refine (Finset.sum_eq_zero fun n hn => ?_).symm
        have hn0 : n ≠ 0 := fun h => h0 (h ▸ hn)
        rw [map_mul, hq' a n hn0, zero_mul]
    have h1 := HU (Nb π ⧸ N') (q'.comp (mkN π)) (by
        intro d
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective d
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact ⟨a, rfl⟩) (fun a ha => hN' (Ideal.Quotient.eq_zero_iff_mem.1 ha))
      (fun a b ha hb => by
        have h0 : mkN π (a * b) = 0 := by
          rw [mkN_eq_zero, pow_two]
          exact Ideal.mul_mem_mul ha hb
        rw [AlgHom.comp_apply, h0, map_zero]) (by
        refine fixed_of_act _ ?_
        obtain ⟨r, hr, hrc⟩ := exists_act_eval j π hρ₀ ((cO (Nb π ⧸ N')).comp q') (tU (Nb π ⧸ N'))
        have h2 : r = ((cO (Nb π ⧸ N')).comp q').comp (mkN π) := by
          refine AlgHom.ext fun a => ?_
          rw [hrc]
          refine LaurentPolynomial.ext fun n => ?_
          refine (coeff_eval₂_tU q'.toRingHom (ρ₀ a) n).trans ?_
          have h3 : (((cO (Nb π ⧸ N')).comp q').comp (mkN π)) a =
              LaurentPolynomial.C (q' (mkN π a)) * T 0 := by
            rw [T_zero, _root_.mul_one]; rfl
          rw [h3, coeff_CT]
          split_ifs with hn
          · rw [← hn]; exact hq0 a
          · exact hq' a n (Ne.symm hn)
        have h4 : mapO (cO (Nb π ⧸ N')) ≫ mapO (q'.comp (mkN π)) ≫ j =
            mapO ((cO (Nb π ⧸ N')).comp q') ≫ mapO (mkN π) ≫ j := by
          rw [← Category.assoc, mapO_comp, ← Category.assoc, mapO_comp, AlgHom.comp_assoc]
        rw [h4, hr, h2, ← mapO_comp, Category.assoc])
    intro b hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact Ideal.Quotient.eq_zero_iff_mem.1 (h1 a hb)
  have h1 : rt s - mkN π s ∈ idN π := by
    change resN π (rt s - mkN π s) = 0
    rw [map_sub, hrt', hcon, resN_mk, sub_self]
  have h2 : rt c ∈ idN π := by
    change resN π (rt c) = 0
    rw [hrt', hcon, hc]
  have h3 : (rt s - mkN π s) * rt c = 0 := by
    have := Ideal.mul_mem_mul h1 h2
    rwa [idN_sq, Ideal.mem_bot] at this
  have h4 := noInvariantsOfWeights (idN π) (idN_sq π) ρ (fun b n hn => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      change resN π ((ρ₀ a).coeff n) = 0
      rw [hρc, ite_eq_right hn]) (fun b => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact hunit a) (fun b n => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact hassoc a n) huniv t ht (mkN π (s * c)) (by
      change resN π (mkN π (s * c)) = 0
      rw [resN_mk, map_mul, hc, mul_zero]) (by
      refine (hrt' (s * c)).symm.trans ?_
      rw [map_mul, map_mul]
      rw [sub_mul, sub_eq_zero] at h3
      rw [h3, ← sub_eq_zero, ← mul_sub]
      exact hs)
  exact (mkN_eq_zero π _).1 h4

end main

end chart

end

/-! ### Homology of complexes of modules in terms of elements -/

noncomputable section

open CategoryTheory Limits Opposite Category

universe u v
variable {R : Type u} [Ring R]

section short
variable (S : ShortComplex (ModuleCat.{v} R))

/-- The homology class of a cycle. -/
private def cls (z : S.X₂) (hz : S.g z = 0) : S.homology :=
  S.homologyπ (S.moduleCatCyclesIso.inv ⟨z, hz⟩)

private theorem i_cyc (z : S.X₂) (hz : S.g z = 0) :
    S.iCycles (S.moduleCatCyclesIso.inv ⟨z, hz⟩) = z :=
  congr($(S.moduleCatCyclesIso_inv_iCycles) ⟨z, hz⟩)

private theorem iCycles_injective : Function.Injective S.iCycles :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

private theorem cls_surjective (h : S.homology) : ∃ z hz, cls S z hz = h := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance h
  have hc : S.g (S.iCycles c) = 0 := congr($(S.iCycles_g) c)
  refine ⟨S.iCycles c, hc, ?_⟩
  rw [cls]
  congr 1
  exact iCycles_injective S (i_cyc S _ hc)

private theorem cls_eq_zero_iff (z : S.X₂) (hz : S.g z = 0) : cls S z hz = 0 ↔ ∃ y, S.f y = z := by
  have ex : (ShortComplex.mk _ _ S.toCycles_comp_homologyπ).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ S.homologyIsCokernel
  rw [ShortComplex.moduleCat_exact_iff] at ex
  constructor
  · intro h
    obtain ⟨y, hy⟩ := ex _ h
    refine ⟨y, ?_⟩
    have := congrArg S.iCycles hy
    rw [i_cyc] at this
    rw [← this]
    exact congr($(S.toCycles_i.symm) y)
  · rintro ⟨y, rfl⟩
    have h1 : S.moduleCatCyclesIso.inv ⟨S.f y, hz⟩ = S.toCycles y := by
      apply iCycles_injective S
      rw [i_cyc]
      exact congr($(S.toCycles_i.symm) y)
    rw [cls, h1]
    exact congr($(S.toCycles_comp_homologyπ) y)

private theorem cls_sub (z z' : S.X₂) (hz : S.g z = 0) (hz' : S.g z' = 0) :
    cls S z hz - cls S z' hz' = cls S (z - z') (by rw [map_sub, hz, hz', sub_zero]) := by
  rw [cls, cls, cls, ← map_sub]
  congr 1
  apply iCycles_injective S
  rw [map_sub, i_cyc, i_cyc, i_cyc]

variable {S}

private theorem homologyMap_cls {S' : ShortComplex (ModuleCat.{v} R)} (φ : S ⟶ S') (z : S.X₂)
    (hz : S.g z = 0) :
    ShortComplex.homologyMap φ (cls S z hz) = cls S' (φ.τ₂ z) (by
      have := congr($(φ.comm₂₃) z)
      change S'.g (φ.τ₂ z) = 0
      refine this.trans ?_
      change φ.τ₃ (S.g z) = 0
      rw [hz, map_zero]) := by
  rw [cls, cls]
  refine (congr($(ShortComplex.homologyπ_naturality φ) _)).trans ?_
  change S'.homologyπ (ShortComplex.cyclesMap φ _) = _
  congr 1
  apply iCycles_injective S'
  rw [i_cyc]
  refine (congr($(ShortComplex.cyclesMap_i φ) _)).trans ?_
  change φ.τ₂ (S.iCycles _) = _
  rw [i_cyc]

private theorem lift_boundary {S' : ShortComplex (ModuleCat.{v} R)} (φ : S ⟶ S')
    [Mono (ShortComplex.homologyMap φ)] (z : S.X₂) (hz : S.g z = 0) (y : S'.X₁)
    (h : S'.f y = φ.τ₂ z) : ∃ y', S.f y' = z := by
  rw [← cls_eq_zero_iff S z hz]
  apply (ModuleCat.mono_iff_injective (ShortComplex.homologyMap φ)).1 inferInstance
  rw [homologyMap_cls]
  refine Eq.trans ?_ (map_zero _).symm
  rw [cls_eq_zero_iff]
  exact ⟨y, h⟩

private theorem lift_cycle {S' : ShortComplex (ModuleCat.{v} R)} (φ : S ⟶ S')
    [Epi (ShortComplex.homologyMap φ)] (z : S'.X₂) (hz : S'.g z = 0) :
    ∃ z', S.g z' = 0 ∧ ∃ y, S'.f y = z - φ.τ₂ z' := by
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective (ShortComplex.homologyMap φ)).1 inferInstance
    (cls S' z hz)
  obtain ⟨z', hz', rfl⟩ := cls_surjective S c
  refine ⟨z', hz', ?_⟩
  rw [homologyMap_cls, eq_comm, ← sub_eq_zero, cls_sub, cls_eq_zero_iff] at hc
  exact hc

private theorem mono_homologyMap {S' : ShortComplex (ModuleCat.{v} R)} (φ : S ⟶ S')
    (h : ∀ z, S.g z = 0 → ∀ y, S'.f y = φ.τ₂ z → ∃ y', S.f y' = z) :
    Mono (ShortComplex.homologyMap φ) := by
  rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨z, hz, rfl⟩ := cls_surjective S c
  rw [homologyMap_cls, cls_eq_zero_iff] at hc
  obtain ⟨y, hy⟩ := hc
  exact (cls_eq_zero_iff S z hz).2 (h z hz y hy)

private theorem epi_homologyMap {S' : ShortComplex (ModuleCat.{v} R)} (φ : S ⟶ S')
    (h : ∀ z, S'.g z = 0 → ∃ z', S.g z' = 0 ∧ ∃ y, S'.f y = z - φ.τ₂ z') :
    Epi (ShortComplex.homologyMap φ) := by
  rw [ModuleCat.epi_iff_surjective]
  intro c
  obtain ⟨z, hz, rfl⟩ := cls_surjective S' c
  obtain ⟨z', hz', y, hy⟩ := h z hz
  refine ⟨cls S z' hz', ?_⟩
  rw [homologyMap_cls, eq_comm, ← sub_eq_zero, cls_sub, cls_eq_zero_iff]
  exact ⟨y, hy⟩

end short

section complex
variable {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex (ModuleCat.{v} R) c}
  (f : K ⟶ L) {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k)
include hi hk

private theorem cx_lift_boundary [Mono (HomologicalComplex.homologyMap f j)] (z : K.X j)
    (hz : K.d j k z = 0) (y : L.X i) (h : L.d i j y = f.f j z) : ∃ y', K.d i j y' = z := by
  subst hi hk
  have : Mono (ShortComplex.homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) c j).map f)) :=
    inferInstanceAs (Mono (HomologicalComplex.homologyMap f j))
  exact lift_boundary ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) c j).map f)
    z hz y h

private theorem cx_lift_cycle [Epi (HomologicalComplex.homologyMap f j)] (z : L.X j)
    (hz : L.d j k z = 0) : ∃ z', K.d j k z' = 0 ∧ ∃ y, L.d i j y = z - f.f j z' := by
  subst hi hk
  have : Epi (ShortComplex.homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) c j).map f)) :=
    inferInstanceAs (Epi (HomologicalComplex.homologyMap f j))
  exact lift_cycle ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) c j).map f) z hz

private theorem cx_mono (h : ∀ z, K.d j k z = 0 → ∀ y, L.d i j y = f.f j z → ∃ y', K.d i j y' = z) :
    Mono (HomologicalComplex.homologyMap f j) := by
  subst hi hk
  exact mono_homologyMap ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) c j).map f) h

private theorem cx_epi
    (h : ∀ z, L.d j k z = 0 → ∃ z', K.d j k z' = 0 ∧ ∃ y, L.d i j y = z - f.f j z') :
    Epi (HomologicalComplex.homologyMap f j) := by
  subst hi hk
  exact epi_homologyMap ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) c j).map f) h

end complex

end

/-! ### Stalks of sheaves of modules -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry

variable {W : Scheme.{0}} (w : W)

/-- A germ of ring and a germ of module are defined on a common neighbourhood. -/
private theorem exists_common (M : W.Modules) (r : W.presheaf.stalk w)
    (m : TopCat.Presheaf.stalk (C := Ab) M.presheaf w) :
    ∃ (U : W.Opens) (hx : w ∈ U) (r' : Γ(W, U)) (m' : Γ(M, U)),
      W.presheaf.germ U w hx r' = r ∧ TopCat.Presheaf.germ M.presheaf U w hx m' = m := by
  obtain ⟨U, hU, r', rfl⟩ := W.presheaf.exists_germ_eq r
  obtain ⟨V, hV, m', rfl⟩ := M.presheaf.exists_germ_eq m
  refine ⟨U ⊓ V, ⟨hU, hV⟩, W.presheaf.map (homOfLE inf_le_left).op r',
    M.presheaf.map (homOfLE inf_le_right).op m', ?_, ?_⟩
  · exact W.presheaf.germ_res_apply _ _ _ _
  · exact M.presheaf.germ_res_apply _ _ _ _

/-- The stalk functor from modules on a scheme to modules over the local ring. -/
private def stalkF : W.Modules ⥤ ModuleCat.{0} (W.presheaf.stalk w) where
  obj M := ModuleCat.of _ (TopCat.Presheaf.stalk (C := Ab) M.presheaf w)
  map {M N} φ := ModuleCat.ofHom
    { toFun := (TopCat.Presheaf.stalkFunctor Ab w).map φ.mapPresheaf
      map_add' := by intro a b; exact map_add _ _ _
      map_smul' := by
        intro r m
        obtain ⟨U, hx, r', m', rfl, rfl⟩ := exists_common w M r m
        rw [← Scheme.Modules.germ_smul]
        erw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
          TopCat.Presheaf.stalkFunctor_map_germ_apply]
        change _ = W.presheaf.germ U w hx r' • _
        rw [← Scheme.Modules.germ_smul]
        congr 1
        exact φ.app_smul r' m' }
  map_id M := by
    ext x
    exact congr($((TopCat.Presheaf.stalkFunctor Ab w).map_id M.presheaf) x)
  map_comp {M N K} φ ψ := by
    ext x
    exact congr($((TopCat.Presheaf.stalkFunctor Ab w).map_comp φ.mapPresheaf ψ.mapPresheaf) x)

/-- The germ of a section. -/
private def germ (M : W.Modules) (U : W.Opens) (hx : w ∈ U) : Γ(M, U) →+ (stalkF w).obj M :=
  (TopCat.Presheaf.germ M.presheaf U w hx).hom

private theorem germ_map {M N : W.Modules} (φ : M ⟶ N) (U : W.Opens) (hx : w ∈ U) (m : Γ(M, U)) :
    (stalkF w).map φ (germ w M U hx m) = germ w N U hx (φ.app U m) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U w hx φ.mapPresheaf m

end

/-! ### Skyscraper modules -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry

variable {W : Scheme.{0}} (w : W)

/-- The skyscraper presheaf of abelian groups. -/
private def skyAb (N : ModuleCat.{0} (W.presheaf.stalk w)) : TopCat.Presheaf Ab W where
  obj U := AddCommGrpCat.of (PLift (w ∈ U.unop) → N)
  map f := AddCommGrpCat.ofHom
    { toFun := fun n h => n ⟨f.unop.le h.down⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem skyAb_isSheaf (N : ModuleCat.{0} (W.presheaf.stalk w)) : (skyAb w N).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  classical
  have key : ∀ (i j : ι) (hi : w ∈ U i) (hj : w ∈ U j),
      (sf i : PLift (w ∈ U i) → N) ⟨hi⟩ = (sf j : PLift (w ∈ U j) → N) ⟨hj⟩ := fun i j hi hj =>
    congrFun (hsf i j) ⟨⟨hi, hj⟩⟩
  refine ⟨fun h => (sf (Opens.mem_iSup.1 h.down).choose : PLift (w ∈ U _) → N)
    ⟨(Opens.mem_iSup.1 h.down).choose_spec⟩, fun i => ?_, fun s hs => ?_⟩
  · funext h
    exact key _ _ _ _
  · funext h
    exact congrFun (hs (Opens.mem_iSup.1 h.down).choose) ⟨(Opens.mem_iSup.1 h.down).choose_spec⟩

private instance instModuleSkyAb (N : ModuleCat.{0} (W.presheaf.stalk w)) (U : (Opens W)ᵒᵖ) :
    Module (W.ringCatSheaf.obj.obj U) ((skyAb w N).obj U) :=
  letI (h : PLift (w ∈ U.unop)) : Module (W.presheaf.obj U) N :=
    Module.compHom N (W.presheaf.germ U.unop w h.down).hom
  inferInstanceAs (Module (W.presheaf.obj U) (PLift (w ∈ U.unop) → N))

/-- The skyscraper module. -/
private def sky (N : ModuleCat.{0} (W.presheaf.stalk w)) : W.Modules where
  val := PresheafOfModules.ofPresheaf (skyAb w N) (by
    intro U V f r n
    funext h
    have e : (W.presheaf.germ V.unop w h.down).hom ((W.presheaf.map f).hom r) =
        (W.presheaf.germ U.unop w (f.unop.le h.down)).hom r := by
      have := W.presheaf.germ_res f.unop w h.down
      exact congr($this r)
    change (W.presheaf.germ U.unop w (f.unop.le h.down)).hom r •
        (n : PLift (w ∈ U.unop) → N) ⟨f.unop.le h.down⟩ =
      (W.presheaf.germ V.unop w h.down).hom ((W.presheaf.map f).hom r) •
        (n : PLift (w ∈ U.unop) → N) ⟨f.unop.le h.down⟩
    rw [e])
  isSheaf := skyAb_isSheaf w N

/-- Sections of the skyscraper module over an open containing the point. -/
private def skyEval (N : ModuleCat.{0} (W.presheaf.stalk w)) (U : W.Opens) (hU : w ∈ U) :
    Γ(sky w N, U) →+ N where
  toFun n := (n : PLift (w ∈ U) → N) ⟨hU⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem skyEval_smul (N : ModuleCat.{0} (W.presheaf.stalk w)) (U : W.Opens) (hU : w ∈ U)
    (r : Γ(W, U)) (n : Γ(sky w N, U)) :
    skyEval w N U hU (r • n) = W.presheaf.germ U w hU r • skyEval w N U hU n := rfl

private theorem sky_ext (N : ModuleCat.{0} (W.presheaf.stalk w)) (U : W.Opens)
    (n n' : Γ(sky w N, U))
    (h : ∀ hU : w ∈ U, skyEval w N U hU n = skyEval w N U hU n') : n = n' :=
  funext fun hU => h hU.down

/-- Maps to a skyscraper module. -/
private def toSky (M : W.Modules) (N : ModuleCat.{0} (W.presheaf.stalk w))
    (l : (stalkF w).obj M ⟶ N) :
    M ⟶ sky w N where
  val :=
    { app U := ModuleCat.ofHom
        (Y := (sky w N).val.obj U)
        { toFun := fun (m : M.val.obj U) => (fun h => l (germ w M U.unop h.down m) :
            PLift (w ∈ U.unop) → N)
          map_add' := by
            intro a b
            funext h
            change l (germ w M U.unop h.down (a + b)) =
              l (germ w M U.unop h.down a) + l (germ w M U.unop h.down b)
            rw [← map_add]
            congr 1
            exact map_add (germ w M U.unop h.down) a b
          map_smul' := by
            intro r m
            funext h
            change l (germ w M U.unop h.down (r • m)) = W.presheaf.germ U.unop w h.down r •
              l (germ w M U.unop h.down m)
            rw [← l.hom.map_smul]
            congr 1
            exact Scheme.Modules.germ_smul M w U.unop h.down r m }
      naturality := by
        intro U V f
        ext m
        funext h
        change l (germ w M V.unop h.down (M.presheaf.map f m)) = l (germ w M U.unop _ m)
        congr 1
        exact TopCat.Presheaf.germ_res_apply M.presheaf f.unop w h.down m }

private theorem skyEval_toSky (M : W.Modules) (N : ModuleCat.{0} (W.presheaf.stalk w))
    (l : (stalkF w).obj M ⟶ N) (U : W.Opens) (hU : w ∈ U) (m : Γ(M, U)) :
    skyEval w N U hU ((toSky w M N l).app U m) = l (germ w M U hU m) := rfl

/-- Two maps out of a stalk agree if they agree on germs. -/
private theorem stalkF_hom_ext {M : W.Modules} {N : ModuleCat.{0} (W.presheaf.stalk w)}
    (f g : (stalkF w).obj M ⟶ N)
    (h : ∀ (U : W.Opens) (hU : w ∈ U) (m : Γ(M, U)), f (germ w M U hU m) = g (germ w M U hU m)) :
    f = g := by
  ext x
  obtain ⟨U, hU, m, rfl⟩ := M.presheaf.exists_germ_eq x
  exact h U hU m

/-- The map from the stalk attached to a map to a skyscraper module. -/
private def fromSkyAb (M : W.Modules) (N : ModuleCat.{0} (W.presheaf.stalk w)) (f : M ⟶ sky w N) :
    TopCat.Presheaf.stalk (C := Ab) M.presheaf w ⟶ AddCommGrpCat.of N :=
  colimit.desc _
    { pt := AddCommGrpCat.of N
      ι :=
        { app := fun U => AddCommGrpCat.ofHom ((skyEval w N _ U.unop.property).comp (f.app _).hom)
          naturality := fun U V i => by
            ext m
            change skyEval w N _ _ (f.app _ (M.presheaf.map _ m)) = skyEval w N _ _ (f.app _ m)
            have := congr($(f.mapPresheaf.naturality ((OpenNhds.inclusion w).map i.unop).op) m)
            erw [this]
            rfl } }

private theorem fromSkyAb_germ (M : W.Modules) (N : ModuleCat.{0} (W.presheaf.stalk w))
    (f : M ⟶ sky w N)
    (U : W.Opens) (hU : w ∈ U) (m : Γ(M, U)) :
    fromSkyAb w M N f (germ w M U hU m) = skyEval w N U hU (f.app U m) := by
  have := colimit.ι_desc (F := (OpenNhds.inclusion w).op ⋙ M.presheaf)
    { pt := AddCommGrpCat.of N
      ι :=
        { app := fun U => AddCommGrpCat.ofHom ((skyEval w N _ U.unop.property).comp (f.app _).hom)
          naturality := fun U V i => by
            ext m
            change skyEval w N _ _ (f.app _ (M.presheaf.map _ m)) = skyEval w N _ _ (f.app _ m)
            have := congr($(f.mapPresheaf.naturality ((OpenNhds.inclusion w).map i.unop).op) m)
            erw [this]
            rfl } } (op ⟨U, hU⟩)
  exact congr($this m)

/-- The linear map from the stalk attached to a map to a skyscraper module. -/
private def fromSky (M : W.Modules) (N : ModuleCat.{0} (W.presheaf.stalk w)) (f : M ⟶ sky w N) :
    (stalkF w).obj M ⟶ N :=
  ModuleCat.ofHom
    { toFun := fromSkyAb w M N f
      map_add' := fun a b => map_add (fromSkyAb w M N f).hom a b
      map_smul' := by
        intro r m
        obtain ⟨U, hx, r', m', rfl, rfl⟩ := exists_common w M r m
        rw [← Scheme.Modules.germ_smul]
        change fromSkyAb w M N f (germ w M U hx (r' • m')) =
          W.presheaf.germ U w hx r' • fromSkyAb w M N f (germ w M U hx m')
        rw [fromSkyAb_germ, fromSkyAb_germ, f.app_smul, skyEval_smul] }

private theorem fromSky_germ (M : W.Modules) (N : ModuleCat.{0} (W.presheaf.stalk w))
    (f : M ⟶ sky w N)
    (U : W.Opens) (hU : w ∈ U) (m : Γ(M, U)) :
    fromSky w M N f (germ w M U hU m) = skyEval w N U hU (f.app U m) :=
  fromSkyAb_germ w M N f U hU m

/-- Functoriality of skyscraper modules. -/
private def skyMap {N N' : ModuleCat.{0} (W.presheaf.stalk w)} (l : N ⟶ N') : sky w N ⟶ sky w N' :=
  toSky w _ _ (fromSky w _ _ (𝟙 (sky w N)) ≫ l)

private theorem skyEval_skyMap {N N' : ModuleCat.{0} (W.presheaf.stalk w)} (l : N ⟶ N')
    (U : W.Opens)
    (hU : w ∈ U) (n : Γ(sky w N, U)) :
    skyEval w N' U hU ((skyMap w l).app U n) = l (skyEval w N U hU n) :=
  (skyEval_toSky w _ _ _ U hU n).trans
    (congrArg l (fromSky_germ w _ _ (𝟙 (sky w N)) U hU n))

/-- The skyscraper functor. -/
private def skyF : ModuleCat.{0} (W.presheaf.stalk w) ⥤ W.Modules where
  obj N := sky w N
  map l := skyMap w l
  map_id N := by
    ext U n
    exact sky_ext w _ _ _ _ fun hU => skyEval_skyMap w (𝟙 N) U hU n
  map_comp {N N' N''} l l' := by
    ext U n
    refine sky_ext w _ _ _ _ fun hU => ?_
    refine (skyEval_skyMap w (l ≫ l') U hU n).trans ?_
    refine Eq.trans ?_ (skyEval_skyMap w l' U hU ((skyMap w l).app U n)).symm
    rw [skyEval_skyMap]
    rfl

/-- The stalk functor is left adjoint to the skyscraper functor. -/
private def stalkSkyAdj : stalkF w ⊣ skyF w :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N =>
        { toFun := toSky w M N
          invFun := fromSky w M N
          left_inv := fun l => stalkF_hom_ext w _ _ fun U hU m => by
            rw [fromSky_germ, skyEval_toSky]
          right_inv := fun f => by
            ext U m
            exact sky_ext w _ _ _ _ fun hU =>
              (skyEval_toSky w M N _ U hU m).trans (fromSky_germ w M N f U hU m) }
      homEquiv_naturality_left_symm := fun {M' M N} f g => stalkF_hom_ext w _ _ fun U hU m => by
        refine (fromSky_germ w M' N (f ≫ g) U hU m).trans ?_
        refine Eq.trans ?_ (congrArg (fromSky w M N g) (germ_map w f U hU m)).symm
        exact (fromSky_germ w M N g U hU (f.app U m)).symm
      homEquiv_naturality_right := fun {M N N'} l l' => by
        ext U m
        refine sky_ext w _ _ _ _ fun hU => ?_
        refine (skyEval_toSky w M N' (l ≫ l') U hU m).trans ?_
        refine Eq.trans ?_ (skyEval_skyMap w l' U hU ((toSky w M N l).app U m)).symm
        rw [skyEval_toSky]
        rfl }

private instance instStalkIsLeftAdjoint : (stalkF w).IsLeftAdjoint := (stalkSkyAdj w).isLeftAdjoint

end

/-! ### Stalks of pullbacks -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry

variable {W X : Scheme.{0}} (f : W ⟶ X) (w : W)

/-- The local ring map. -/
private abbrev locMap : X.presheaf.stalk (f w) →+* W.presheaf.stalk w := (f.stalkMap w).hom

private theorem locMap_germ (U : X.Opens) (hU : f w ∈ U) (r : Γ(X, U)) :
    locMap f w (X.presheaf.germ U (f w) hU r) = W.presheaf.germ (f ⁻¹ᵁ U) w hU (f.app U r) :=
  f.germ_stalkMap_apply U w hU r

/-- The unit of pullback and pushforward on sections. -/
private def unitSec (M : X.Modules) (U : X.Opens) :
    Γ(M, U) →+ Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U) :=
  (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U).hom

/-- The identification of a pushed skyscraper module. -/
private def skyPush (N : ModuleCat.{0} (W.presheaf.stalk w)) :
    sky (f w) ((ModuleCat.restrictScalars (locMap f w)).obj N) ⟶
      (Scheme.Modules.pushforward f).obj (sky w N) where
  val :=
    { app U := ModuleCat.ofHom
        (X := (sky (f w) ((ModuleCat.restrictScalars (locMap f w)).obj N)).val.obj U)
        (Y := ((Scheme.Modules.pushforward f).obj (sky w N)).val.obj U)
        { toFun := fun n => n
          map_add' := fun _ _ => rfl
          map_smul' := by
            intro r n
            funext h
            change locMap f w (X.presheaf.germ U.unop (f w) h.down r) •
                ((n : PLift (f w ∈ U.unop) → N) h) =
              W.presheaf.germ (f ⁻¹ᵁ U.unop) w h.down (f.app U.unop r) •
                ((n : PLift (f w ∈ U.unop) → N) h)
            rw [locMap_germ] }
      naturality := by intro U V g; rfl }

/-- The natural semilinear map from the stalk to the stalk of the pullback. -/
private def pullLin (M : X.Modules) : (stalkF (f w)).obj M ⟶
    (ModuleCat.restrictScalars (locMap f w)).obj
      ((stalkF w).obj ((Scheme.Modules.pullback f).obj M)) :=
  fromSky (f w) M _ ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
    (Scheme.Modules.pushforward f).map (toSky w _ _ (𝟙 _)) ≫
      { val :=
          { app U := ModuleCat.ofHom
              (Y := (sky (f w) ((ModuleCat.restrictScalars (locMap f w)).obj
                ((stalkF w).obj ((Scheme.Modules.pullback f).obj M)))).val.obj U)
              (X := ((Scheme.Modules.pushforward f).obj (sky w
                ((stalkF w).obj ((Scheme.Modules.pullback f).obj M)))).val.obj U)
              { toFun := fun n => n
                map_add' := fun _ _ => rfl
                map_smul' := by
                  intro r n
                  exact (((skyPush f w ((stalkF w).obj
                    ((Scheme.Modules.pullback f).obj M))).val.app U).hom.map_smul r n).symm }
            naturality := by intro U V g; rfl } })

private theorem pullLin_germ (M : X.Modules) (U : X.Opens) (hU : f w ∈ U) (m : Γ(M, U)) :
    pullLin f w M (germ (f w) M U hU m) = germ w _ (f ⁻¹ᵁ U) hU (unitSec f M U m) :=
  fromSky_germ (f w) M _ _ U hU m

private theorem unitSec_naturality {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) (m : Γ(M, U)) :
    unitSec f N U (φ.app U m) =
      ((Scheme.Modules.pullback f).map φ).app (f ⁻¹ᵁ U) (unitSec f M U m) :=
  congr($(congrArg (fun g : M ⟶ (Scheme.Modules.pushforward f).obj
      ((Scheme.Modules.pullback f).obj N) => g.app U)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality φ)) m)

private theorem pullLin_naturality {M N : X.Modules} (φ : M ⟶ N) :
    (stalkF (f w)).map φ ≫ pullLin f w N =
      pullLin f w M ≫ (ModuleCat.restrictScalars (locMap f w)).map
        ((stalkF w).map ((Scheme.Modules.pullback f).map φ)) := by
  refine stalkF_hom_ext (f w) _ _ fun U hU m => ?_
  refine (congrArg (pullLin f w N) (germ_map (f w) φ U hU m)).trans ?_
  rw [pullLin_germ, unitSec_naturality]
  refine Eq.symm ((congrArg ((stalkF w).map ((Scheme.Modules.pullback f).map φ))
    (pullLin_germ f w M U hU m)).trans ?_)
  exact germ_map w _ _ _ _

/-- The base-change comparison for stalks of a pullback. -/
private def pullCmp (M : X.Modules) :
    (ModuleCat.extendScalars (locMap f w)).obj ((stalkF (f w)).obj M) ⟶
    (stalkF w).obj ((Scheme.Modules.pullback f).obj M) :=
  ((ModuleCat.extendRestrictScalarsAdj (locMap f w)).homEquiv _ _).symm (pullLin f w M)

private theorem homEquiv_pullCmp (M : X.Modules) {N : ModuleCat.{0} (W.presheaf.stalk w)}
    (l : (stalkF w).obj ((Scheme.Modules.pullback f).obj M) ⟶ N) :
    (ModuleCat.extendRestrictScalarsAdj (locMap f w)).homEquiv _ _ (pullCmp f w M ≫ l) =
      pullLin f w M ≫ (ModuleCat.restrictScalars (locMap f w)).map l := by
  rw [Adjunction.homEquiv_naturality_right, pullCmp, Equiv.apply_symm_apply]

/-- The combined adjunction on sections. -/
private theorem homEquiv_sec (M : X.Modules) {N : ModuleCat.{0} (W.presheaf.stalk w)}
    (l : (stalkF w).obj ((Scheme.Modules.pullback f).obj M) ⟶ N) (U : X.Opens) (hU : f w ∈ U)
    (m : Γ(M, U)) :
    skyEval w N (f ⁻¹ᵁ U) hU
      (((((Scheme.Modules.pullbackPushforwardAdjunction f).comp (stalkSkyAdj w)).homEquiv M N) l :
        M ⟶ (Scheme.Modules.pushforward f).obj (sky w N)).app U m) =
      l (pullLin f w M (germ (f w) M U hU m)) := by
  have h1 : (stalkSkyAdj w).homEquiv ((Scheme.Modules.pullback f).obj M) N l = toSky w _ _ l := by
    simp [stalkSkyAdj]
    rfl
  have h2 : (((Scheme.Modules.pullbackPushforwardAdjunction f).comp (stalkSkyAdj w)).homEquiv
      M N) l = (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
        (Scheme.Modules.pushforward f).map (toSky w _ _ l) := by
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply, h1]
    exact (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_unit
      (X := M) (Y := sky w N) (f := toSky w _ _ l)
  refine Eq.trans ?_ (congrArg l (pullLin_germ f w M U hU m)).symm
  refine (congrArg (fun k : M ⟶ (Scheme.Modules.pushforward f).obj (sky w N) =>
    skyEval w N (f ⁻¹ᵁ U) hU (k.app U m)) h2).trans ?_
  exact skyEval_toSky w _ _ _ (f ⁻¹ᵁ U) hU _

/-- A map out of the stalk of a pullback is determined by the semilinear map it induces. -/
private theorem stalk_pullback_hom_ext (M : X.Modules) {N : ModuleCat.{0} (W.presheaf.stalk w)}
    (l l' : (stalkF w).obj ((Scheme.Modules.pullback f).obj M) ⟶ N)
    (h : ∀ m, l (pullLin f w M m) = l' (pullLin f w M m)) : l = l' := by
  apply ((((Scheme.Modules.pullbackPushforwardAdjunction f).comp (stalkSkyAdj w)).homEquiv
    M N)).injective
  ext U m
  refine sky_ext w _ _ _ _ fun hU => ?_
  exact (homEquiv_sec f w M l U hU m).trans ((h _).trans (homEquiv_sec f w M l' U hU m).symm)

private theorem exists_stalk_pullback_hom (M : X.Modules) {N : ModuleCat.{0} (W.presheaf.stalk w)}
    (g : (stalkF (f w)).obj M ⟶ (ModuleCat.restrictScalars (locMap f w)).obj N) :
    ∃ l : (stalkF w).obj ((Scheme.Modules.pullback f).obj M) ⟶ N,
      ∀ m, l (pullLin f w M m) = g m := by
  let e := ((Scheme.Modules.pullbackPushforwardAdjunction f).comp (stalkSkyAdj w)).homEquiv M N
  refine ⟨e.symm (toSky (f w) M _ g ≫ skyPush f w N), fun m => ?_⟩
  obtain ⟨U, hU, m, rfl⟩ := M.presheaf.exists_germ_eq m
  refine (homEquiv_sec f w M _ U hU m).symm.trans ?_
  have h := congrArg (fun k : M ⟶ (Scheme.Modules.pushforward f).obj (sky w N) =>
    skyEval w N (f ⁻¹ᵁ U) hU (k.app U m))
    (e.apply_symm_apply (toSky (f w) M _ g ≫ skyPush f w N))
  exact h

private instance instIsIsoPullCmp (M : X.Modules) : IsIso (pullCmp f w M) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro N
  constructor
  · intro l l' h
    refine stalk_pullback_hom_ext f w M l l' fun m => ?_
    have h' := congrArg ((ModuleCat.extendRestrictScalarsAdj (locMap f w)).homEquiv _ _) h
    simp only [homEquiv_pullCmp] at h'
    exact congr($h' m)
  · intro g
    obtain ⟨l, hl⟩ := exists_stalk_pullback_hom f w M
      ((ModuleCat.extendRestrictScalarsAdj (locMap f w)).homEquiv _ _ g)
    refine ⟨l, ?_⟩
    apply ((ModuleCat.extendRestrictScalarsAdj (locMap f w)).homEquiv _ _).injective
    dsimp only
    rw [homEquiv_pullCmp]
    ext m
    exact hl m

end

/-! ### Exactness of the stalk functor -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry

variable {W : Scheme.{0}} (w : W)

/-- The stalk functor on underlying abelian groups. -/
private def stalkFForget : stalkF w ⋙ forget₂ (ModuleCat.{0} (W.presheaf.stalk w)) Ab ≅
    SheafOfModules.toSheaf W.ringCatSheaf ⋙
      (TopCat.Sheaf.forget Ab W.carrier ⋙ TopCat.Presheaf.stalkFunctor Ab w) :=
  NatIso.ofComponents (fun M => Iso.refl _) (by intros; rfl)

private instance instStalkFiniteLimits : PreservesFiniteLimits (stalkF w) := by
  have h : PreservesFiniteLimits
      (stalkF w ⋙ forget₂ (ModuleCat.{0} (W.presheaf.stalk w)) Ab) := by
    have : PreservesFiniteLimits (TopCat.Sheaf.forget Ab W.carrier ⋙
        TopCat.Presheaf.stalkFunctor Ab w) := inferInstance
    have h2 : PreservesFiniteLimits (SheafOfModules.toSheaf W.ringCatSheaf) := inferInstance
    have h3 := comp_preservesFiniteLimits (SheafOfModules.toSheaf W.ringCatSheaf)
      (TopCat.Sheaf.forget Ab W.carrier ⋙ TopCat.Presheaf.stalkFunctor Ab w)
    exact @preservesFiniteLimits_of_natIso _ _ _ _ _ _ (stalkFForget w).symm h3
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{0} (W.presheaf.stalk w)) Ab)

private instance instStalkFiniteColimits : PreservesFiniteColimits (stalkF w) := inferInstance
private instance instStalkAdditive : (stalkF w).Additive where
  map_add {M N φ ψ} := stalkF_hom_ext w _ _ fun U hU m => by
    rw [germ_map]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (germ_map w φ U hU m) (germ_map w ψ U hU m)).symm
    exact map_add (germ w N U hU) (φ.app U m) (ψ.app U m)
private instance instStalkPreservesHomology : (stalkF w).PreservesHomology := inferInstance

private theorem isZero_of_stalk (M : W.Modules) (h : ∀ w : W, IsZero ((stalkF w).obj M)) :
    IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  ext U s
  change s = 0
  refine TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ U s 0 fun x hx => ?_
  have := (ModuleCat.isZero_iff_subsingleton.1 (h x))
  exact this.elim (α := (stalkF x).obj M) _ _

private theorem mono_of_stalk {M N : W.Modules} (φ : M ⟶ N) (h : ∀ w : W, Mono ((stalkF w).map φ)) :
    Mono φ := by
  rw [Preadditive.mono_iff_isZero_kernel]
  refine isZero_of_stalk _ fun w => ?_
  have := h w
  exact ((Preadditive.mono_iff_isZero_kernel ((stalkF w).map φ)).1 this).of_iso
    (PreservesKernel.iso (stalkF w) φ)

private theorem epi_of_stalk {M N : W.Modules} (φ : M ⟶ N) (h : ∀ w : W, Epi ((stalkF w).map φ)) :
    Epi φ := by
  rw [Preadditive.epi_iff_isZero_cokernel]
  refine isZero_of_stalk _ fun w => ?_
  have := h w
  exact ((Preadditive.epi_iff_isZero_cokernel ((stalkF w).map φ)).1 this).of_iso
    (PreservesCokernel.iso (stalkF w) φ)

private theorem isIso_of_stalk {M N : W.Modules} (φ : M ⟶ N)
    (h : ∀ w : W, IsIso ((stalkF w).map φ)) :
    IsIso φ := by
  have := mono_of_stalk φ fun w => inferInstance
  have := epi_of_stalk φ fun w => inferInstance
  exact isIso_of_mono_of_epi φ

end

/-! ### Derived maps out of K-projective complexes -/

noncomputable section

open CategoryTheory Limits Opposite Category Pretriangulated

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

private theorem exists_Q_map_eq {P L : CochainComplex C ℤ} [P.IsKProjective]
    (f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj L) :
    ∃ g : P ⟶ L, DerivedCategory.Q.map g = f := by
  obtain ⟨g', hg'⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P
    ((HomotopyCategory.quotient C (.up ℤ)).obj L)).2
    ((DerivedCategory.quotientCompQhIso C).hom.app P ≫ f ≫
      (DerivedCategory.quotientCompQhIso C).inv.app L)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g'
  refine ⟨g, ?_⟩
  have := (DerivedCategory.quotientCompQhIso C).hom.naturality g
  rw [← cancel_epi ((DerivedCategory.quotientCompQhIso C).hom.app P), ← this]
  dsimp at hg' ⊢
  rw [hg']
  simp

private theorem homotopy_of_Q_map_eq {P L : CochainComplex C ℤ} [P.IsKProjective] (g g' : P ⟶ L)
    (h : DerivedCategory.Q.map g = DerivedCategory.Q.map g') : Nonempty (Homotopy g g') := by
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  apply (CochainComplex.IsKProjective.Qh_map_bijective P
    ((HomotopyCategory.quotient C (.up ℤ)).obj L)).1
  have e := (DerivedCategory.quotientCompQhIso C).hom.naturality g
  have e' := (DerivedCategory.quotientCompQhIso C).hom.naturality g'
  rw [h, ← e'] at e
  exact (cancel_mono _).1 e

private theorem hom_eq_zero_of_twoTerm {P N : CochainComplex C ℤ} [P.IsKProjective]
    [P.IsStrictlyLE 0] [P.IsStrictlyGE (-1)]
    (h0 : IsZero ((DerivedCategory.homologyFunctor C 0).obj (DerivedCategory.Q.obj N)))
    (h1 : IsZero ((DerivedCategory.homologyFunctor C (-1)).obj (DerivedCategory.Q.obj N)))
    (f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj N) : f = 0 := by
  obtain ⟨X, Y, hX, hY, i, p, d, hT⟩ :=
    DerivedCategory.TStructure.t.exists_triangle (DerivedCategory.Q.obj N) (-2) (-1) (by lia)
  have hX' : X.IsLE (-2) := ⟨hX⟩
  have hY' : Y.IsGE (-1) := ⟨hY⟩
  have key : ∀ i : ℤ, -2 < i + 1 →
      IsZero ((DerivedCategory.homologyFunctor C i).obj (DerivedCategory.Q.obj N)) →
      IsZero ((DerivedCategory.homologyFunctor C i).obj Y) := by
    intro i hi hz
    have ex := DerivedCategory.HomologySequence.exact₃ _ hT i (i + 1) rfl
    exact ex.isZero_X₂ (hz.eq_of_src _ _)
      ((X.isZero_of_isLE (-2) (i + 1) hi).eq_of_tgt _ _)
  have hY1 : Y.IsGE 1 := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    by_cases h : i < -1
    · exact Y.isZero_of_isGE (-1) i h
    · obtain rfl | rfl : i = 0 ∨ i = -1 := by lia
      · exact key 0 (by lia) h0
      · exact key (-1) (by lia) h1
  have hP : (DerivedCategory.Q.obj P).IsLE 0 := inferInstance
  obtain ⟨f', hf'⟩ := Triangle.coyoneda_exact₂ _ hT f
    (DerivedCategory.TStructure.t.zero (f ≫ p) 0 1)
  obtain ⟨K, hK, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE X (-2)
  obtain ⟨g, hg⟩ := exists_Q_map_eq (f' ≫ e.hom)
  have hg0 : g = 0 := by
    ext i
    by_cases h : i < -1
    · exact (P.isZero_of_isStrictlyGE (-1) i h).eq_of_src _ _
    · exact (K.isZero_of_isStrictlyLE (-2) i (by lia)).eq_of_tgt _ _
  rw [hg0, Functor.map_zero] at hg
  have : f' = 0 := by rw [← cancel_mono e.hom, ← hg, zero_comp]
  rw [hf', this, zero_comp]

/-- If the cone of `k` has no homology in degrees `-1` and `0`, a map with section `k` in the
derived category has no other section. -/
private theorem section_unique {P D' : CochainComplex C ℤ} [P.IsKProjective]
    [P.IsStrictlyLE 0] [P.IsStrictlyGE (-1)] (k : P ⟶ D')
    (h0 : IsZero ((CochainComplex.mappingCone k).homology 0))
    (h1 : IsZero ((CochainComplex.mappingCone k).homology (-1)))
    (u : DerivedCategory.Q.obj D' ⟶ DerivedCategory.Q.obj P)
    (hk : DerivedCategory.Q.map k ≫ u = 𝟙 _)
    (t : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj D') (ht : t ≫ u = 𝟙 _) :
    t = DerivedCategory.Q.map k := by
  have hT := (DerivedCategory.mem_distTriang_iff _).2
    ⟨P, D', k,
      ⟨Iso.refl (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle k))⟩⟩
  have z : (t - DerivedCategory.Q.map k) ≫
      DerivedCategory.Q.map (CochainComplex.mappingCone.inr k) = 0 :=
    hom_eq_zero_of_twoTerm
      (h0.of_iso ((DerivedCategory.homologyFunctorFactors C 0).app _))
      (h1.of_iso ((DerivedCategory.homologyFunctorFactors C (-1)).app _)) _
  obtain ⟨d, hd⟩ := Triangle.coyoneda_exact₂ _ hT (t - DerivedCategory.Q.map k) z
  change t - DerivedCategory.Q.map k = d ≫ DerivedCategory.Q.map k at hd
  have : d = 0 := by
    have := congrArg (· ≫ u) hd
    simp only [Preadditive.sub_comp, ht, hk, sub_self, assoc] at this
    exact (Category.comp_id d).symm.trans this.symm
  rw [this, zero_comp, sub_eq_zero] at hd
  exact hd

end

/-! ### Right exact functors and mapping cones -/

noncomputable section

open CategoryTheory Limits Opposite Category Pretriangulated

universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C] {C' : Type u'} [Category.{v'} C'] [Abelian C']

/-- A right exact functor preserves exactness in the top two degrees. -/
private theorem rightExact_homology (R : C ⥤ C') [R.Additive] [PreservesFiniteColimits R]
    (K : CochainComplex C ℤ) [K.IsStrictlyLE 0] (h0 : K.ExactAt 0) (h1 : K.ExactAt (-1)) :
    IsZero (((R.mapHomologicalComplex (.up ℤ)).obj K).homology 0) ∧
      IsZero (((R.mapHomologicalComplex (.up ℤ)).obj K).homology (-1)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    ← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp)] at h0 ⊢
  rw [HomologicalComplex.exactAt_iff' _ (-2) (-1) 0 (by simp) (by simp)] at h1 ⊢
  have e0 : Epi (K.d (-1) 0) :=
    (ShortComplex.exact_iff_epi _
      ((K.isZero_of_isStrictlyLE 0 1 (by lia)).eq_of_tgt _ _)).1 h0
  have := (R.preservesFiniteColimits_tfae.out 2 4 rfl rfl).2
    (inferInstance : PreservesFiniteColimits R)
  obtain ⟨a, b⟩ := this (K.sc' (-2) (-1) 0) ⟨h1, e0⟩
  refine ⟨?_, a⟩
  rw [ShortComplex.exact_iff_epi]
  · exact b
  · exact (R.map_isZero (K.isZero_of_isStrictlyLE 0 1 (by lia))).eq_of_tgt _ _

private theorem mappingCone_isStrictlyLE {K L : CochainComplex C ℤ} (k : K ⟶ L) [K.IsStrictlyLE 0]
    [L.IsStrictlyLE 0] : (CochainComplex.mappingCone k).IsStrictlyLE 0 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  rw [IsZero.iff_id_eq_zero, ← CochainComplex.mappingCone.id_X k i (i + 1) rfl]
  have h1 : (CochainComplex.mappingCone.fst k).1.v i (i + 1) rfl = 0 :=
    (K.isZero_of_isStrictlyLE 0 (i + 1) (by lia)).eq_of_tgt _ _
  have h2 : (CochainComplex.mappingCone.snd k).v i i (add_zero i) = 0 :=
    (L.isZero_of_isStrictlyLE 0 i hi).eq_of_tgt _ _
  rw [h1, h2, zero_comp, zero_comp, add_zero]

attribute [local instance] HasDerivedCategory.standard in
private theorem mappingCone_exactAt {K L : CochainComplex C ℤ} (k : K ⟶ L)
    (hk : IsIso (DerivedCategory.Q.map k)) (n : ℤ) :
    (CochainComplex.mappingCone k).ExactAt n := by
  have hT := (DerivedCategory.mem_distTriang_iff _).2
    ⟨K, L, k,
      ⟨Iso.refl (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle k))⟩⟩
  have hk' : IsIso (DerivedCategory.Q.mapTriangle.obj
    (CochainComplex.mappingCone.triangle k)).mor₁ := hk
  have hz := Triangle.isZero₃_of_isIso₁ _ hT hk'
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact ((DerivedCategory.homologyFunctor C n).map_isZero hz).of_iso
    ((DerivedCategory.homologyFunctorFactors C n).app _).symm

/-- The cone of the image of a section by a right exact functor. -/
private theorem rightExact_mappingCone (R : C ⥤ C') [R.Additive] [PreservesFiniteColimits R]
    {K L : CochainComplex C ℤ} (k : K ⟶ L) [K.IsStrictlyLE 0] [L.IsStrictlyLE 0]
    (h : ∀ n, (CochainComplex.mappingCone k).ExactAt n) :
    IsZero ((CochainComplex.mappingCone ((R.mapHomologicalComplex (.up ℤ)).map k)).homology 0) ∧
      IsZero ((CochainComplex.mappingCone
        ((R.mapHomologicalComplex (.up ℤ)).map k)).homology (-1)) := by
  have := mappingCone_isStrictlyLE k
  obtain ⟨a, b⟩ := rightExact_homology R _ (h 0) (h (-1))
  let e := CochainComplex.mappingCone.mapHomologicalComplexIso k R
  exact ⟨a.of_iso ((HomologicalComplex.homologyFunctor C' (.up ℤ) 0).mapIso e).symm,
    b.of_iso ((HomologicalComplex.homologyFunctor C' (.up ℤ) (-1)).mapIso e).symm⟩

end

/-! ### Derived maps on stalks -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.SchemeDerivedCotangentPullbacks
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms

attribute [local instance] HasDerivedCategory.standard

/-- The stalk functor on complexes. -/
private abbrev SC {W : Scheme.{0}} (w : W) :
    CochainComplex W.Modules ℤ ⥤ CochainComplex (ModuleCat.{0} (W.presheaf.stalk w)) ℤ :=
  (stalkF w).mapHomologicalComplex (.up ℤ)

variable {W X : Scheme.{0}} (f : W ⟶ X) (w : W)

/-- Pullback of complexes, before deriving. -/
private abbrev PC : Complex X ⥤ Complex W :=
  (Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)

/-- The stalk of a pullback, as a natural isomorphism. -/
private def pullNat : Scheme.Modules.pullback f ⋙ stalkF w ≅
    stalkF (f w) ⋙ ModuleCat.extendScalars (locMap f w) :=
  (NatIso.ofComponents (fun M => asIso (pullCmp f w M)) (fun {M N} φ => by
    apply ((ModuleCat.extendRestrictScalarsAdj (locMap f w)).homEquiv _ _).injective
    dsimp
    rw [Adjunction.homEquiv_naturality_left, homEquiv_pullCmp]
    rw [pullCmp, Equiv.apply_symm_apply]
    exact pullLin_naturality f w φ)).symm

private instance instExtendScalarsAdditive : (ModuleCat.extendScalars (locMap f w)).Additive :=
  (ModuleCat.extendRestrictScalarsAdj (locMap f w)).left_adjoint_additive

private instance instExtendScalarsIsLeftAdjoint :
    (ModuleCat.extendScalars (locMap f w)).IsLeftAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj (locMap f w)).isLeftAdjoint

/-- Extension of scalars on complexes. -/
private abbrev EC : CochainComplex (ModuleCat.{0} (X.presheaf.stalk (f w))) ℤ ⥤
    CochainComplex (ModuleCat.{0} (W.presheaf.stalk w)) ℤ :=
  (ModuleCat.extendScalars (locMap f w)).mapHomologicalComplex (.up ℤ)

/-- The stalk of the pullback of a complex. -/
private def pullIsoC (E : Complex X) :
    (SC w).obj ((PC f).obj E) ≅ (EC f w).obj ((SC (f w)).obj E) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (pullNat f w).app (E.X n))
    (fun i j _ => ((pullNat f w).hom.naturality (E.d i j)).symm)

private theorem pullIsoC_naturality {E L : Complex X} (g : E ⟶ L) :
    (SC w).map ((PC f).map g) ≫ (pullIsoC f w L).hom =
      (pullIsoC f w E).hom ≫ (EC f w).map ((SC (f w)).map g) := by
  ext1 n
  exact (pullNat f w).hom.naturality (g.f n)

/-- The map induced on stalks of pullbacks by a map of stalk complexes. -/
private def pullMap {E L : Complex X} (ψ : (SC (f w)).obj E ⟶ (SC (f w)).obj L) :
    (SC w).obj ((PC f).obj E) ⟶ (SC w).obj ((PC f).obj L) :=
  (pullIsoC f w E).hom ≫ (EC f w).map ψ ≫ (pullIsoC f w L).inv

private theorem pullMap_comp {E L K : Complex X} (ψ : (SC (f w)).obj E ⟶ (SC (f w)).obj L)
    (ψ' : (SC (f w)).obj L ⟶ (SC (f w)).obj K) :
    pullMap f w (ψ ≫ ψ') = pullMap f w ψ ≫ pullMap f w ψ' := by
  simp [pullMap]

private theorem pullMap_SC {E L : Complex X} (g : E ⟶ L) :
    pullMap f w ((SC (f w)).map g) = (SC w).map ((PC f).map g) := by
  rw [pullMap, ← Category.assoc, ← pullIsoC_naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

private instance instProjectiveExtendScalars (P : ModuleCat.{0} (X.presheaf.stalk (f w)))
    [Projective P] :
    Projective ((ModuleCat.extendScalars (locMap f w)).obj P) :=
  (ModuleCat.extendRestrictScalarsAdj (locMap f w)).map_projective P inferInstance

private instance isKProjective_SC (E : Complex X) [E.IsStrictlyLE 0] (x : X)
    [h : ∀ n, Projective (((SC x).obj E).X n)] : ((SC x).obj E).IsKProjective :=
  CochainComplex.isKProjective_of_projective _ 0

private instance isKProjective_EC (E : Complex X) [E.IsStrictlyLE 0]
    [h : ∀ n, Projective (((SC (f w)).obj E).X n)] :
    ((EC f w).obj ((SC (f w)).obj E)).IsKProjective := by
  have : ∀ n, Projective (((EC f w).obj ((SC (f w)).obj E)).X n) := fun n =>
    inferInstanceAs (Projective ((ModuleCat.extendScalars (locMap f w)).obj _))
  exact CochainComplex.isKProjective_of_projective _ 0

/-- The counit at an acyclic complex. -/
private def counitIso {E : Complex X} (P : DerivedPullbackSource f)
    (hac : IsIso ((derivedPullbackCounit f P).app E)) :
    (derivedPullback f P).obj (DerivedCategory.Q.obj E) ≅ DerivedCategory.Q.obj ((PC f).obj E) :=
  @asIso (D W) _ _ _ ((derivedPullbackCounit f P).app E) hac

/-- The counit as a map. -/
private def counitMap (P : DerivedPullbackSource f) (E : Complex X) :
    (derivedPullback f P).obj (DerivedCategory.Q.obj E) ⟶ DerivedCategory.Q.obj ((PC f).obj E) :=
  (derivedPullbackCounit f P).app E

private theorem counitMap_naturality (P : DerivedPullbackSource f) {E E' : Complex X} (g : E ⟶ E') :
    (derivedPullback f P).map (DerivedCategory.Q.map g) ≫ counitMap f P E' =
      counitMap f P E ≫ DerivedCategory.Q.map ((PC f).map g) :=
  (derivedPullbackCounit f P).naturality g

/-- The derived map attached to a pullback, a map of the derived category and a cochain map. -/
private def derivedMap {E L : Complex X} (φ : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj L)
    (P : DerivedPullbackSource f) (hac : IsIso ((derivedPullbackCounit f P).app E))
    {K : Complex W} (m : (PC f).obj L ⟶ K) :
    DerivedCategory.Q.obj ((PC f).obj E) ⟶ DerivedCategory.Q.obj K :=
  (counitIso f P hac).inv ≫ (derivedPullback f P).map φ ≫
    counitMap f P L ≫ DerivedCategory.Q.map m

/-- The stalk functor on derived categories, transported to complexes. -/
private def stalkQ {E L : Complex X} (x : X)
    (φ : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj L) :
    DerivedCategory.Q.obj ((SC x).obj E) ⟶ DerivedCategory.Q.obj ((SC x).obj L) :=
  (stalkF x).mapDerivedCategoryFactors.inv.app E ≫ (stalkF x).mapDerivedCategory.map φ ≫
    (stalkF x).mapDerivedCategoryFactors.hom.app L

private theorem stalkQ_map {E L : Complex X} (x : X) (g : E ⟶ L) :
    stalkQ x (DerivedCategory.Q.map g) = DerivedCategory.Q.map ((SC x).map g) := by
  rw [stalkQ, Functor.mapDerivedCategoryFactors_hom_naturality, Iso.inv_hom_id_app_assoc]

private theorem stalkQ_comp {E L K : Complex X} (x : X)
    (φ : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj L)
    (φ' : DerivedCategory.Q.obj L ⟶ DerivedCategory.Q.obj K) :
    stalkQ x (φ ≫ φ') = stalkQ x φ ≫ stalkQ x φ' := by
  simp [stalkQ]

private theorem stalkQ_id (E : Complex X) (x : X) :
    stalkQ x (𝟙 (DerivedCategory.Q.obj E)) = 𝟙 _ := by
  simp [stalkQ]

/-- A map of the derived category from a two-term complex with projective stalks is given at every
stalk by a cochain map, compatibly with derived pullbacks. -/
private theorem exists_stalk_lift (E L : Complex X) [E.IsStrictlyLE 0] [E.IsStrictlyGE (-1)]
    [hE : ∀ x n, Projective (((SC x).obj E).X n)]
    (φ : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj L) :
    ∃ ψ : ∀ x, (SC x).obj E ⟶ (SC x).obj L,
      (∀ x, stalkQ x φ = DerivedCategory.Q.map (ψ x)) ∧
      ∀ (W : Scheme.{0}) (f : W ⟶ X) (P : DerivedPullbackSource f)
        (hac : IsIso ((derivedPullbackCounit f P).app E)) (K : Complex W)
        (m : (PC f).obj L ⟶ K) (w : W),
        stalkQ w (derivedMap f φ P hac m) =
          DerivedCategory.Q.map (pullMap f w (ψ (f w)) ≫ (SC w).map m) := by
  obtain ⟨E', hE', s, hs, g, hφ⟩ := DerivedCategory.right_fac_of_isStrictlyLE φ 0
  have hsx : ∀ x, IsIso (DerivedCategory.Q.map ((SC x).map s)) := by
    intro x
    rw [← stalkQ_map, stalkQ]
    infer_instance
  choose σ hσ using fun x => exists_Q_map_eq (inv (DerivedCategory.Q.map ((SC x).map s)))
  refine ⟨fun x => σ x ≫ (SC x).map g, fun x => ?_, ?_⟩
  · rw [Functor.map_comp, hσ, ← cancel_epi (DerivedCategory.Q.map ((SC x).map s)),
      IsIso.hom_inv_id_assoc, ← stalkQ_map, ← stalkQ_map, ← stalkQ_comp, hφ,
      IsIso.hom_inv_id_assoc]
  · intro W f P hac K m w
    have hLs : IsIso ((derivedPullback f P).map (DerivedCategory.Q.map s)) := inferInstance
    let t : DerivedCategory.Q.obj ((PC f).obj E) ⟶ DerivedCategory.Q.obj ((PC f).obj E') :=
      (counitIso f P hac).inv ≫
        inv ((derivedPullback f P).map (DerivedCategory.Q.map s)) ≫ counitMap f P E'
    have ht : t ≫ DerivedCategory.Q.map ((PC f).map s) = 𝟙 _ := by
      simp only [t, Category.assoc]
      rw [← counitMap_naturality, IsIso.inv_hom_id_assoc]
      exact (counitIso f P hac).inv_hom_id
    have hΦ : derivedMap f φ P hac m = t ≫ DerivedCategory.Q.map ((PC f).map g ≫ m) := by
      simp only [t, derivedMap, Category.assoc, Functor.map_comp]
      rw [← reassoc_of% (counitMap_naturality f P g), hφ, Functor.map_comp, Functor.map_inv,
        Category.assoc]
    -- compare the two sections at the stalk
    let I := pullIsoC f w E
    let I' := pullIsoC f w E'
    let k := (EC f w).map (σ (f w))
    let u' := I'.inv ≫ (SC w).map ((PC f).map s) ≫ I.hom
    have hu' : u' = (EC f w).map ((SC (f w)).map s) := by
      simp only [u', I, I']
      rw [pullIsoC_naturality, Iso.inv_hom_id_assoc]
    have hk : DerivedCategory.Q.map k ≫ DerivedCategory.Q.map u' = 𝟙 _ := by
      rw [hu', ← Functor.map_comp, ← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      obtain ⟨h⟩ := homotopy_of_Q_map_eq (σ (f w) ≫ (SC (f w)).map s) (𝟙 _) (by
        rw [Functor.map_comp, hσ, IsIso.inv_hom_id, CategoryTheory.Functor.map_id])
      rw [← (EC f w).map_id]
      exact DerivedCategory.Q_map_eq_of_homotopy _
        ((ModuleCat.extendScalars (locMap f w)).mapHomotopy h)
    have hc := rightExact_mappingCone (ModuleCat.extendScalars (locMap f w)) (σ (f w))
      (mappingCone_exactAt (σ (f w)) (by rw [hσ]; infer_instance))
    have hle : ((EC f w).obj ((SC (f w)).obj E)).IsStrictlyLE 0 := inferInstance
    have hge : ((EC f w).obj ((SC (f w)).obj E)).IsStrictlyGE (-1) := inferInstance
    have key := section_unique k hc.1 hc.2 (DerivedCategory.Q.map u') hk
      (DerivedCategory.Q.map I.inv ≫ stalkQ w t ≫ DerivedCategory.Q.map I'.hom) (by
        have h1 := congrArg (stalkQ w) ht
        rw [stalkQ_comp, stalkQ_map, stalkQ_id] at h1
        simp only [u', Functor.map_comp, Category.assoc]
        rw [← Functor.map_comp_assoc DerivedCategory.Q I'.hom I'.inv, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% h1, ← Functor.map_comp,
          Iso.inv_hom_id,
          CategoryTheory.Functor.map_id])
    have key2 : stalkQ w t = DerivedCategory.Q.map (pullMap f w (σ (f w))) := by
      have h2 : pullMap f w (σ (f w)) = I.hom ≫ k ≫ I'.inv := rfl
      rw [h2, Functor.map_comp, Functor.map_comp, ← key]
      simp only [Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rw [hΦ, stalkQ_comp, key2, stalkQ_map, pullMap_comp, pullMap_SC, ← Functor.map_comp,
      Category.assoc]
    simp only [Functor.map_comp]

end

/-! ### The semilinear map from a stalk to the stalk of a pullback -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms

variable {W X : Scheme.{0}} (f : W ⟶ X) (w : W) (x : X) (h : f w = x)

/-- The local ring map at a point with prescribed image. -/
private def lmap : X.presheaf.stalk x →+* W.presheaf.stalk w := by subst h; exact locMap f w

private theorem lmap_germ (U : X.Opens) (hU : x ∈ U) (hU' : w ∈ f ⁻¹ᵁ U) (r : Γ(X, U)) :
    lmap f w x h (X.presheaf.germ U x hU r) = W.presheaf.germ (f ⁻¹ᵁ U) w hU' (f.app U r) := by
  subst h; exact locMap_germ f w U hU r

/-- The pullback of germs at a point with prescribed image. -/
private def pl (M : X.Modules) : (stalkF x).obj M →ₛₗ[lmap f w x h]
    (stalkF w).obj ((Scheme.Modules.pullback f).obj M) := by
  subst h
  exact
    { toFun := pullLin f w M
      map_add' := map_add (pullLin f w M).hom
      map_smul' := fun a m => (pullLin f w M).hom.map_smul a m }

private theorem pl_germ (M : X.Modules) (U : X.Opens) (hU : x ∈ U) (hU' : w ∈ f ⁻¹ᵁ U)
    (m : Γ(M, U)) :
    pl f w x h M (germ x M U hU m) = germ w _ (f ⁻¹ᵁ U) hU' (unitSec f M U m) := by
  subst h; exact pullLin_germ f w M U hU m

private theorem pl_naturality {M N : X.Modules} (φ : M ⟶ N) (m : (stalkF x).obj M) :
    pl f w x h N ((stalkF x).map φ m) =
      (stalkF w).map ((Scheme.Modules.pullback f).map φ) (pl f w x h M m) := by
  subst h; exact congr($(pullLin_naturality f w φ) m)

private theorem exists_pl_lift (M : X.Modules) {N : Type} [AddCommGroup N]
    [Module (W.presheaf.stalk w) N]
    (g : (stalkF x).obj M →ₛₗ[lmap f w x h] N) :
    ∃ l : (stalkF w).obj ((Scheme.Modules.pullback f).obj M) →ₗ[W.presheaf.stalk w] N,
      ∀ m, l (pl f w x h M m) = g m := by
  subst h
  obtain ⟨l, hl⟩ := exists_stalk_pullback_hom f w M (N := ModuleCat.of _ N)
    (ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (locMap f w)).obj (ModuleCat.of _ N))
      { toFun := g, map_add' := map_add g, map_smul' := fun a m => g.map_smulₛₗ a m })
  exact ⟨l.hom, hl⟩

private theorem pl_hom_ext (M : X.Modules) {N : Type} [AddCommGroup N]
    [Module (W.presheaf.stalk w) N]
    (l l' : (stalkF w).obj ((Scheme.Modules.pullback f).obj M) →ₗ[W.presheaf.stalk w] N)
    (hl : ∀ m, l (pl f w x h M m) = l' (pl f w x h M m)) : l = l' := by
  subst h
  have := stalk_pullback_hom_ext f w M (N := ModuleCat.of _ N) (ModuleCat.ofHom l)
    (ModuleCat.ofHom l') hl
  exact congrArg ModuleCat.Hom.hom this

private theorem pl_span (M : X.Modules) (y : (stalkF w).obj ((Scheme.Modules.pullback f).obj M)) :
    y ∈ Submodule.span (W.presheaf.stalk w) (Set.range (pl f w x h M)) := by
  let S := Submodule.span (W.presheaf.stalk w) (Set.range (pl f w x h M))
  have : S.mkQ = 0 := pl_hom_ext f w x h M _ _ fun m =>
    (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨m, rfl⟩)
  exact (Submodule.Quotient.mk_eq_zero S).1 (congr($this y))

private theorem pl_induction (M : X.Modules)
    {p : (stalkF w).obj ((Scheme.Modules.pullback f).obj M) → Prop} (h0 : p 0)
    (h1 : ∀ (t : W.presheaf.stalk w) (m : (stalkF x).obj M), p (t • pl f w x h M m))
    (h2 : ∀ a b, p a → p b → p (a + b)) (y) : p y := by
  have := pl_span f w x h M y
  rw [Submodule.mem_span_iff_exists_finset_subset] at this
  obtain ⟨c, t, ht, -, rfl⟩ := this
  refine Finset.sum_induction _ p h2 h0 fun z hz => ?_
  obtain ⟨m, rfl⟩ := ht hz
  exact h1 _ _

/-- Along a surjective local map, every germ of the pullback comes from a germ. -/
private theorem pl_surjective (hs : Function.Surjective (lmap f w x h)) (M : X.Modules) :
    Function.Surjective (pl f w x h M) := by
  intro y
  refine pl_induction f w x h M (p := fun y => ∃ m, pl f w x h M m = y) ⟨0, map_zero _⟩
    (fun t m => ?_) ?_ y
  · obtain ⟨a, rfl⟩ := hs t
    exact ⟨a • m, (pl f w x h M).map_smulₛₗ a m⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩

end

/-! ### Local ring maps of morphisms -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry

variable {W X Y : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y)

private theorem lmap_comp (w : W) (x : X) (y : Y) (h : f w = x) (h' : g x = y) (h'' : (f ≫ g) w = y)
    (a : Y.presheaf.stalk y) :
    lmap f w x h (lmap g x y h' a) = lmap (f ≫ g) w y h'' a := by
  obtain ⟨U, hU, r, rfl⟩ := Y.presheaf.exists_germ_eq a
  have h1 : x ∈ g ⁻¹ᵁ U := by change g x ∈ U; rwa [h']
  have h2 : w ∈ f ⁻¹ᵁ (g ⁻¹ᵁ U) := by change f w ∈ g ⁻¹ᵁ U; rwa [h]
  refine (congrArg (lmap f w x h) (lmap_germ g x y h' U hU h1 r)).trans ?_
  refine (lmap_germ f w x h (g ⁻¹ᵁ U) h1 h2 _).trans ?_
  refine Eq.trans ?_ (lmap_germ (f ≫ g) w y h'' U hU h2 r).symm
  rw [Scheme.Hom.comp_app]
  rfl

private theorem lmap_congr {f f' : W ⟶ X} (h : f = f') (w : W) (x : X) (h1 : f w = x)
    (h2 : f' w = x) :
    lmap f w x h1 = lmap f' w x h2 := by subst h; rfl

private theorem lmap_id (x : X) (h : (𝟙 X : X ⟶ X) x = x) (a : X.presheaf.stalk x) :
    lmap (𝟙 X) x x h a = a := by
  obtain ⟨U, hU, r, rfl⟩ := X.presheaf.exists_germ_eq a
  refine (lmap_germ (𝟙 X) x x h U hU hU r).trans ?_
  rw [Scheme.Hom.id_app]
  rfl

private theorem isUnit_of_lmap (w : W) (x : X) (h : f w = x) (a : X.presheaf.stalk x)
    (ha : IsUnit (lmap f w x h a)) : IsUnit a := by
  subst h
  exact (isUnit_map_iff (f.stalkMap w).hom a).1 ha

/-- Germs of the constants of an affine scheme. -/
private def gsp {R : Type} [CommRing R] (y : Spec (.of R)) :
    R →+* (Spec (.of R)).presheaf.stalk y :=
  ((Spec (.of R)).presheaf.germ ⊤ y trivial).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom

private theorem gsp_eq_zero {R : Type} [CommRing R] (y : Spec (.of R)) (r : R) (h : gsp y r = 0) :
    ∃ s : R, IsUnit (gsp y s) ∧ s * r = 0 := by
  let M := ((isAffineOpen_top (Spec (.of R))).primeIdealOf ⟨y, trivial⟩).asIdeal.primeCompl
  let _ : Algebra Γ(Spec (.of R), ⊤) ((Spec (.of R)).presheaf.stalk y) :=
    ((Spec (.of R)).presheaf.germ ⊤ y trivial).hom.toAlgebra
  have hl : IsLocalization M ((Spec (.of R)).presheaf.stalk y) :=
    (isAffineOpen_top (Spec (.of R))).isLocalization_stalk ⟨y, trivial⟩
  obtain ⟨⟨s, hs⟩, h1⟩ := (IsLocalization.map_eq_zero_iff M
    ((Spec (.of R)).presheaf.stalk y) ((Scheme.ΓSpecIso (.of R)).inv.hom r)).1 h
  refine ⟨(Scheme.ΓSpecIso (.of R)).hom.hom s, ?_, ?_⟩
  · have h2 : gsp y ((Scheme.ΓSpecIso (.of R)).hom.hom s) =
        (Spec (.of R)).presheaf.germ ⊤ y trivial s := by
      refine congrArg ((Spec (.of R)).presheaf.germ ⊤ y trivial) ?_
      exact congr($((Scheme.ΓSpecIso (.of R)).hom_inv_id) s)
    rw [h2]
    exact IsLocalization.map_units ((Spec (.of R)).presheaf.stalk y)
      (⟨s, hs⟩ : M)
  · have h3 := congrArg (Scheme.ΓSpecIso (.of R)).hom.hom h1
    rw [map_mul, map_zero] at h3
    rw [← h3]
    congr 1
    exact congr($((Scheme.ΓSpecIso (.of R)).inv_hom_id) r).symm

private theorem lmap_spec {R R' : Type} [CommRing R] [CommRing R'] (r : R →+* R')
    (y : Spec (.of R'))
    (y' : Spec (.of R)) (h : (Spec.map (CommRingCat.ofHom r)) y = y') (a : R) :
    lmap (Spec.map (CommRingCat.ofHom r)) y y' h (gsp y' a) = gsp y (r a) := by
  refine (lmap_germ _ y y' h ⊤ trivial trivial _).trans ?_
  refine congrArg ((Spec (.of R')).presheaf.germ ⊤ y trivial) ?_
  exact congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom r)) a).symm

private theorem lmap_fromSpec {U : X.Opens} (hU : IsAffineOpen U) (y : Spec Γ(X, U)) (x : X)
    (h : hU.fromSpec y = x) (hx : x ∈ U) (c : Γ(X, U)) :
    lmap hU.fromSpec y x h (X.presheaf.germ U x hx c) = gsp (R := Γ(X, U)) y c := by
  have h1 : y ∈ hU.fromSpec ⁻¹ᵁ U := by change hU.fromSpec y ∈ U; rwa [h]
  refine (lmap_germ hU.fromSpec y x h U hx h1 c).trans ?_
  rw [hU.fromSpec_app_self]
  exact (Spec Γ(X, U)).presheaf.germ_res_apply _ y h1 _

end

/-! ### Stalk maps of composite pullbacks -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry

variable {W X Y : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y)

/-- The comparison for composed pullbacks on units of sections. -/
private theorem unitSec_comp (M : Y.Modules) (U : Y.Opens) (m : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app (f ⁻¹ᵁ (g ⁻¹ᵁ U)) (unitSec (f ≫ g) M U m) =
      unitSec f ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U) (unitSec g M U m) := by
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)) (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  have h1 := congrArg (fun k : M ⟶ (Scheme.Modules.pushforward (f ≫ g)).obj
    ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)) => k.app U m) h
  exact h1.symm

private theorem pl_comp (w : W) (x : X) (y : Y) (h : f w = x) (h' : g x = y) (h'' : (f ≫ g) w = y)
    (M : Y.Modules) (m : (stalkF y).obj M) :
    (stalkF w).map ((Scheme.Modules.pullbackComp f g).hom.app M)
      (pl f w x h ((Scheme.Modules.pullback g).obj M) (pl g x y h' M m)) =
        pl (f ≫ g) w y h'' M m := by
  have key : pl f w x h ((Scheme.Modules.pullback g).obj M) (pl g x y h' M m) =
      (stalkF w).map ((Scheme.Modules.pullbackComp f g).inv.app M) (pl (f ≫ g) w y h'' M m) := by
    obtain ⟨U, hU, s, rfl⟩ := M.presheaf.exists_germ_eq m
    have h1 : x ∈ g ⁻¹ᵁ U := by change g x ∈ U; rwa [h']
    have h2 : w ∈ f ⁻¹ᵁ (g ⁻¹ᵁ U) := by change f w ∈ g ⁻¹ᵁ U; rwa [h]
    refine (congrArg (pl f w x h _) (pl_germ g x y h' M U hU h1 s)).trans ?_
    refine (pl_germ f w x h _ (g ⁻¹ᵁ U) h1 h2 _).trans ?_
    refine Eq.trans ?_ (congrArg ((stalkF w).map ((Scheme.Modules.pullbackComp f g).inv.app M))
      (pl_germ (f ≫ g) w y h'' M U hU h2 s)).symm
    refine Eq.trans ?_ (germ_map w ((Scheme.Modules.pullbackComp f g).inv.app M)
      (f ⁻¹ᵁ (g ⁻¹ᵁ U)) h2 _).symm
    exact congrArg (germ w _ (f ⁻¹ᵁ (g ⁻¹ᵁ U)) h2) (unitSec_comp f g M U s).symm
  rw [key]
  have h3 : (stalkF w).map ((Scheme.Modules.pullbackComp f g).inv.app M) ≫
      (stalkF w).map ((Scheme.Modules.pullbackComp f g).hom.app M) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  exact congr($h3 _)

private theorem pl_comp_inv (w : W) (x : X) (y : Y) (h : f w = x) (h' : g x = y)
    (h'' : (f ≫ g) w = y)
    (M : Y.Modules) (m : (stalkF y).obj M) :
    (stalkF w).map ((Scheme.Modules.pullbackComp f g).inv.app M) (pl (f ≫ g) w y h'' M m) =
      pl f w x h ((Scheme.Modules.pullback g).obj M) (pl g x y h' M m) := by
  rw [← pl_comp f g w x y h h' h'' M m]
  have h3 : (stalkF w).map ((Scheme.Modules.pullbackComp f g).hom.app M) ≫
      (stalkF w).map ((Scheme.Modules.pullbackComp f g).inv.app M) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  exact congr($h3 _)

private theorem pl_congr {f f' : W ⟶ X} (hf : f = f') (w : W) (x : X) (h : f w = x) (h' : f' w = x)
    (M : X.Modules) (m : (stalkF x).obj M) :
    (stalkF w).map ((Scheme.Modules.pullbackCongr hf).hom.app M) (pl f w x h M m) =
      pl f' w x h' M m := by
  subst hf
  have h1 : (Scheme.Modules.pullbackCongr (rfl : f = f)).hom.app M = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  rw [h1, CategoryTheory.Functor.map_id]
  rfl

end

/-! ### Comparison maps in two adjacent degrees -/

section

variable {T : Type*} [CommRing T]
variable {P1 P0 K2 K1 K0 L2 L1 L0 : Type*} [AddCommGroup P1] [AddCommGroup P0]
  [AddCommGroup K2] [AddCommGroup K1] [AddCommGroup K0]
  [AddCommGroup L2] [AddCommGroup L1] [AddCommGroup L0]
  [Module T P1] [Module T P0] [Module T K2] [Module T K1] [Module T K0]
  [Module T L2] [Module T L1] [Module T L0]

/-- Lifting along a linear map whose range contains the values. -/
private theorem proj_lift {P M N : Type*} [AddCommGroup P] [Module T P] [AddCommGroup M]
    [Module T M]
    [AddCommGroup N] [Module T N] [Module.Projective T P] (g : M →ₗ[T] N) (φ : P →ₗ[T] N)
    (h : ∀ p, ∃ m, g m = φ p) : ∃ ψ : P →ₗ[T] M, ∀ p, g (ψ p) = φ p := by
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property g.rangeRestrict
    (φ.codRestrict (LinearMap.range g) h) g.surjective_rangeRestrict
  exact ⟨ψ, fun p => congrArg Subtype.val (LinearMap.congr_fun hψ p)⟩

/-- A map of three-term complexes inducing isomorphisms on the two last homology groups. -/
private structure GoodMap (d2 : K2 →ₗ[T] K1) (d1 : K1 →ₗ[T] K0) (e2 : L2 →ₗ[T] L1)
    (e1 : L1 →ₗ[T] L0)
    (u1 : K1 →ₗ[T] L1) (u0 : K0 →ₗ[T] L0) : Prop where
  comm : ∀ k, e1 (u1 k) = u0 (d1 k)
  comm2 : ∀ k, ∃ l, u1 (d2 k) = e2 l
  i0 : ∀ k l, u0 k = e1 l → ∃ k', d1 k' = k
  s0 : ∀ l, ∃ k l', l = u0 k + e1 l'
  i1 : ∀ k, d1 k = 0 → ∀ l, u1 k = e2 l → ∃ k', d2 k' = k
  s1 : ∀ l, e1 l = 0 → ∃ k, d1 k = 0 ∧ ∃ l', l = u1 k + e2 l'

variable {d2 : K2 →ₗ[T] K1} {d1 : K1 →ₗ[T] K0} {e2 : L2 →ₗ[T] L1} {e1 : L1 →ₗ[T] L0}
    {u1 : K1 →ₗ[T] L1} {u0 : K0 →ₗ[T] L0} (hu : GoodMap d2 d1 e2 e1 u1 u0)
    [Module.Projective T P1] [Module.Projective T P0] (dP : P1 →ₗ[T] P0)
include hu

private theorem GoodMap.s1' {P : Type*} [AddCommGroup P] [Module T P] [Module.Projective T P]
    (φ : P →ₗ[T] L1) (h : ∀ p, e1 (φ p) = 0) :
    ∃ (z : P →ₗ[T] K1) (y : P →ₗ[T] L2), (∀ p, d1 (z p) = 0) ∧ ∀ p, φ p = u1 (z p) + e2 (y p) := by
  obtain ⟨ψ, hψ⟩ := proj_lift ((u1.comp (LinearMap.ker d1).subtype).coprod e2) φ (fun p => by
    obtain ⟨k, hk, l, hl⟩ := hu.s1 (φ p) (h p)
    exact ⟨(⟨k, hk⟩, l), by simp [hl]⟩)
  refine ⟨(LinearMap.ker d1).subtype.comp ((LinearMap.fst T _ _).comp ψ),
    (LinearMap.snd T _ _).comp ψ, fun p => (ψ p).1.2, fun p => ?_⟩
  rw [← hψ p]
  simp [LinearMap.coprod_apply]

/-- Chain maps from a two-term projective complex lift along a good map, up to homotopy. -/
private theorem GoodMap.lift (a1 : P1 →ₗ[T] L1) (a0 : P0 →ₗ[T] L0)
    (h : ∀ p, e1 (a1 p) = a0 (dP p)) :
    ∃ (b1 : P1 →ₗ[T] K1) (b0 : P0 →ₗ[T] K0) (h0 : P0 →ₗ[T] L1) (h1 : P1 →ₗ[T] L2),
      (∀ p, d1 (b1 p) = b0 (dP p)) ∧ (∀ p, a0 p = u0 (b0 p) + e1 (h0 p)) ∧
        ∀ p, a1 p = u1 (b1 p) + h0 (dP p) + e2 (h1 p) := by
  obtain ⟨ψ, hψ⟩ := proj_lift (u0.coprod e1) a0 (fun p => by
    obtain ⟨k, l, hl⟩ := hu.s0 (a0 p)
    exact ⟨(k, l), by simp [hl]⟩)
  let b0 : P0 →ₗ[T] K0 := (LinearMap.fst T _ _).comp ψ
  let h0 : P0 →ₗ[T] L1 := (LinearMap.snd T _ _).comp ψ
  have hb0 : ∀ p, a0 p = u0 (b0 p) + e1 (h0 p) := fun p => by
    rw [← hψ p]; simp [b0, h0, LinearMap.coprod_apply]
  obtain ⟨c1, hc1⟩ := proj_lift d1 (b0.comp dP) (fun p => by
    refine hu.i0 (b0 (dP p)) (a1 p - h0 (dP p)) ?_
    rw [map_sub, h, hb0]; abel)
  obtain ⟨z, y, hz, hzy⟩ := hu.s1' (a1 - h0.comp dP - u1.comp c1) (fun p => by
    have := hc1 p
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hu.comm] at this ⊢
    rw [this, h, hb0]; abel)
  refine ⟨c1 + z, b0, h0, y, fun p => ?_, hb0, fun p => ?_⟩
  · rw [LinearMap.add_apply, map_add, hz, add_zero]; exact hc1 p
  · have := hzy p
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
    rw [LinearMap.add_apply, map_add]
    rw [sub_sub, sub_eq_iff_eq_add] at this
    rw [this]; abel

/-- A chain map from a two-term projective complex which becomes null-homotopic along a good map
is null-homotopic. -/
private theorem GoodMap.null (b1 : P1 →ₗ[T] K1) (b0 : P0 →ₗ[T] K0) (h : ∀ p, d1 (b1 p) = b0 (dP p))
    (h0 : P0 →ₗ[T] L1) (h1 : P1 →ₗ[T] L2) (hh0 : ∀ p, u0 (b0 p) = e1 (h0 p))
    (hh1 : ∀ p, u1 (b1 p) = h0 (dP p) + e2 (h1 p)) :
    ∃ (g0 : P0 →ₗ[T] K1) (g1 : P1 →ₗ[T] K2), (∀ p, b0 p = d1 (g0 p)) ∧
      ∀ p, b1 p = g0 (dP p) + d2 (g1 p) := by
  obtain ⟨c0, hc0⟩ := proj_lift d1 b0 (fun p => hu.i0 _ _ (hh0 p))
  obtain ⟨z, y, hz, hzy⟩ := hu.s1' (u1.comp c0 - h0) (fun p => by
    rw [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hu.comm, hc0, hh0, sub_self])
  have hg : ∀ p, u1 ((c0 - z) p) = h0 p + e2 (y p) := fun p => by
    have := hzy p
    rw [LinearMap.sub_apply, LinearMap.comp_apply] at this
    rw [LinearMap.sub_apply, map_sub]
    rw [sub_eq_iff_eq_add] at this
    rw [this]; abel
  have hg' : ∀ p, d1 ((c0 - z) p) = b0 p := fun p => by
    rw [LinearMap.sub_apply, map_sub, hz, sub_zero, hc0]
  obtain ⟨g1, hg1⟩ := proj_lift d2 (b1 - (c0 - z).comp dP) (fun p => by
    refine hu.i1 _ ?_ (h1 p - y (dP p)) ?_
    · rw [LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hg', h, sub_self]
    · rw [LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hg, hh1, map_sub]; abel)
  refine ⟨c0 - z, g1, fun p => (hg' p).symm, fun p => ?_⟩
  rw [hg1 p]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  abel

end

/-! ### Transport of exactness along comparison maps -/

section

variable {T : Type*} [CommRing T]
variable {P1 P0 K2 K1 K0 L2 L1 L0 N1 N0 : Type*} [AddCommGroup P1] [AddCommGroup P0]
  [AddCommGroup K2] [AddCommGroup K1] [AddCommGroup K0]
  [AddCommGroup L2] [AddCommGroup L1] [AddCommGroup L0] [AddCommGroup N1] [AddCommGroup N0]
  [Module T P1] [Module T P0] [Module T K2] [Module T K1] [Module T K0]
  [Module T L2] [Module T L1] [Module T L0] [Module T N1] [Module T N0]
  {d2 : K2 →ₗ[T] K1} {d1 : K1 →ₗ[T] K0} {e2 : L2 →ₗ[T] L1} {e1 : L1 →ₗ[T] L0}
  {u1 : K1 →ₗ[T] L1} {u0 : K0 →ₗ[T] L0} (hu : GoodMap d2 d1 e2 e1 u1 u0)
  {c1 : N1 →ₗ[T] N0} {v1 : K1 →ₗ[T] N1} {v0 : K0 →ₗ[T] N0}
  (hv : GoodMap d2 d1 (0 : PUnit.{1} →ₗ[T] N1) c1 v1 v0)
  {dP : P1 →ₗ[T] P0} {a1 : P1 →ₗ[T] L1} {a0 : P0 →ₗ[T] L0}
  {b1 : P1 →ₗ[T] K1} {b0 : P0 →ₗ[T] K0} {h0 : P0 →ₗ[T] L1} {h1 : P1 →ₗ[T] L2}
  (hb : ∀ p, d1 (b1 p) = b0 (dP p)) (hb0 : ∀ p, a0 p = u0 (b0 p) + e1 (h0 p))
  (hb1 : ∀ p, a1 p = u1 (b1 p) + h0 (dP p) + e2 (h1 p))
include hu hv hb hb0 hb1

private theorem zig_exact (inj0 : ∀ p l, a0 p = e1 l → ∃ e, dP e = p)
    (sur1 : ∀ l, e1 l = 0 → ∃ e, dP e = 0 ∧ ∃ l', l = a1 e + e2 l')
    (p : P0) (m : N1) (h : v0 (b0 p) = c1 m) : ∃ e, dP e = p ∧ v1 (b1 e) = m := by
  obtain ⟨k, hk⟩ := hv.i0 _ _ h
  obtain ⟨e0, he0⟩ := inj0 p (u1 k + h0 p) (by rw [map_add, hu.comm, hk, hb0])
  have hc : c1 (m - v1 (b1 e0)) = 0 := by rw [map_sub, hv.comm, hb, he0, h, sub_self]
  obtain ⟨k', hk', l', hl'⟩ := hv.s1 _ hc
  rw [LinearMap.zero_apply, add_zero] at hl'
  obtain ⟨e', he', l'', hl''⟩ := sur1 (u1 k') (by rw [hu.comm, hk', map_zero])
  obtain ⟨k2, hk2⟩ := hu.i1 (k' - b1 e') (by rw [map_sub, hb, he', hk', map_zero, sub_self])
    (l'' + h1 e') (by rw [map_sub, hl'', hb1, he', map_zero, map_add]; abel)
  obtain ⟨l3, hl3⟩ := hv.comm2 k2
  rw [LinearMap.zero_apply, hk2, map_sub, sub_eq_zero] at hl3
  refine ⟨e0 + e', by rw [map_add, he0, he', add_zero], ?_⟩
  rw [map_add, map_add, ← hl3, ← hl']; abel

omit hb hb1 in
private theorem zig_surj (sur0 : ∀ l, ∃ e l', l = a0 e + e1 l') (y : N0) :
    ∃ p m, y = v0 (b0 p) + c1 m := by
  obtain ⟨k, m, hy⟩ := hv.s0 y
  obtain ⟨p, l', hp⟩ := sur0 (u0 k)
  obtain ⟨k', hk'⟩ := hu.i0 (k - b0 p) (h0 p + l') (by rw [map_sub, hp, hb0, map_add]; abel)
  refine ⟨p, v1 k' + m, ?_⟩
  rw [map_add, hv.comm, hk', map_sub, hy]; abel

variable {t1 : P1 →ₗ[T] N1} {t0 : P0 →ₗ[T] N0} {H : P0 →ₗ[T] N1}
  (ht1 : ∀ p, v1 (b1 p) = t1 p + H (dP p)) (ht0 : ∀ p, v0 (b0 p) = t0 p + c1 (H p))
  {F1 : P1 → Prop} {F0 : P0 → Prop}

omit hb0 in
include ht1 in
private theorem zig_final1 (Fa : ∀ m, c1 m = 0 → ∃ q, F1 q ∧ dP q = 0 ∧ t1 q = m)
    (c : L1) (hc : e1 c = 0) : ∃ q, F1 q ∧ dP q = 0 ∧ ∃ l, c = a1 q + e2 l := by
  obtain ⟨k, hk, l, rfl⟩ := hu.s1 c hc
  obtain ⟨q, hq, hdq, hq'⟩ := Fa (v1 k) (by rw [hv.comm, hk, map_zero])
  obtain ⟨k', hk'⟩ := hv.i1 (k - b1 q) (by rw [map_sub, hb, hdq, hk, map_zero, sub_self]) 0 (by
    rw [map_sub, ht1, hdq, map_zero, hq', map_zero]; abel)
  obtain ⟨l', hl'⟩ := hu.comm2 k'
  rw [hk', map_sub] at hl'
  refine ⟨q, hq, hdq, l + l' - h1 q, ?_⟩
  rw [hb1, hdq, map_zero, map_sub, map_add, ← hl']; abel

omit hb hb1 in
include ht0 in
private theorem zig_final0 (Fb : ∀ q, F0 q → (∃ m, t0 q = c1 m) → ∃ e, F1 e ∧ dP e = q)
    (q : P0) (hq : F0 q) (l : L1) (h : a0 q = e1 l) : ∃ e, F1 e ∧ dP e = q := by
  refine Fb q hq ?_
  obtain ⟨k, hk⟩ := hu.i0 (b0 q) (l - h0 q) (by rw [map_sub, ← h, hb0]; abel)
  refine ⟨v1 k - H q, ?_⟩
  rw [map_sub, hv.comm, hk, ht0]; abel

omit hb hb1 in
include ht0 in
private theorem zig_final0' (Fc : ∀ y, ∃ q, F0 q ∧ ∃ m, y - t0 q = c1 m) (c : L0) :
    ∃ q, F0 q ∧ ∃ l, c = a0 q + e1 l := by
  obtain ⟨k, l, rfl⟩ := hu.s0 c
  obtain ⟨q, hq, m, hm⟩ := Fc (v0 k)
  obtain ⟨k', hk'⟩ := hv.i0 (k - b0 q) (m - H q) (by
    rw [map_sub, map_sub, ht0, ← hm]; abel)
  refine ⟨q, hq, u1 k' + l - h0 q, ?_⟩
  rw [hb0, map_sub, map_add, hu.comm, hk', map_sub]; abel

end

/-! ### Extensions of scalars and commuting squares -/

section

/-- An additive map presenting an extension of scalars. -/
private structure IsExt {A O : Type} [CommRing A] [CommRing O] (ρ : A →+* O) {P N : Type}
    [AddCommGroup P] [Module A P] [AddCommGroup N] [Module O N] (ι : P →+ N) : Prop where
  semi : ∀ a p, ι (a • p) = ρ a • ι p
  span : ∀ n, n ∈ Submodule.span O (Set.range ι)
  lift : ∀ (Y : Type) [AddCommGroup Y] [Module O Y] (g : P →+ Y),
    (∀ a p, g (a • p) = ρ a • g p) → ∃ l : N →ₗ[O] Y, ∀ p, l (ι p) = g p

variable {A O : Type} [CommRing A] [CommRing O] {ρ : A →+* O}

private theorem IsExt.eq {P N : Type} [AddCommGroup P] [Module A P] [AddCommGroup N] [Module O N]
    {ι : P →+ N} (h : IsExt ρ ι) {A' Y : Type} [CommRing A'] [AddCommGroup Y] [Module A' Y]
    (σ : O →+* A') (f g : N →+ Y) (hf : ∀ t n, f (t • n) = σ t • f n)
    (hg : ∀ t n, g (t • n) = σ t • g n) (hfg : ∀ p, f (ι p) = g (ι p)) (n : N) : f n = g n := by
  refine Submodule.span_induction (p := fun n _ => f n = g n) ?_ ?_ ?_ ?_ (h.span n)
  · rintro _ ⟨p, rfl⟩; exact hfg p
  · rw [map_zero, map_zero]
  · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb]
  · intro t a _ ha; rw [hf, hg, ha]

private theorem IsExt.eqL {P N : Type} [AddCommGroup P] [Module A P] [AddCommGroup N] [Module O N]
    {ι : P →+ N} (h : IsExt ρ ι) {Y : Type} [AddCommGroup Y] [Module O Y]
    (f g : N →ₗ[O] Y) (hfg : ∀ p, f (ι p) = g (ι p)) (n : N) : f n = g n :=
  h.eq (RingHom.id O) f.toAddMonoidHom g.toAddMonoidHom (map_smul f) (map_smul g) hfg n

private theorem IsExt.lift_semi {P N : Type} [AddCommGroup P] [Module A P] [AddCommGroup N]
    [Module O N]
    {ι : P →+ N} (h : IsExt ρ ι) {A' Y : Type} [CommRing A'] [AddCommGroup Y] [Module A' Y]
    (σ : O →+* A') (g : P →+ Y) (hg : ∀ a p, g (a • p) = σ (ρ a) • g p) :
    ∃ l : N →+ Y, (∀ t n, l (t • n) = σ t • l n) ∧ ∀ p, l (ι p) = g p := by
  let _ : Module O Y := Module.compHom Y σ
  obtain ⟨l, hl⟩ := h.lift Y g hg
  exact ⟨l.toAddMonoidHom, fun t n => map_smul l t n, hl⟩

variable {P1 P0 N1 N0 : Type} [AddCommGroup P1] [AddCommGroup P0] [AddCommGroup N1]
  [AddCommGroup N0] [Module A P1] [Module A P0] [Module O N1] [Module O N0]
  {ι1 : P1 →+ N1} {ι0 : P0 →+ N0} (hι1 : IsExt ρ ι1) (hι0 : IsExt ρ ι0)
  {dP : P1 →ₗ[A] P0} {dN : N1 →ₗ[O] N0} (hd : ∀ e, dN (ι1 e) = ι0 (dP e))
  {K2 K1 K0 L2 L1 L0 : Type} [AddCommGroup K2] [AddCommGroup K1] [AddCommGroup K0]
  [AddCommGroup L2] [AddCommGroup L1] [AddCommGroup L0] [Module A K2] [Module A K1] [Module A K0]
  [Module A L2] [Module A L1] [Module A L0]
  {d1 : K1 →ₗ[A] K0} {e2 : L2 →ₗ[A] L1} {e1 : L1 →ₗ[A] L0}
  {u1 : K1 →ₗ[A] L1} {u0 : K0 →ₗ[A] L0}
  {K2' K1' K0' L2' L1' L0' : Type} [AddCommGroup K2'] [AddCommGroup K1'] [AddCommGroup K0']
  [AddCommGroup L2'] [AddCommGroup L1'] [AddCommGroup L0'] [Module O K2'] [Module O K1']
  [Module O K0'] [Module O L2'] [Module O L1'] [Module O L0']
  {d2' : K2' →ₗ[O] K1'} {d1' : K1' →ₗ[O] K0'} {e2' : L2' →ₗ[O] L1'} {e1' : L1' →ₗ[O] L0'}
  {u1' : K1' →ₗ[O] L1'} {u0' : K0' →ₗ[O] L0'}
  {κ2 : L2 →+ L2'} {κ1 : L1 →+ L1'} {κ0 : L0 →+ L0'} {s1 : K1 →+ K1'} {s0 : K0 →+ K0'}

/-- Compatible semilinear maps on two comparison maps. -/
private structure SqMaps (ρ : A →+* O) (d1 : K1 →ₗ[A] K0) (e2 : L2 →ₗ[A] L1) (e1 : L1 →ₗ[A] L0)
    (u1 : K1 →ₗ[A] L1) (u0 : K0 →ₗ[A] L0) (d1' : K1' →ₗ[O] K0') (e2' : L2' →ₗ[O] L1')
    (e1' : L1' →ₗ[O] L0') (u1' : K1' →ₗ[O] L1') (u0' : K0' →ₗ[O] L0')
    (κ2 : L2 →+ L2') (κ1 : L1 →+ L1') (κ0 : L0 →+ L0') (s1 : K1 →+ K1') (s0 : K0 →+ K0') :
    Prop where
  sκ2 : ∀ a l, κ2 (a • l) = ρ a • κ2 l
  sκ1 : ∀ a l, κ1 (a • l) = ρ a • κ1 l
  ss1 : ∀ a l, s1 (a • l) = ρ a • s1 l
  ss0 : ∀ a l, s0 (a • l) = ρ a • s0 l
  κe2 : ∀ l, κ1 (e2 l) = e2' (κ2 l)
  κe1 : ∀ l, κ0 (e1 l) = e1' (κ1 l)
  sd : ∀ k, d1' (s1 k) = s0 (d1 k)
  κu1 : ∀ k, κ1 (u1 k) = u1' (s1 k)
  κu0 : ∀ k, κ0 (u0 k) = u0' (s0 k)

include hι1 hι0 hd in
/-- Lifts of a chain map along a comparison map extend to the extension of scalars. -/
private theorem ext_lift (hs : SqMaps ρ d1 e2 e1 u1 u0 d1' e2' e1' u1' u0' κ2 κ1 κ0 s1 s0)
    {ψ1 : P1 →ₗ[A] L1} {ψ0 : P0 →ₗ[A] L0} {b1 : P1 →ₗ[A] K1} {b0 : P0 →ₗ[A] K0}
    {h0 : P0 →ₗ[A] L1} {h1 : P1 →ₗ[A] L2} (hb : ∀ p, d1 (b1 p) = b0 (dP p))
    (hb0 : ∀ p, ψ0 p = u0 (b0 p) + e1 (h0 p))
    (hb1 : ∀ p, ψ1 p = u1 (b1 p) + h0 (dP p) + e2 (h1 p))
    {a1 : N1 →ₗ[O] L1'} {a0 : N0 →ₗ[O] L0'} (ha1 : ∀ e, a1 (ι1 e) = κ1 (ψ1 e))
    (ha0 : ∀ e, a0 (ι0 e) = κ0 (ψ0 e)) :
    ∃ (c1 : N1 →ₗ[O] K1') (c0 : N0 →ₗ[O] K0') (g0 : N0 →ₗ[O] L1') (g1 : N1 →ₗ[O] L2'),
      (∀ e, c1 (ι1 e) = s1 (b1 e)) ∧ (∀ e, c0 (ι0 e) = s0 (b0 e)) ∧
      (∀ n, d1' (c1 n) = c0 (dN n)) ∧ (∀ n, a0 n = u0' (c0 n) + e1' (g0 n)) ∧
        ∀ n, a1 n = u1' (c1 n) + g0 (dN n) + e2' (g1 n) := by
  obtain ⟨c1, hc1⟩ := hι1.lift _ (s1.comp b1.toAddMonoidHom) (fun a p => by
    change s1 (b1 (a • p)) = ρ a • s1 (b1 p); rw [map_smul, hs.ss1])
  obtain ⟨c0, hc0⟩ := hι0.lift _ (s0.comp b0.toAddMonoidHom) (fun a p => by
    change s0 (b0 (a • p)) = ρ a • s0 (b0 p); rw [map_smul, hs.ss0])
  obtain ⟨g0, hg0⟩ := hι0.lift _ (κ1.comp h0.toAddMonoidHom) (fun a p => by
    change κ1 (h0 (a • p)) = ρ a • κ1 (h0 p); rw [map_smul, hs.sκ1])
  obtain ⟨g1, hg1⟩ := hι1.lift _ (κ2.comp h1.toAddMonoidHom) (fun a p => by
    change κ2 (h1 (a • p)) = ρ a • κ2 (h1 p); rw [map_smul, hs.sκ2])
  change ∀ p, c1 (ι1 p) = s1 (b1 p) at hc1
  change ∀ p, c0 (ι0 p) = s0 (b0 p) at hc0
  change ∀ p, g0 (ι0 p) = κ1 (h0 p) at hg0
  change ∀ p, g1 (ι1 p) = κ2 (h1 p) at hg1
  refine ⟨c1, c0, g0, g1, hc1, hc0, ?_, ?_, ?_⟩
  · refine hι1.eqL (d1'.comp c1) (c0.comp dN) fun p => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hc1, hd, hc0, hs.sd, hb]
  · refine hι0.eqL a0 (u0'.comp c0 + e1'.comp g0) fun p => ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hc0, hg0, ha0, hb0,
      map_add, hs.κu0, hs.κe1]
  · refine hι1.eqL a1 (u1'.comp c1 + g0.comp dN + e2'.comp g1) fun p => ?_
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hc1, hg1, hd, hg0, ha1, hb1, map_add, map_add, hs.κu1, hs.κe2]

end

/-! ### Polynomial resolutions in low degrees -/

noncomputable section

open CategoryTheory Limits Opposite Category AlgebraicTopology Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (R : PolynomialResolution A B)

/-- The face maps of the resolution, as algebra maps. -/
private abbrev face (n : ℕ) (i : Fin (n + 2)) :
    R.algebra.obj (op ⦋n + 1⦌) →ₐ[A] R.algebra.obj (op ⦋n⦌) :=
  (R.algebra.δ i).hom

/-- The augmentation of a term. -/
private abbrev aug (n : SimplexCategoryᵒᵖ) : R.algebra.obj n →ₐ[A] B := (R.augmentation.app n).hom

/-- The functor to modules. -/
private abbrev toMod : CommAlgCat.{0} A ⥤ ModuleCat.{0} A :=
  forget₂ (CommAlgCat.{0} A) (AlgCat.{0} A) ⋙ forget₂ (AlgCat.{0} A) (ModuleCat.{0} A)

/-- The augmentation on alternating face map complexes. -/
private abbrev augC := (alternatingFaceMapComplex (ModuleCat.{0} A)).map
  (Functor.whiskerRight R.augmentation (toMod (A := A)))

private theorem res_exact0 (u : R.algebra.obj (op ⦋0⦌)) (hu : aug R _ u = 0) :
    ∃ q, face R 0 0 q - face R 0 1 q = u := by
  have := R.augmentation_quasiIso
  have h0 : QuasiIsoAt (augC R) 0 := this.quasiIsoAt 0
  have h1 : IsIso (HomologicalComplex.homologyMap (augC R) 0) := inferInstance
  obtain ⟨y, hy⟩ := cx_lift_boundary (augC R) (i := 1) (j := 0) (k := 0) (by simp) (by simp) u
    (by simp) 0 (by
      rw [map_zero]
      exact hu.symm)
  refine ⟨y, ?_⟩
  rw [← hy]
  have e := AlternatingFaceMapComplex.obj_d_eq
    (((SimplicialObject.whiskering _ _).obj (toMod (A := A))).obj R.algebra) 0
  refine Eq.trans ?_ (congr($e y)).symm
  simp [Fin.sum_univ_two, sub_eq_add_neg]

private theorem sum_hom_apply {S : Type} [Ring S] {M N : ModuleCat.{0} S} {ι : Type*} (s : Finset ι)
    (f : ι → (M ⟶ N)) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private theorem res_exact1 (q : R.algebra.obj (op ⦋1⦌)) (hq : face R 0 0 q = face R 0 1 q) :
    ∃ p, face R 1 0 p - face R 1 1 p + face R 1 2 p = q := by
  have := R.augmentation_quasiIso
  have h0 : QuasiIsoAt (augC R) 1 := this.quasiIsoAt 1
  have h1 : IsIso (HomologicalComplex.homologyMap (augC R) 1) := inferInstance
  obtain ⟨y, hy⟩ := cx_lift_boundary (augC R) (i := 2) (j := 1) (k := 0) (by simp) (by simp) q
    (by
      have e := AlternatingFaceMapComplex.obj_d_eq
        (((SimplicialObject.whiskering _ _).obj (toMod (A := A))).obj R.algebra) 0
      refine (congr($e q)).trans ?_
      suffices h : face R 0 0 q - face R 0 1 q = 0 by
        simpa [Fin.sum_univ_two, sub_eq_add_neg] using h
      exact sub_eq_zero.2 hq) (aug R _ q) (by
      have e := AlternatingFaceMapComplex.obj_d_eq
        (((SimplicialObject.whiskering _ _).obj (toMod (A := A))).obj
          ((SimplicialObject.const (CommAlgCat.{0} A)).obj (CommAlgCat.of A B))) 1
      refine (congr($e (aug R _ q))).trans ?_
      rw [sum_hom_apply, Fin.sum_univ_three]
      change ((-1 : ℤ) ^ 0 • aug R _ q) + ((-1 : ℤ) ^ 1 • aug R _ q) +
        ((-1 : ℤ) ^ 2 • aug R _ q) = aug R _ q
      simp)
  refine ⟨y, ?_⟩
  rw [← hy]
  have e := AlternatingFaceMapComplex.obj_d_eq
    (((SimplicialObject.whiskering _ _).obj (toMod (A := A))).obj R.algebra) 1
  refine Eq.trans ?_ (congr($e y)).symm
  simp [Fin.sum_univ_three, sub_eq_add_neg]

/-- The class of a pure differential in the affine complex. -/
private def del (n : ℕ) (r : R.algebra.obj (op ⦋n⦌)) : (affineComplex R).X (-(n : ℤ)) :=
  (affineDegreeIso R n).inv (CommAlgCat.resolutionCotangentTermDifferential A
    (CommAlgCat.of A B) R.algebra R.augmentation (op ⦋n⦌) r)

private theorem del_hom_ext (n : ℕ) {N : ModuleCat.{0} B} (f g : (affineComplex R).X (-(n : ℤ)) ⟶ N)
    (h : ∀ r, f (del R n r) = g (del R n r)) : f = g := by
  rw [← cancel_epi (affineDegreeIso R n).inv]
  exact CommAlgCat.resolutionCotangentTerm_hom_ext A (CommAlgCat.of A B) R.algebra
    R.augmentation (op ⦋n⦌) _ _ h

/-- Pure differentials generate the terms of the affine complex. -/
private theorem del_span (n : ℕ) (ω : (affineComplex R).X (-(n : ℤ))) :
    ω ∈ Submodule.span B (Set.range (del R n)) := by
  let S := Submodule.span B (Set.range (del R n))
  have h : ModuleCat.ofHom S.mkQ = 0 := del_hom_ext R n (N := ModuleCat.of B (_ ⧸ S)) _ _
    fun r => (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨r, rfl⟩)
  exact (Submodule.Quotient.mk_eq_zero S).1 (congr($h ω))

private theorem d_del (n : ℕ) (q : R.algebra.obj (op ⦋n + 1⦌)) :
    (affineComplex R).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (del R (n + 1) q) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • del R n (face R n i q) := by
  have e := HomologicalComplex.extend_d_eq
    ((alternatingFaceMapComplex (ModuleCat.{0} B)).obj
      (CommAlgCat.resolutionCotangentSimplicialModule A (CommAlgCat.of A B)
        R.algebra R.augmentation).object) (ComplexShape.embeddingUpIntLE 0)
    (i := n + 1) (j := n) (i' := -((n + 1 : ℕ) : ℤ)) (j' := -(n : ℤ)) (by simp) (by simp)
  have e2 := AlternatingFaceMapComplex.obj_d_eq
    (CommAlgCat.resolutionCotangentSimplicialModule A (CommAlgCat.of A B)
        R.algebra R.augmentation).object n
  have e3 : (affineComplex R).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (del R (n + 1) q) =
      (affineDegreeIso R n).inv ((((alternatingFaceMapComplex (ModuleCat.{0} B)).obj
      (CommAlgCat.resolutionCotangentSimplicialModule A (CommAlgCat.of A B)
        R.algebra R.augmentation).object).d (n + 1) n)
          (CommAlgCat.resolutionCotangentTermDifferential A
            (CommAlgCat.of A B) R.algebra R.augmentation (op ⦋n + 1⦌) q)) := by
    refine (congr($e (del R (n + 1) q))).trans ?_
    refine congrArg (affineDegreeIso R n).inv (congrArg _ ?_)
    exact congr($((affineDegreeIso R (n + 1)).inv_hom_id) _)
  rw [e3]
  refine (congrArg (affineDegreeIso R n).inv (congr($e2 _))).trans ?_
  refine (congrArg (affineDegreeIso R n).inv (sum_hom_apply _ _ _)).trans ?_
  refine (map_sum (affineDegreeIso R n).inv.hom _ _).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have e4 : ∀ (M N : ModuleCat.{0} B) (z : ℤ) (g : M ⟶ N) (x : M), (z • g) x = z • g x :=
    fun _ _ z g x => by
      change (z • g).hom x = z • g.hom x
      rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  refine (congrArg (affineDegreeIso R n).inv.hom (e4 _ _ _ _ _)).trans ?_
  refine (map_zsmul (affineDegreeIso R n).inv.hom _ _).trans ?_
  congr 1
  refine congrArg (affineDegreeIso R n).inv ?_
  exact CommAlgCat.resolutionCotangentMap_D A (CommAlgCat.of A B) R.algebra R.augmentation _ q

end

/-! ### Resolutions and naive cotangent complexes -/

noncomputable section

open CategoryTheory Limits Opposite Category AlgebraicTopology Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (R : PolynomialResolution A B)

/-- Semilinear maps out of the terms of the affine complex from derivations. -/
private theorem exists_lift (n : ℕ) {T : Type} [CommRing T] (e : B →+* T) {N : Type}
    [AddCommGroup N]
    [Module T N] (D : R.algebra.obj (op ⦋n⦌) →+ N)
    (hmul : ∀ r s, D (r * s) = e (aug R _ r) • D s + e (aug R _ s) • D r)
    (halg : ∀ a, D (algebraMap A _ a) = 0) :
    ∃ φ : (affineComplex R).X (-(n : ℤ)) →ₛₗ[e] N, ∀ r, φ (del R n r) = D r := by
  let mB : Module B N := Module.compHom N e
  let mP : Module (R.algebra.obj (op ⦋n⦌)) N := Module.compHom N (aug R (op ⦋n⦌)).toRingHom
  let mA : Module A N := Module.compHom N (algebraMap A (R.algebra.obj (op ⦋n⦌)))
  have : IsScalarTower A (R.algebra.obj (op ⦋n⦌)) N := ⟨fun a r x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  have hsmul : ∀ (r : R.algebra.obj (op ⦋n⦌)) (x : N), r • x = e (aug R _ r) • x := fun _ _ => rfl
  let D' : Derivation A (R.algebra.obj (op ⦋n⦌)) N :=
    { toFun := D
      map_add' := map_add D
      map_smul' := fun a r => by
        rw [Algebra.smul_def, hmul, halg, smul_zero, add_zero]
        rfl
      map_one_eq_zero' := by
        have := halg 1
        rwa [map_one] at this
      leibniz' := hmul }
  let l : ModuleCat.of (R.algebra.obj (op ⦋n⦌)) (KaehlerDifferential A (R.algebra.obj (op ⦋n⦌))) ⟶
      (ModuleCat.restrictScalars (CommAlgCat.resolutionAugmentationHom A (CommAlgCat.of A B)
        R.algebra R.augmentation (op ⦋n⦌))).obj (ModuleCat.of B N) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (CommAlgCat.resolutionAugmentationHom A
      (CommAlgCat.of A B) R.algebra R.augmentation (op ⦋n⦌))).obj (ModuleCat.of B N))
      D'.liftKaehlerDifferential
  let g : CommAlgCat.resolutionCotangentTerm A (CommAlgCat.of A B) R.algebra R.augmentation
      (op ⦋n⦌) ⟶ ModuleCat.of B N :=
    ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars _ l
  have hg : ∀ r, g (CommAlgCat.resolutionCotangentTermDifferential A (CommAlgCat.of A B)
      R.algebra R.augmentation (op ⦋n⦌) r) = D r := fun r => by
    refine (ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_tmul
      (X := ModuleCat.of (R.algebra.obj (op ⦋n⦌)) (KaehlerDifferential A (R.algebra.obj (op ⦋n⦌))))
      (Y := ModuleCat.of B N) _ l (1 : B) (KaehlerDifferential.D A _ r)).trans ?_
    rw [one_smul]
    exact D'.liftKaehlerDifferential_comp_D r
  refine ⟨{ toFun := fun ω => g ((affineDegreeIso R n).hom ω)
            map_add' := fun a b => (congrArg g (map_add (affineDegreeIso R n).hom.hom a b)).trans
              (map_add g.hom _ _)
            map_smul' := fun b ω =>
              (congrArg g (map_smul (affineDegreeIso R n).hom.hom b ω)).trans
                (map_smul g.hom b _) }, fun r => ?_⟩
  change g ((affineDegreeIso R n).hom ((affineDegreeIso R n).inv _)) = D r
  rw [← hg r]
  congr 1
  exact congr($((affineDegreeIso R n).inv_hom_id) _)

/-- Semilinear maps out of the terms of the affine complex agree if they agree on pure
differentials. -/
private theorem lift_unique (n : ℕ) {T : Type} [CommRing T] (e : B →+* T) {N : Type}
    [AddCommGroup N]
    [Module T N] (φ ψ : (affineComplex R).X (-(n : ℤ)) →ₛₗ[e] N)
    (h : ∀ r, φ (del R n r) = ψ (del R n r)) (ω : (affineComplex R).X (-(n : ℤ))) :
    φ ω = ψ ω := by
  refine Submodule.span_induction (p := fun ω _ => φ ω = ψ ω) ?_ ?_ ?_ ?_ (del_span R n ω)
  · rintro _ ⟨r, rfl⟩; exact h r
  · rw [map_zero, map_zero]
  · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb]
  · intro b a _ ha
    rw [φ.map_smulₛₗ, ψ.map_smulₛₗ, ha]

private theorem del_add (n : ℕ) (r s : R.algebra.obj (op ⦋n⦌)) :
    del R n (r + s) = del R n r + del R n s := by
  let P := R.algebra.obj (op ⦋n⦌)
  let _ : Algebra P B := (CommAlgCat.resolutionAugmentationHom A (CommAlgCat.of A B)
    R.algebra R.augmentation (op ⦋n⦌)).toAlgebra
  have key : ((1 : B) ⊗ₜ[P] KaehlerDifferential.D A P (r + s) :
      TensorProduct P B (KaehlerDifferential A P)) =
      (1 : B) ⊗ₜ[P] KaehlerDifferential.D A P r + (1 : B) ⊗ₜ[P] KaehlerDifferential.D A P s := by
    rw [map_add, TensorProduct.tmul_add]
  exact (congrArg (affineDegreeIso R n).inv.hom key).trans
    (map_add (affineDegreeIso R n).inv.hom _ _)

private theorem del_mul (n : ℕ) (r s : R.algebra.obj (op ⦋n⦌)) :
    del R n (r * s) = aug R _ r • del R n s + aug R _ s • del R n r := by
  let P := R.algebra.obj (op ⦋n⦌)
  let _ : Algebra P B := (CommAlgCat.resolutionAugmentationHom A (CommAlgCat.of A B)
    R.algebra R.augmentation (op ⦋n⦌)).toAlgebra
  have h1 : ∀ (p : P) (ω : KaehlerDifferential A P), ((1 : B) ⊗ₜ[P] (p • ω) :
      TensorProduct P B (KaehlerDifferential A P)) = (aug R _ p) • ((1 : B) ⊗ₜ[P] ω) := by
    intro p ω
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rfl
  have key : ((1 : B) ⊗ₜ[P] KaehlerDifferential.D A P (r * s) :
      TensorProduct P B (KaehlerDifferential A P)) =
      (aug R _ r) • ((1 : B) ⊗ₜ[P] KaehlerDifferential.D A P s) +
        (aug R _ s) • ((1 : B) ⊗ₜ[P] KaehlerDifferential.D A P r) := by
    rw [Derivation.leibniz, TensorProduct.tmul_add, h1, h1]
  refine (congrArg (affineDegreeIso R n).inv.hom key).trans ?_
  refine (map_add (affineDegreeIso R n).inv.hom _ _).trans ?_
  exact congrArg₂ (· + ·) (map_smul (affineDegreeIso R n).inv.hom _ _)
    (map_smul (affineDegreeIso R n).inv.hom _ _)

private theorem del_algebraMap (n : ℕ) (a : A) : del R n (algebraMap A _ a) = 0 := by
  let P := R.algebra.obj (op ⦋n⦌)
  let _ : Algebra P B := (CommAlgCat.resolutionAugmentationHom A (CommAlgCat.of A B)
    R.algebra R.augmentation (op ⦋n⦌)).toAlgebra
  have key : ((1 : B) ⊗ₜ[P] KaehlerDifferential.D A P (algebraMap A P a) :
      TensorProduct P B (KaehlerDifferential A P)) = 0 := by
    rw [Derivation.map_algebraMap, TensorProduct.tmul_zero]
  exact (congrArg (affineDegreeIso R n).inv.hom key).trans (map_zero _)

end

/-! ### Resolutions and naive cotangent complexes in degree one -/

noncomputable section

open CategoryTheory Limits Opposite Category AlgebraicTopology Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (R : PolynomialResolution A B)
variable {k T : Type} [CommRing k] [CommRing T] [Algebra k T] (E : Algebra.Extension.{0} k T)

/-- A lift of a ring map from the chart ring to a presentation of the target ring. -/
private structure Lift (b : A →+* k) (e : B →+* T) where
  hom : R.algebra.obj (op ⦋0⦌) →+* E.Ring
  aug : ∀ r, algebraMap E.Ring T (hom r) = e (aug R _ r)
  base : ∀ a, hom (algebraMap A _ a) = algebraMap k E.Ring (b a)

variable {R E} {b : A →+* k} {e : B →+* T}

private theorem aug_face (n : ℕ) (i : Fin (n + 2)) (q : R.algebra.obj (op ⦋n + 1⦌)) :
    aug R _ (face R n i q) = aug R _ q := by
  have h := R.augmentation.naturality (SimplexCategory.δ i).op
  exact congrArg (fun f : R.algebra.obj (op ⦋n + 1⦌) ⟶ CommAlgCat.of A B => f q) h

private theorem one_tmul_smul (p : E.Ring) (ω : Ω[E.Ring⁄k]) :
    ((1 : T) ⊗ₜ[E.Ring] (p • ω) : E.CotangentSpace) = algebraMap E.Ring T p • (1 ⊗ₜ ω) := by
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def]
  rfl

private theorem exists_nl0 (l : Lift R E b e) : ∃ φ : (affineComplex R).X (-((0 : ℕ) : ℤ)) →ₛₗ[e]
    E.CotangentSpace, ∀ r, φ (del R 0 r) = 1 ⊗ₜ KaehlerDifferential.D k E.Ring (l.hom r) := by
  refine exists_lift R 0 e (N := E.CotangentSpace)
    { toFun := fun r => 1 ⊗ₜ KaehlerDifferential.D k E.Ring (l.hom r)
      map_zero' := by simp
      map_add' := fun r s => by rw [map_add, map_add, TensorProduct.tmul_add] } ?_ ?_
  · intro r s
    change (1 : T) ⊗ₜ KaehlerDifferential.D k E.Ring (l.hom (r * s)) = _
    rw [map_mul, Derivation.leibniz, TensorProduct.tmul_add, one_tmul_smul, one_tmul_smul,
      l.aug, l.aug]
    rfl
  · intro a
    change (1 : T) ⊗ₜ KaehlerDifferential.D k E.Ring (l.hom (algebraMap A _ a)) = _
    rw [l.base, Derivation.map_algebraMap, TensorProduct.tmul_zero]

/-- The degree-zero comparison with a naive cotangent complex. -/
private def nl0 (l : Lift R E b e) : (affineComplex R).X (-((0 : ℕ) : ℤ)) →ₛₗ[e] E.CotangentSpace :=
  (exists_nl0 l).choose

private theorem nl0_del (l : Lift R E b e) (r) :
    nl0 l (del R 0 r) = 1 ⊗ₜ KaehlerDifferential.D k E.Ring (l.hom r) :=
  (exists_nl0 l).choose_spec r

private theorem face_mem (l : Lift R E b e) (q : R.algebra.obj (op ⦋1⦌)) :
    l.hom (face R 0 0 q) - l.hom (face R 0 1 q) ∈ E.ker := by
  change algebraMap E.Ring T _ = 0
  rw [map_sub, l.aug, l.aug, aug_face, aug_face, sub_self]

private theorem mk_eq {x y : E.ker} (h : (x : E.Ring) = y) : Algebra.Extension.Cotangent.mk x =
    Algebra.Extension.Cotangent.mk y := by rw [Subtype.ext h]

private theorem mk_mul (p : E.Ring) (x : E.ker) (h : p * (x : E.Ring) ∈ E.ker) :
    Algebra.Extension.Cotangent.mk ⟨p * (x : E.Ring), h⟩ =
      algebraMap E.Ring T p • Algebra.Extension.Cotangent.mk x := by
  have : (⟨p * (x : E.Ring), h⟩ : E.ker) = p • x := rfl
  rw [this, map_smul, algebraMap_smul]

private theorem exists_nl1 (l : Lift R E b e) : ∃ φ : (affineComplex R).X (-((1 : ℕ) : ℤ)) →ₛₗ[e]
    E.Cotangent, ∀ q, φ (del R 1 q) = Algebra.Extension.Cotangent.mk
      ⟨l.hom (face R 0 0 q) - l.hom (face R 0 1 q), face_mem l q⟩ := by
  refine exists_lift R 1 e (N := E.Cotangent)
    { toFun := fun q => Algebra.Extension.Cotangent.mk
        ⟨l.hom (face R 0 0 q) - l.hom (face R 0 1 q), face_mem l q⟩
      map_zero' := by
        rw [← map_zero (Algebra.Extension.Cotangent.mk (P := E))]
        exact mk_eq (by simp)
      map_add' := fun r s => by
        rw [← map_add]
        exact mk_eq (by simp only [map_add, AddMemClass.mk_add_mk]; ring) } ?_ ?_
  · intro r s
    have h1 : ∀ q, algebraMap E.Ring T (l.hom (face R 0 0 q)) = e (aug R _ q) := fun q => by
      rw [l.aug, aug_face]
    have h2 : ∀ q, algebraMap E.Ring T (l.hom (face R 0 1 q)) = e (aug R _ q) := fun q => by
      rw [l.aug, aug_face]
    have m1 := E.ker.mul_mem_left (l.hom (face R 0 0 r)) (face_mem l s)
    have m2 := E.ker.mul_mem_left (l.hom (face R 0 1 s)) (face_mem l r)
    have := congrArg₂ (· + ·)
      (mk_mul (l.hom (face R 0 0 r)) ⟨_, face_mem l s⟩ m1)
      (mk_mul (l.hom (face R 0 1 s)) ⟨_, face_mem l r⟩ m2)
    rw [h1, h2] at this
    refine Eq.trans ?_ this
    dsimp only
    rw [← map_add (Algebra.Extension.Cotangent.mk (P := E))]
    refine mk_eq ?_
    simp only [map_mul, AddMemClass.mk_add_mk]
    ring
  · intro a
    refine Eq.trans ?_ (map_zero (Algebra.Extension.Cotangent.mk (P := E)))
    refine mk_eq ?_
    simp

/-- The degree-one comparison with a naive cotangent complex. -/
private def nl1 (l : Lift R E b e) : (affineComplex R).X (-((1 : ℕ) : ℤ)) →ₛₗ[e] E.Cotangent :=
  (exists_nl1 l).choose

private theorem nl1_del (l : Lift R E b e) (q) : nl1 l (del R 1 q) = Algebra.Extension.Cotangent.mk
    ⟨l.hom (face R 0 0 q) - l.hom (face R 0 1 q), face_mem l q⟩ :=
  (exists_nl1 l).choose_spec q

private theorem d_del1 (q : R.algebra.obj (op ⦋1⦌)) :
    (affineComplex R).d (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) (del R 1 q) =
      del R 0 (face R 0 0 q) - del R 0 (face R 0 1 q) := by
  rw [d_del R 0 q, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- The comparison is a map of complexes. -/
private theorem nl_comm (l : Lift R E b e) (ω) : E.cotangentComplex (nl1 l ω) =
    nl0 l ((affineComplex R).d (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) ω) := by
  refine lift_unique R 1 e (E.cotangentComplex.comp (nl1 l))
    ((nl0 l).comp ((affineComplex R).d (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ))).hom) (fun q => ?_) ω
  change E.cotangentComplex (nl1 l (del R 1 q)) = nl0 l ((affineComplex R).d _ _ (del R 1 q))
  rw [nl1_del, d_del1, map_sub, nl0_del, nl0_del, Algebra.Extension.cotangentComplex_mk, map_sub,
    TensorProduct.tmul_sub]

/-- Two lifts give homotopic comparisons. -/
private theorem exists_homotopy (l l' : Lift R E b e) :
    ∃ H : (affineComplex R).X (-((0 : ℕ) : ℤ)) →ₛₗ[e] E.Cotangent,
      (∀ ω, nl0 l' ω = nl0 l ω + E.cotangentComplex (H ω)) ∧
      ∀ η, nl1 l' η = nl1 l η + H ((affineComplex R).d (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) η) := by
  have hm : ∀ r, l'.hom r - l.hom r ∈ E.ker := fun r => by
    change algebraMap E.Ring T _ = 0
    rw [map_sub, l.aug, l'.aug, sub_self]
  obtain ⟨H, hH⟩ := exists_lift R 0 e (N := E.Cotangent)
    { toFun := fun r => Algebra.Extension.Cotangent.mk ⟨l'.hom r - l.hom r, hm r⟩
      map_zero' := by
        rw [← map_zero (Algebra.Extension.Cotangent.mk (P := E))]
        exact mk_eq (by simp)
      map_add' := fun r s => by
        rw [← map_add]
        exact mk_eq (by simp only [map_add, AddMemClass.mk_add_mk]; ring) } (by
      intro r s
      have m1 := E.ker.mul_mem_left (l'.hom r) (hm s)
      have m2 := E.ker.mul_mem_left (l.hom s) (hm r)
      have := congrArg₂ (· + ·) (mk_mul (l'.hom r) ⟨_, hm s⟩ m1) (mk_mul (l.hom s) ⟨_, hm r⟩ m2)
      rw [l'.aug, l.aug] at this
      refine Eq.trans ?_ this
      dsimp only
      rw [← map_add (Algebra.Extension.Cotangent.mk (P := E))]
      refine mk_eq ?_
      simp only [map_mul, AddMemClass.mk_add_mk]
      ring) (by
      intro a
      refine Eq.trans ?_ (map_zero (Algebra.Extension.Cotangent.mk (P := E)))
      refine mk_eq ?_
      simp [l.base, l'.base])
  refine ⟨H, fun ω => ?_, fun η => ?_⟩
  · refine lift_unique R 0 e (nl0 l') (nl0 l + E.cotangentComplex.comp H) (fun r => ?_) ω
    change nl0 l' _ = nl0 l _ + E.cotangentComplex (H _)
    rw [nl0_del, nl0_del, hH]
    change _ = _ + E.cotangentComplex (Algebra.Extension.Cotangent.mk ⟨l'.hom r - l.hom r, hm r⟩)
    rw [Algebra.Extension.cotangentComplex_mk, map_sub, TensorProduct.tmul_sub]
    abel
  · refine lift_unique R 1 e (nl1 l') (nl1 l + H.comp
      ((affineComplex R).d (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ))).hom) (fun q => ?_) η
    change nl1 l' _ = nl1 l _ + H ((affineComplex R).d _ _ (del R 1 q))
    rw [nl1_del, nl1_del, d_del1, map_sub, hH, hH]
    change _ = _ + (Algebra.Extension.Cotangent.mk ⟨_, hm _⟩ -
      Algebra.Extension.Cotangent.mk ⟨_, hm _⟩)
    rw [← map_sub (Algebra.Extension.Cotangent.mk (P := E)),
      ← map_add (Algebra.Extension.Cotangent.mk (P := E))]
    refine mk_eq ?_
    simp only [AddSubgroupClass.coe_sub, Submodule.coe_add]
    ring

end

/-! ### Homology of the resolution complex in degree one -/

noncomputable section

open CategoryTheory Limits Opposite Category AlgebraicTopology Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (R : PolynomialResolution A B)

/-- The differential of the affine complex from degree `-1` to degree `0`. -/
private abbrev dA1 : (affineComplex R).X (-((1 : ℕ) : ℤ)) ⟶ (affineComplex R).X (-((0 : ℕ) : ℤ)) :=
  (affineComplex R).d (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ))

/-- The differential of the affine complex from degree `-2` to degree `-1`. -/
private abbrev dA2 : (affineComplex R).X (-((2 : ℕ) : ℤ)) ⟶ (affineComplex R).X (-((1 : ℕ) : ℤ)) :=
  (affineComplex R).d (-((2 : ℕ) : ℤ)) (-((1 : ℕ) : ℤ))

private theorem dA2_del (p : R.algebra.obj (op ⦋2⦌)) : dA2 R (del R 2 p) =
    del R 1 (face R 1 0 p) - del R 1 (face R 1 1 p) + del R 1 (face R 1 2 p) := by
  refine (d_del R 1 p).trans ?_
  rw [Fin.sum_univ_three]
  simp [sub_eq_add_neg]

/-- The tautological presentation of the chart ring. -/
private def extR : Algebra.Extension.{0} A B :=
  Algebra.Extension.ofSurjective (aug R (op ⦋0⦌)) (R.surjective (op ⦋0⦌))

/-- The tautological lift. -/
private def idLift : Lift R (extR R) (RingHom.id A) (RingHom.id B) where
  hom := RingHom.id _
  aug _ := rfl
  base _ := rfl

private theorem del_sub (n : ℕ) (r s : R.algebra.obj (op ⦋n⦌)) :
    del R n (r - s) = del R n r - del R n s := by
  rw [eq_sub_iff_add_eq, ← del_add, sub_add_cancel]

private theorem del_mem_range_of_faces (q : R.algebra.obj (op ⦋1⦌))
    (h : face R 0 0 q = face R 0 1 q) :
    ∃ η, dA2 R η = del R 1 q := by
  obtain ⟨p, hp⟩ := res_exact1 R q h
  refine ⟨del R 2 p, ?_⟩
  rw [dA2_del, ← hp, del_add]
  rw [del_sub]

/-- The degeneracy from degree zero to degree one. -/
private abbrev deg0 : R.algebra.obj (op ⦋0⦌) →ₐ[A] R.algebra.obj (op ⦋1⦌) :=
  (R.algebra.σ (0 : Fin 1)).hom

private theorem face_deg0 (i : Fin 2) (r) : face R 0 i (deg0 R r) = r := by
  fin_cases i
  · have := R.algebra.δ_comp_σ_self (i := (0 : Fin 1))
    exact congrArg (fun f : R.algebra.obj (op ⦋0⦌) ⟶ R.algebra.obj (op ⦋0⦌) => f r) this
  · have := R.algebra.δ_comp_σ_succ (i := (0 : Fin 1))
    exact congrArg (fun f : R.algebra.obj (op ⦋0⦌) ⟶ R.algebra.obj (op ⦋0⦌) => f r) this

private theorem deg0_mem_range (r : R.algebra.obj (op ⦋0⦌)) : ∃ η, dA2 R η = del R 1 (deg0 R r) :=
  del_mem_range_of_faces R _ (by rw [face_deg0, face_deg0])

private theorem aug_deg0 (r : R.algebra.obj (op ⦋0⦌)) : aug R _ (deg0 R r) = aug R _ r := by
  rw [← aug_face (R := R) 0 0, face_deg0]

private theorem range_smul (b : B) {x} (h : ∃ η, dA2 R η = x) : ∃ η, dA2 R η = b • x := by
  obtain ⟨η, rfl⟩ := h
  exact ⟨b • η, map_smul (dA2 R).hom b η⟩

/-- The kernel of the comparison with the naive cotangent complex in degree `-1`. -/
private theorem nl1_ker (ω : (affineComplex R).X (-((1 : ℕ) : ℤ))) (h : nl1 (idLift R) ω = 0) :
    ∃ η, dA2 R η = ω := by
  classical
  let S : Submodule B ((affineComplex R).X (-((1 : ℕ) : ℤ))) := LinearMap.range (dA2 R).hom
  have hS : ∀ x, x ∈ S ↔ ∃ η, dA2 R η = x := fun x => Iff.rfl
  have hker : ∀ u : (extR R).ker, aug R _ u.1 = 0 := fun u => u.2
  choose q hq using fun u : (extR R).ker => res_exact0 R u.1 (hker u)
  have hq' : ∀ (u : (extR R).ker) (q' : R.algebra.obj (op ⦋1⦌)),
      face R 0 0 q' - face R 0 1 q' = u.1 → S.mkQ (del R 1 q') = S.mkQ (del R 1 (q u)) := by
    intro u q' h'
    rw [← sub_eq_zero, ← map_sub, ← del_sub]
    refine (Submodule.Quotient.mk_eq_zero S).2 ((hS _).2 (del_mem_range_of_faces R _ ?_))
    rw [map_sub, map_sub]
    have := h'.trans (hq u).symm
    linear_combination this
  let mP : Module (extR R).Ring ((affineComplex R).X (-((1 : ℕ) : ℤ)) ⧸ S) :=
    Module.compHom _ (aug R (op ⦋0⦌)).toRingHom
  have hsm : ∀ (r : (extR R).Ring) (x : (affineComplex R).X (-((1 : ℕ) : ℤ)) ⧸ S),
    r • x = (aug R (op ⦋0⦌) r) • x := fun _ _ => rfl
  have hmul : ∀ (r : R.algebra.obj (op ⦋0⦌)) (u : (extR R).ker),
      face R 0 0 (deg0 R r * q u) - face R 0 1 (deg0 R r * q u) =
        r * (show R.algebra.obj (op ⦋0⦌) from u.1) := fun r u => by
    rw [map_mul, map_mul, face_deg0, face_deg0, ← mul_sub, hq u]
  have hmul' : ∀ (r : R.algebra.obj (op ⦋0⦌)) (q : R.algebra.obj (op ⦋1⦌)),
      S.mkQ (del R 1 (deg0 R r * q)) = aug R (op ⦋0⦌) r • S.mkQ (del R 1 q) := fun r q => by
    rw [del_mul, map_add, ← map_smul, aug_deg0]
    refine add_eq_left.2 ((Submodule.Quotient.mk_eq_zero S).2 ((hS _).2 ?_))
    exact range_smul R _ (deg0_mem_range R r)
  let K : (extR R).ker →ₗ[(extR R).Ring] ((affineComplex R).X (-((1 : ℕ) : ℤ)) ⧸ S) :=
    { toFun := fun u => S.mkQ (del R 1 (q u))
      map_add' := fun u v => by
        rw [← map_add, ← del_add]
        refine (hq' (u + v) (q u + q v) ?_).symm
        rw [map_add, map_add, add_sub_add_comm]
        exact congrArg₂ (· + ·) (hq u) (hq v)
      map_smul' := fun r u => by
        have h1 := hq' (r • u) (deg0 R r * q u) (hmul r u)
        rw [← h1, RingHom.id_apply, hsm]
        exact hmul' r (q u) }
  let Kb : (extR R).ker.Cotangent →ₗ[(extR R).Ring] ((affineComplex R).X (-((1 : ℕ) : ℤ)) ⧸ S) :=
    Ideal.Cotangent.lift K (fun u v => by
      refine (K.map_smul (u : (extR R).Ring) v).trans ?_
      rw [hsm, hker u, zero_smul])
  have hKb : ∀ ω, Kb (nl1 (idLift R) ω).val = S.mkQ ω := by
    intro ω
    refine Submodule.span_induction (p := fun ω _ => Kb (nl1 (idLift R) ω).val = S.mkQ ω)
      ?_ ?_ ?_ ?_ (del_span R 1 ω)
    · rintro _ ⟨q', rfl⟩
      rw [nl1_del, Algebra.Extension.Cotangent.val_mk]
      refine (Ideal.Cotangent.lift_toCotangent K _ _).trans ?_
      exact (hq' _ q' rfl).symm
    · rw [map_zero, map_zero]; exact map_zero Kb
    · intro a b _ _ ha hb
      rw [map_add, map_add, Algebra.Extension.Cotangent.val_add, map_add, ha, hb]
    · intro b a _ ha
      rw [(nl1 (idLift R)).map_smulₛₗ, RingHom.id_apply, Algebra.Extension.Cotangent.val_smul,
        map_smul, ha, hsm, ← map_smul]
      congr 2
      exact (extR R).algebraMap_σ b
  have := hKb ω
  rw [h, Algebra.Extension.Cotangent.val_zero, map_zero] at this
  exact (hS ω).1 ((Submodule.Quotient.mk_eq_zero S).1 this.symm)

private theorem nl1_surjective (m : (extR R).Cotangent) : ∃ ω, nl1 (idLift R) ω = m := by
  obtain ⟨u, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective m
  obtain ⟨q, hq⟩ := res_exact0 R u.1 u.2
  exact ⟨del R 1 q, by rw [nl1_del]; exact mk_eq hq⟩

end

/-! ### Resolutions and Kähler differentials -/

noncomputable section

open CategoryTheory Limits Opposite Category AlgebraicTopology Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (R : PolynomialResolution A B)
variable {k T : Type} [CommRing k] [CommRing T] [Algebra k T]

private theorem exists_kd (b : A →+* k) (e : B →+* T)
    (h : ∀ a, algebraMap k T (b a) = e (algebraMap A B a)) :
    ∃ φ : (affineComplex R).X (-((0 : ℕ) : ℤ)) →ₛₗ[e] Ω[T⁄k],
      ∀ r, φ (del R 0 r) = KaehlerDifferential.D k T (e (aug R _ r)) := by
  refine exists_lift R 0 e (N := Ω[T⁄k])
    { toFun := fun r => KaehlerDifferential.D k T (e (aug R _ r))
      map_zero' := by simp
      map_add' := fun r s => by simp } ?_ ?_
  · intro r s
    simp
  · intro a
    change KaehlerDifferential.D k T (e (aug R _ (algebraMap A _ a))) = 0
    rw [AlgHom.commutes, ← h, Derivation.map_algebraMap]

/-- The map to the differentials of the target. -/
private def kd (b : A →+* k) (e : B →+* T) (h : ∀ a, algebraMap k T (b a) = e (algebraMap A B a)) :
    (affineComplex R).X (-((0 : ℕ) : ℤ)) →ₛₗ[e] Ω[T⁄k] := (exists_kd R b e h).choose

private theorem kd_del (b : A →+* k) (e : B →+* T)
    (h : ∀ a, algebraMap k T (b a) = e (algebraMap A B a)) (r) :
    kd R b e h (del R 0 r) = KaehlerDifferential.D k T (e (aug R _ r)) :=
  (exists_kd R b e h).choose_spec r

private theorem kd_dA1 (b : A →+* k) (e : B →+* T)
    (h : ∀ a, algebraMap k T (b a) = e (algebraMap A B a)) (η) : kd R b e h (dA1 R η) = 0 := by
  refine lift_unique R 1 e ((kd R b e h).comp (dA1 R).hom) 0 (fun q => ?_) η
  change kd R b e h (dA1 R (del R 1 q)) = 0
  rw [d_del1, map_sub, kd_del, kd_del, aug_face, aug_face, sub_self]

/-- The kernel of the map to differentials. -/
private theorem kd_ker (ω : (affineComplex R).X (-((0 : ℕ) : ℤ)))
    (h : kd R (RingHom.id A) (RingHom.id B) (fun _ => rfl) ω = 0) : ∃ η, dA1 R η = ω := by
  classical
  let S : Submodule B ((affineComplex R).X (-((0 : ℕ) : ℤ))) := LinearMap.range (dA1 R).hom
  have hS : ∀ x, x ∈ S ↔ ∃ η, dA1 R η = x := fun x => Iff.rfl
  choose r hr using R.surjective (op ⦋0⦌)
  have hr' : ∀ b, aug R _ (r b) = b := hr
  have wd : ∀ s b, aug R _ s = b → S.mkQ (del R 0 s) = S.mkQ (del R 0 (r b)) := by
    intro s b hs
    obtain ⟨q, hq⟩ := res_exact0 R (s - r b) (by rw [map_sub, hr', hs, sub_self])
    rw [← sub_eq_zero, ← map_sub, ← del_sub]
    refine (Submodule.Quotient.mk_eq_zero S).2 ((hS _).2 ⟨del R 1 q, ?_⟩)
    rw [d_del1, ← del_sub, hq]
  let mA : Module A ((affineComplex R).X (-((0 : ℕ) : ℤ)) ⧸ S) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B ((affineComplex R).X (-((0 : ℕ) : ℤ)) ⧸ S) := ⟨fun a b x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let D : Derivation A B ((affineComplex R).X (-((0 : ℕ) : ℤ)) ⧸ S) :=
    { toFun := fun b => S.mkQ (del R 0 (r b))
      map_add' := fun b c => by
        rw [← map_add, ← del_add]
        exact (wd _ _ (by rw [map_add, hr', hr'])).symm
      map_smul' := fun a b => by
        rw [← wd (algebraMap A _ a * r b) (a • b) (by
          rw [map_mul, hr', AlgHom.commutes, Algebra.smul_def]), del_mul, del_algebraMap,
          smul_zero, add_zero, AlgHom.commutes, map_smul]
        rfl
      map_one_eq_zero' := by
        change S.mkQ (del R 0 (r 1)) = 0
        rw [← wd 1 1 (map_one _), ← map_one (algebraMap A _), del_algebraMap, map_zero]
      leibniz' := fun b c => by
        change S.mkQ (del R 0 (r (b * c))) = b • S.mkQ (del R 0 (r c)) + c • S.mkQ (del R 0 (r b))
        rw [← wd (r b * r c) (b * c) (by rw [map_mul, hr', hr']), del_mul, map_add, map_smul,
          map_smul, hr', hr'] }
  have key : ∀ ω, D.liftKaehlerDifferential
      (kd R (RingHom.id A) (RingHom.id B) (fun _ => rfl) ω) = S.mkQ ω := by
    intro ω
    refine lift_unique R 0 (RingHom.id B) (D.liftKaehlerDifferential.comp
      (kd R (RingHom.id A) (RingHom.id B) (fun _ => rfl))) S.mkQ (fun s => ?_) ω
    change D.liftKaehlerDifferential (kd R _ _ _ (del R 0 s)) = _
    rw [kd_del, Derivation.liftKaehlerDifferential_comp_D]
    exact (wd s _ rfl).symm
  have := key ω
  rw [h, map_zero] at this
  exact (hS ω).1 ((Submodule.Quotient.mk_eq_zero S).1 this.symm)

private theorem kd_surjective (x : Ω[B⁄A]) :
    ∃ ω, kd R (RingHom.id A) (RingHom.id B) (fun _ => rfl) ω = x := by
  have hx : x ∈ Submodule.span B (Set.range (KaehlerDifferential.D A B)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction (p := fun x _ => ∃ ω, kd R (RingHom.id A) (RingHom.id B)
    (fun _ => rfl) ω = x) ?_ ⟨0, map_zero _⟩ ?_ ?_ hx
  · rintro _ ⟨b, rfl⟩
    obtain ⟨s, hs⟩ := R.surjective (op ⦋0⦌) b
    refine ⟨del R 0 s, ?_⟩
    rw [kd_del]
    exact congrArg _ hs
  · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
  · rintro c _ _ ⟨a, rfl⟩; exact ⟨c • a, LinearMap.map_smulₛₗ _ _ _⟩

/-- The two degree-zero comparisons agree. -/
private theorem toKaehler_nl0 {E : Algebra.Extension.{0} k T} {b : A →+* k} {e : B →+* T}
    (l : Lift R E b e) (h : ∀ a, algebraMap k T (b a) = e (algebraMap A B a)) (ω) :
    E.toKaehler (nl0 l ω) = kd R b e h ω := by
  refine lift_unique R 0 e (E.toKaehler.comp (nl0 l)) (kd R b e h) (fun r => ?_) ω
  change E.toKaehler (nl0 l (del R 0 r)) = _
  rw [nl0_del, kd_del, Algebra.Extension.toKaehler, KaehlerDifferential.mapBaseChange_tmul,
    KaehlerDifferential.map_D, l.aug, one_smul]

end

/-! ### Stalks of the cotangent complex on a chart -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory

private theorem exists_Lift {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (R : PolynomialResolution A B) {k T : Type} [CommRing k] [CommRing T] [Algebra k T]
    (E : Algebra.Extension.{0} k T) (b : A →+* k) (e : B →+* T)
    (h : ∀ a, algebraMap k T (b a) = e (algebraMap A B a)) : Nonempty (Lift R E b e) := by
  obtain ⟨σ, ⟨φ⟩⟩ := R.polynomial (op ⦋0⦌)
  let p : σ → E.Ring := fun s => E.σ (e (aug R _ (φ (MvPolynomial.X s))))
  let g : MvPolynomial σ A →+* E.Ring := MvPolynomial.eval₂Hom ((algebraMap k E.Ring).comp b) p
  have hg : (algebraMap E.Ring T).comp g = (e.comp (aug R (op ⦋0⦌)).toRingHom).comp
      (φ : MvPolynomial σ A →+* R.algebra.obj (op ⦋0⦌)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun s => ?_)
    · have h1 : g (MvPolynomial.C a) = algebraMap k E.Ring (b a) := by simp [g]
      have h2 : φ (MvPolynomial.C a) = algebraMap A _ a := φ.commutes a
      change algebraMap E.Ring T (g (MvPolynomial.C a)) = e (aug R _ (φ (MvPolynomial.C a)))
      rw [h1, h2, AlgHom.commutes, ← h, IsScalarTower.algebraMap_apply k E.Ring T]
    · have h1 : g (MvPolynomial.X s) = p s := by simp [g]
      change algebraMap E.Ring T (g (MvPolynomial.X s)) = _
      rw [h1]
      exact E.algebraMap_σ _
  refine ⟨⟨g.comp (φ.symm : R.algebra.obj (op ⦋0⦌) →+* MvPolynomial σ A), fun r => ?_, fun a => ?_⟩⟩
  · have := congr($hg (φ.symm r))
    refine this.trans ?_
    change e (aug R _ (φ (φ.symm r))) = _
    rw [AlgEquiv.apply_symm_apply]
  · change g (φ.symm (algebraMap A _ a)) = _
    rw [AlgEquiv.commutes]
    simp [g, MvPolynomial.algebraMap_eq]

variable {X Y : Scheme.{0}} {f : X ⟶ Y} (C : CotangentNormalization f)

/-- The complex attached to a chart. -/
private abbrev LamC (a : AffineChart f) := affineComplex (C.resolution a)

/-- A chart with a smaller source. -/
private def shrink (a : AffineChart f) (U : X.Opens) (hU : IsAffineOpen U) (h : U ≤ a.source) :
    AffineChart f := ⟨U, a.target, hU, a.target_affine, h.trans a.over⟩

/-- Germs of sections of the affine complex. -/
private def gm (a : AffineChart f) (x : X) (hx : x ∈ a.source) (n : ℤ) :
    (LamC C a).X n →+ ((SC x).obj C.complex).X n :=
  (germ x (C.complex.X n) a.source hx).comp ((C.comparison a).f n).hom.toAddMonoidHom

private theorem gm_smul (a : AffineChart f) (x : X) (hx : x ∈ a.source) (n : ℤ) (r : a.ring)
    (ω : (LamC C a).X n) :
    gm C a x hx n (r • ω) = X.presheaf.germ a.source x hx r • gm C a x hx n ω := by
  refine (congrArg (germ x (C.complex.X n) a.source hx)
    (map_smul ((C.comparison a).f n).hom r ω)).trans ?_
  exact Scheme.Modules.germ_smul (C.complex.X n) x a.source hx r _

private theorem gm_d (a : AffineChart f) (x : X) (hx : x ∈ a.source) (n m : ℤ)
    (ω : (LamC C a).X n) :
    ((SC x).obj C.complex).d n m (gm C a x hx n ω) = gm C a x hx m ((LamC C a).d n m ω) := by
  refine (germ_map x (C.complex.d n m) a.source hx _).trans ?_
  refine congrArg (germ x (C.complex.X m) a.source hx) ?_
  exact congr($((C.comparison a).comm n m) ω)

/-- Restriction of a chart, as a map of complexes. -/
private abbrev refin (a b : AffineChart f) (hU : b.source ≤ a.source) (hV : b.target ≤ a.target)
    (n : ℤ) :
    (LamC C a).X n → (LamC C b).X n := (C.refinement a b hU hV).cotangentMap.f n

private theorem cmp_refin (a b : AffineChart f) (hU : b.source ≤ a.source)
    (hV : b.target ≤ a.target)
    (n : ℤ) (ω : (LamC C a).X n) :
    (C.comparison b).f n (refin C a b hU hV n ω) =
      (C.complex.X n).presheaf.map (homOfLE hU).op ((C.comparison a).f n ω) := by
  have := congr($(HomologicalComplex.congr_hom (C.naturality a b hU hV) n) ω)
  exact this.symm

private theorem gm_refin (a b : AffineChart f) (hU : b.source ≤ a.source) (hV : b.target ≤ a.target)
    (x : X) (hx : x ∈ b.source) (n : ℤ) (ω : (LamC C a).X n) :
    gm C b x hx n (refin C a b hU hV n ω) = gm C a x (hU hx) n ω := by
  refine (congrArg (germ x (C.complex.X n) b.source hx) (cmp_refin C a b hU hV n ω)).trans ?_
  exact TopCat.Presheaf.germ_res_apply (C.complex.X n).presheaf (homOfLE hU) x hx _

private theorem refin_d (a b : AffineChart f) (hU : b.source ≤ a.source) (hV : b.target ≤ a.target)
    (n m : ℤ) (ω : (LamC C a).X n) :
    (LamC C b).d n m (refin C a b hU hV n ω) = refin C a b hU hV m ((LamC C a).d n m ω) :=
  congr($((C.refinement a b hU hV).cotangentMap.comm n m) ω)

/-- Sections with the same germ agree on a smaller affine neighbourhood. -/
private theorem exists_affine_eq (M : X.Modules) {x : X} {V V' : X.Opens} (hx : x ∈ V)
    (hx' : x ∈ V')
    (s : Γ(M, V)) (s' : Γ(M, V')) (h : germ x M V hx s = germ x M V' hx' s') :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∃ (h1 : U ≤ V) (h2 : U ≤ V'),
      M.presheaf.map (homOfLE h1).op s = M.presheaf.map (homOfLE h2).op s' := by
  obtain ⟨W, hW, i, j, e⟩ := M.presheaf.germ_eq x hx hx' s s' h
  obtain ⟨U, hU, hxU, h1⟩ := exists_isAffineOpen_mem_and_subset hW
  have hUW : U ≤ W := h1
  refine ⟨U, hU, hxU, hUW.trans i.le, hUW.trans j.le, ?_⟩
  have := congrArg (M.presheaf.map (homOfLE hUW).op) e
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp] at this
  exact this

/-- Boundaries in the stalk come from boundaries on a smaller chart. -/
private theorem chart_boundary (a : AffineChart f) (x : X) (hx : x ∈ a.source) (n m p : ℤ)
    (hn : m + 1 = n) (hp : n + 1 = p) (ω : (LamC C a).X n) (hω : (LamC C a).d n p ω = 0)
    (g : ((SC x).obj C.complex).X m) (hg : ((SC x).obj C.complex).d m n g = gm C a x hx n ω) :
    ∃ (U : X.Opens) (hU : IsAffineOpen U) (h : U ≤ a.source), x ∈ U ∧
      ∃ η, (LamC C (shrink a U hU h)).d m n η = refin C a (shrink a U hU h) h le_rfl n ω := by
  obtain ⟨V, hV, y, rfl⟩ := (C.complex.X m).presheaf.exists_germ_eq g
  have h1 : germ x (C.complex.X n) V hV ((C.complex.d m n).app V y) =
      germ x (C.complex.X n) a.source hx ((C.comparison a).f n ω) := by
    rw [← germ_map]; exact hg
  obtain ⟨U, hU, hxU, i, j, e⟩ := exists_affine_eq _ hV hx _ _ h1
  refine ⟨U, hU, j, hxU, ?_⟩
  let b := shrink a U hU j
  have hq : QuasiIso (C.comparison b) := C.comparison_quasiIso b
  have hq' : IsIso (HomologicalComplex.homologyMap (C.comparison b) n) := inferInstance
  refine cx_lift_boundary (C.comparison b) (i := m) (j := n) (k := p) (by simp; lia) (by simp; lia)
    (refin C a b j le_rfl n ω) ?_ ((C.complex.X m).presheaf.map (homOfLE i).op y) ?_
  · refine (refin_d C a b j le_rfl n p ω).trans ?_
    exact (congrArg (refin C a b j le_rfl p) hω).trans
      (map_zero ((C.refinement a b j le_rfl).cotangentMap.f p).hom)
  · refine Eq.trans ?_ (cmp_refin C a b j le_rfl n ω).symm
    refine Eq.trans ?_ e
    exact congr($((C.complex.d m n).mapPresheaf.naturality (homOfLE i).op) y)

/-- Cycles in the stalk come from cycles on a smaller chart, up to boundaries. -/
private theorem chart_cycle (a : AffineChart f) (x : X) (hx : x ∈ a.source) (n m p : ℤ)
    (hn : m + 1 = n) (hp : n + 1 = p) (z : ((SC x).obj C.complex).X n)
    (hz : ((SC x).obj C.complex).d n p z = 0) :
    ∃ (U : X.Opens) (hU : IsAffineOpen U) (h : U ≤ a.source) (hxU : x ∈ U)
      (ω : (LamC C (shrink a U hU h)).X n), (LamC C (shrink a U hU h)).d n p ω = 0 ∧
        ∃ g, ((SC x).obj C.complex).d m n g = z - gm C (shrink a U hU h) x hxU n ω := by
  obtain ⟨V, hV, s, rfl⟩ := (C.complex.X n).presheaf.exists_germ_eq z
  have h1 : germ x (C.complex.X p) V hV ((C.complex.d n p).app V s) =
      germ x (C.complex.X p) a.source hx 0 := by
    rw [← germ_map, map_zero]; exact hz
  obtain ⟨U, hU, hxU, i, j, e⟩ := exists_affine_eq _ hV hx _ _ h1
  refine ⟨U, hU, j, hxU, ?_⟩
  let b := shrink a U hU j
  have hq : QuasiIso (C.comparison b) := C.comparison_quasiIso b
  have hq' : IsIso (HomologicalComplex.homologyMap (C.comparison b) n) := inferInstance
  obtain ⟨ω, hω, y, hy⟩ := cx_lift_cycle (C.comparison b) (i := m) (j := n) (k := p)
    (by simp; lia) (by simp; lia) ((C.complex.X n).presheaf.map (homOfLE i).op s) (by
      refine Eq.trans ?_ (e.trans (map_zero _))
      exact congr($((C.complex.d n p).mapPresheaf.naturality (homOfLE i).op) s))
  refine ⟨ω, hω, germ x (C.complex.X m) U hxU y, ?_⟩
  refine (germ_map x (C.complex.d m n) U hxU y).trans ?_
  refine (congrArg (germ x (C.complex.X n) U hxU) hy).trans ?_
  refine (map_sub (germ x (C.complex.X n) U hxU) _ _).trans ?_
  congr 1
  exact TopCat.Presheaf.germ_res_apply (C.complex.X n).presheaf (homOfLE i) x hxU s

end

/-! ### Base change of modules along a ring map -/

noncomputable section

open scoped TensorProduct

variable {B T : Type} [CommRing B] [CommRing T] (e : B →+* T)

/-- Extension of scalars along a ring map. -/
private def BT (M : Type) [AddCommGroup M] [Module B M] : Type :=
  @TensorProduct B _ T M _ _ e.toAlgebra.toModule _

variable (M : Type) [AddCommGroup M] [Module B M]

private instance instAddCommGroupBT : AddCommGroup (BT e M) :=
  @TensorProduct.addCommGroup B _ T M _ _ e.toAlgebra.toModule _

private instance instModuleBT : Module T (BT e M) :=
  @TensorProduct.leftModule B T _ _ T M _ _ _ e.toAlgebra.toModule _
    (@Algebra.to_smulCommClass B T _ _ e.toAlgebra)

variable {M}

/-- The canonical semilinear map. -/
private def inc : M →ₛₗ[e] BT e M :=
  letI := e.toAlgebra
  { toFun := fun m => (1 : T) ⊗ₜ[B] m
    map_add' := fun a b => TensorProduct.tmul_add _ _ _
    map_smul' := fun b m => by
      change (1 : T) ⊗ₜ[B] (b • m) = e b • ((1 : T) ⊗ₜ[B] m)
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        Algebra.smul_def, smul_eq_mul]
      rfl }

private theorem BT_induction {p : BT e M → Prop} (h1 : ∀ (t : T) (m : M), p (t • inc e m))
    (h2 : ∀ a b, p a → p b → p (a + b)) (y : BT e M) : p y := by
  let _ := e.toAlgebra
  refine TensorProduct.inductionOn (motive := p) y (fun t m => ?_) h2
  have : (t ⊗ₜ[B] m : T ⊗[B] M) = t • ((1 : T) ⊗ₜ[B] m) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [this]
  exact h1 t m

private theorem BT_ext {N : Type} [AddCommGroup N] [Module T N] {f g : BT e M →ₗ[T] N}
    (h : ∀ m, f (inc e m) = g (inc e m)) : f = g := by
  ext y
  refine BT_induction e (p := fun y => f y = g y) (fun t m => ?_) (fun a b ha hb => ?_) y
  · rw [map_smul, map_smul, h]
  · rw [map_add, map_add, ha, hb]

private theorem exists_BT_lift {N : Type} [AddCommGroup N] [Module T N] (φ : M →ₛₗ[e] N) :
    ∃ f : BT e M →ₗ[T] N, ∀ m, f (inc e m) = φ m := by
  let _ := e.toAlgebra
  let mN : Module B N := Module.compHom N e
  have : IsScalarTower B T N := ⟨fun b t n => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let φ' : M →ₗ[B] N :=
    { toFun := φ, map_add' := map_add φ, map_smul' := fun b m => φ.map_smulₛₗ b m }
  refine ⟨φ'.liftBaseChange T, fun m => ?_⟩
  change φ'.liftBaseChange T ((1 : T) ⊗ₜ[B] m) = φ m
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  rfl

/-- The linear extension of a semilinear map. -/
private def btLift {N : Type} [AddCommGroup N] [Module T N] (φ : M →ₛₗ[e] N) : BT e M →ₗ[T] N :=
  (exists_BT_lift e φ).choose

@[simp] private theorem btLift_inc {N : Type} [AddCommGroup N] [Module T N] (φ : M →ₛₗ[e] N)
    (m : M) :
    btLift e φ (inc e m) = φ m := (exists_BT_lift e φ).choose_spec m

/-- The localization condition for a ring map. -/
private structure IsLocAt (S : Submonoid B) : Prop where
  unit : ∀ s ∈ S, IsUnit (e s)
  surj : ∀ t : T, ∃ s ∈ S, ∃ b, e s * t = e b

private theorem isLocAt_of (S : Submonoid B) (h : letI := e.toAlgebra; IsLocalization S T) :
    IsLocAt e S := by
  let _ := e.toAlgebra
  refine ⟨fun s hs => IsLocalization.map_units T ⟨s, hs⟩, fun t => ?_⟩
  obtain ⟨⟨b, s⟩, h⟩ := IsLocalization.surj S t
  exact ⟨s, s.2, b, by rw [mul_comm]; exact h⟩

variable {e} {S : Submonoid B}

private theorem BT_surj (hS : IsLocAt e S) (y : BT e M) : ∃ s ∈ S, ∃ m, e s • y = inc e m := by
  refine BT_induction e (p := fun y => ∃ s ∈ S, ∃ m, e s • y = inc e m) ?_ ?_ y
  · intro t m
    obtain ⟨s, hs, b, hb⟩ := hS.surj t
    exact ⟨s, hs, b • m, by rw [smul_smul, hb, (inc e).map_smulₛₗ]⟩
  · rintro a b ⟨s, hs, m, h⟩ ⟨s', hs', m', h'⟩
    refine ⟨s * s', S.mul_mem hs hs', s' • m + s • m', ?_⟩
    rw [map_add, (inc e).map_smulₛₗ, (inc e).map_smulₛₗ, ← h, ← h', smul_add, map_mul, smul_smul,
      smul_smul, mul_comm (e s') (e s)]

private theorem inc_eq_zero (h : letI := e.toAlgebra; IsLocalization S T) (m : M)
    (hm : inc e m = 0) :
    ∃ s ∈ S, s • m = 0 := by
  let _ := e.toAlgebra
  have : IsLocalizedModule S (TensorProduct.mk B T M 1) := inferInstance
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff S (TensorProduct.mk B T M 1)).1 hm
  exact ⟨s, s.2, hs⟩

private theorem unit_smul_eq_zero (hS : IsLocAt e S) {s : B} (hs : s ∈ S) {N : Type}
    [AddCommGroup N]
    [Module T N] {y : N} (h : e s • y = 0) : y = 0 :=
  (hS.unit s hs).smul_eq_zero.1 h

end

/-! ### First cotangent homology under localization -/

noncomputable section

open _root_.Algebra

variable {k S T : Type} [CommRing k] [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
  [Algebra S T] [IsScalarTower k S T]

/-- The presentation by the polynomial ring on all elements maps to any presentation. -/
private def selfHom (Q : Extension.{0} k S) : (Generators.self k S).toExtension.Hom Q where
  toRingHom := (MvPolynomial.aeval Q.σ).toRingHom
  toRingHom_algebraMap := (MvPolynomial.aeval Q.σ).commutes
  algebraMap_toRingHom := by
    have : (algebraMap Q.Ring S).comp (MvPolynomial.aeval (R := k) Q.σ).toRingHom =
        (MvPolynomial.aeval (R := k) (Generators.self k S).val).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · change algebraMap Q.Ring S (MvPolynomial.aeval (R := k) Q.σ (MvPolynomial.C a)) =
          MvPolynomial.aeval (R := k) (Generators.self k S).val (MvPolynomial.C a)
        rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
      · change algebraMap Q.Ring S (MvPolynomial.aeval (R := k) Q.σ (MvPolynomial.X i)) =
          MvPolynomial.aeval (R := k) (Generators.self k S).val (MvPolynomial.X i)
        rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, Q.algebraMap_σ]
        rfl
    intro x
    exact (DFunLike.congr_fun this x).trans ((Generators.self k S).algebraMap_apply x).symm

private theorem h1_torsion (M : Submonoid S) [IsLocalization M T] (P : Extension.{0} k S)
    (E : Extension.{0} k T) (φ : P.Hom E) (g : P.Hom (Generators.self k S).toExtension)
    (h : E.Hom (Generators.self k T).toExtension) (c : P.H1Cotangent)
    (hc : Extension.H1Cotangent.map φ c = 0) : ∃ s ∈ M, s • c = 0 := by
  let c1 := Extension.H1Cotangent.map g c
  have h1 : Algebra.H1Cotangent.map k k S T c1 = 0 := by
    have e : Algebra.H1Cotangent.map k k S T c1 =
        Extension.H1Cotangent.map (h.comp φ) c := by
      change Extension.H1Cotangent.map _ (Extension.H1Cotangent.map g c) = _
      rw [← Extension.H1Cotangent.map_comp_apply]
      exact congr($(Extension.H1Cotangent.map_eq _ _) c)
    rw [e, Extension.H1Cotangent.map_comp_apply, hc, map_zero]
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff M (Algebra.H1Cotangent.map k k S T)).1 h1
  refine ⟨s, s.2, ?_⟩
  apply (Extension.H1Cotangent.equiv g (selfHom P)).injective
  rw [map_zero, map_smul]
  exact hs

private theorem h1_surj (M : Submonoid S) [IsLocalization M T] (P : Extension.{0} k S)
    (E : Extension.{0} k T) (φ : P.Hom E)
    (h : E.Hom (Generators.self k T).toExtension) (c : E.H1Cotangent) :
    ∃ (c' : P.H1Cotangent) (s : S), s ∈ M ∧ Extension.H1Cotangent.map φ c' = s • c := by
  obtain ⟨⟨c1, s⟩, hs⟩ := IsLocalizedModule.surj M (Algebra.H1Cotangent.map k k S T)
    (Extension.H1Cotangent.map h c)
  refine ⟨Extension.H1Cotangent.map (selfHom P) c1, s, s.2, ?_⟩
  have e1 : Extension.H1Cotangent.map (selfHom E) (Extension.H1Cotangent.map h c) = c :=
    (Extension.H1Cotangent.equiv h (selfHom E)).symm_apply_apply c
  have e2 : (s : S) • c = Extension.H1Cotangent.map (selfHom E)
      (Algebra.H1Cotangent.map k k S T c1) := by
    dsimp only at hs
    rw [← hs]
    conv_lhs => rw [← e1]
    exact ((Extension.H1Cotangent.map (selfHom E)).map_smul_of_tower (s : S) _).symm
  rw [e2]
  change _ = Extension.H1Cotangent.map _ (Extension.H1Cotangent.map _ c1)
  rw [← Extension.H1Cotangent.map_comp_apply, ← Extension.H1Cotangent.map_comp_apply]
  exact congr($(Extension.H1Cotangent.map_eq _ _) c1)

end

/-! ### Resolutions under localization -/

noncomputable section

open CategoryTheory Limits Opposite Category AlgebraicTopology Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (R : PolynomialResolution A B)

/-- The derivation-based inverse on cotangent spaces. -/
private theorem nl0_injective (ω : (affineComplex R).X (-((0 : ℕ) : ℤ)))
    (h : nl0 (idLift R) ω = 0) :
    ω = 0 := by
  let mP : Module (extR R).Ring ((affineComplex R).X (-((0 : ℕ) : ℤ))) :=
    Module.compHom _ (aug R (op ⦋0⦌)).toRingHom
  let mA : Module A ((affineComplex R).X (-((0 : ℕ) : ℤ))) := Module.compHom _ (algebraMap A B)
  have hAB : IsScalarTower A B ((affineComplex R).X (-((0 : ℕ) : ℤ))) := ⟨fun a b x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  have : IsScalarTower A (extR R).Ring ((affineComplex R).X (-((0 : ℕ) : ℤ))) := ⟨fun a r x => by
    have h1 : ∀ r' : R.algebra.obj (op ⦋0⦌), aug R (op ⦋0⦌) (a • r') • x =
        a • (aug R (op ⦋0⦌) r' • x) := fun r' => by rw [map_smul, smul_assoc]
    exact h1 r⟩
  have hB : IsScalarTower (extR R).Ring B ((affineComplex R).X (-((0 : ℕ) : ℤ))) :=
    ⟨fun r b x => by
      rw [Algebra.smul_def, mul_smul]; rfl⟩
  let D : Derivation A (extR R).Ring ((affineComplex R).X (-((0 : ℕ) : ℤ))) :=
    { toFun := fun r => del R 0 r
      map_add' := del_add R 0
      map_smul' := fun a r => by
        have := del_mul R 0 (algebraMap A _ a) r
        rw [del_algebraMap, smul_zero, add_zero, AlgHom.commutes] at this
        rw [RingHom.id_apply, ← algebraMap_smul B a (del R 0 r), ← this]
        congr 1
        exact Algebra.smul_def a r
      map_one_eq_zero' := by
        have := del_algebraMap R 0 1
        rwa [map_one] at this
      leibniz' := del_mul R 0 }
  let g : (extR R).CotangentSpace →ₗ[B] (affineComplex R).X (-((0 : ℕ) : ℤ)) :=
    D.liftKaehlerDifferential.liftBaseChange B
  have hg : g (nl0 (idLift R) ω) = ω := by
    refine lift_unique R 0 (RingHom.id B) (g.comp (nl0 (idLift R))) LinearMap.id (fun r => ?_) ω
    change g (nl0 (idLift R) (del R 0 r)) = del R 0 r
    rw [nl0_del]
    have h1 : ∀ x : Ω[(extR R).Ring⁄A], g ((1 : B) ⊗ₜ[(extR R).Ring] x) =
        D.liftKaehlerDifferential x := fun x => by
      simp only [g, LinearMap.liftBaseChange_tmul, one_smul]
    rw [h1]
    exact D.liftKaehlerDifferential_comp_D r
  rw [← hg, h, map_zero]

variable {k T : Type} [CommRing k] [CommRing T] [Algebra k T]

private theorem nl1_dA2 {E : Algebra.Extension.{0} k T} {b : A →+* k} {e : B →+* T}
    (l : Lift R E b e)
    (η) : nl1 l (dA2 R η) = 0 := by
  refine lift_unique R 2 e ((nl1 l).comp (dA2 R).hom) 0 (fun p => ?_) η
  change nl1 l (dA2 R (del R 2 p)) = 0
  rw [dA2_del, map_add, map_sub, nl1_del, nl1_del, nl1_del,
    ← map_sub (Algebra.Extension.Cotangent.mk (P := E)),
    ← map_add (Algebra.Extension.Cotangent.mk (P := E)),
    ← map_zero (Algebra.Extension.Cotangent.mk (P := E))]
  refine mk_eq ?_
  have h1 : face R 0 0 (face R 1 1 p) = face R 0 0 (face R 1 0 p) := by
    have := R.algebra.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl
    exact congrArg (fun f : R.algebra.obj (op ⦋2⦌) ⟶ R.algebra.obj (op ⦋0⦌) => f p) this
  have h2 : face R 0 0 (face R 1 2 p) = face R 0 1 (face R 1 0 p) := by
    have := R.algebra.δ_comp_δ (n := 0) (i := 0) (j := 1) (by simp)
    exact congrArg (fun f : R.algebra.obj (op ⦋2⦌) ⟶ R.algebra.obj (op ⦋0⦌) => f p) this
  have h3 : face R 0 1 (face R 1 2 p) = face R 0 1 (face R 1 1 p) := by
    have := R.algebra.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl
    exact congrArg (fun f : R.algebra.obj (op ⦋2⦌) ⟶ R.algebra.obj (op ⦋0⦌) => f p) this
  simp only [AddSubgroupClass.coe_sub, Submodule.coe_add, h1, h2, h3, ZeroMemClass.coe_zero]
  ring

/-- The hom of presentations attached to a lift, for a map of charts with the same base. -/
private def liftHom {T : Type} [CommRing T] [Algebra A T] [Algebra B T]
    {E : Algebra.Extension.{0} A T}
    (l : Lift R E (RingHom.id A) (algebraMap B T)) : (extR R).Hom E where
  toRingHom := l.hom
  toRingHom_algebraMap a := l.base a
  algebraMap_toRingHom r := l.aug r

private theorem map_nl1 {T : Type} [CommRing T] [Algebra A T] [Algebra B T]
    {E : Algebra.Extension.{0} A T} (l : Lift R E (RingHom.id A) (algebraMap B T)) (ω) :
    Algebra.Extension.Cotangent.map (liftHom R l) (nl1 (idLift R) ω) = nl1 l ω := by
  let g : (extR R).Cotangent →ₛₗ[algebraMap B T] E.Cotangent :=
    { toFun := Algebra.Extension.Cotangent.map (liftHom R l)
      map_add' := map_add _
      map_smul' := fun b x => by
        rw [map_smul, algebraMap_smul] }
  refine lift_unique R 1 (algebraMap B T) (g.comp (nl1 (idLift R))) (nl1 l) (fun q => ?_) ω
  change Algebra.Extension.Cotangent.map (liftHom R l) (nl1 (idLift R) (del R 1 q)) = _
  rw [nl1_del, nl1_del, Algebra.Extension.Cotangent.map_mk]
  exact mk_eq (map_sub l.hom _ _)

/-- A lift from the presentation to the polynomial presentation of the chart ring. -/
private theorem exists_hom_self :
    Nonempty ((extR R).Hom (Algebra.Generators.self A B).toExtension) := by
  obtain ⟨σ, ⟨φ⟩⟩ := R.polynomial (op ⦋0⦌)
  let Q := (Algebra.Generators.self A B).toExtension
  let p : σ → Q.Ring := fun s => Q.σ (aug R _ (φ (MvPolynomial.X s)))
  let g : MvPolynomial σ A →ₐ[A] Q.Ring := MvPolynomial.aeval p
  have hg : (algebraMap Q.Ring B).comp g.toRingHom = (aug R (op ⦋0⦌)).toRingHom.comp
      (φ : MvPolynomial σ A →+* R.algebra.obj (op ⦋0⦌)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun s => ?_)
    · have h1 : g (MvPolynomial.C a) = algebraMap A Q.Ring a := MvPolynomial.aeval_C p a
      have h2 : φ (MvPolynomial.C a) = algebraMap A _ a := φ.commutes a
      change algebraMap Q.Ring B (g (MvPolynomial.C a)) = aug R _ (φ (MvPolynomial.C a))
      rw [h1, h2, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    · change algebraMap Q.Ring B (g (MvPolynomial.X s)) = aug R _ (φ (MvPolynomial.X s))
      rw [show g (MvPolynomial.X s) = p s from MvPolynomial.aeval_X p s]
      exact Q.algebraMap_σ _
  refine ⟨⟨(g.comp φ.symm.toAlgHom).toRingHom, fun a => (g.comp φ.symm.toAlgHom).commutes a,
    fun r => ?_⟩⟩
  have h1 : ∀ r' : R.algebra.obj (op ⦋0⦌), aug R (op ⦋0⦌) (φ (φ.symm r')) = aug R (op ⦋0⦌) r' :=
    fun r' => by rw [AlgEquiv.apply_symm_apply]
  exact (congr($hg (φ.symm r))).trans (h1 r)

section loc
variable {T : Type} [CommRing T] [Algebra A T] [Algebra B T] [IsScalarTower A B T]
  (S : Submonoid B) [IsLocalization S T]

private theorem tor0 (ω : (affineComplex R).X (-((0 : ℕ) : ℤ)))
    (h : kd R (RingHom.id A) (algebraMap B T)
      (fun a => IsScalarTower.algebraMap_apply A B T a) ω = 0) :
    ∃ s ∈ S, ∃ η, dA1 R η = s • ω := by
  have e : ∀ ω, KaehlerDifferential.map A A B T (kd R (RingHom.id A) (RingHom.id B)
      (fun _ => rfl) ω) = kd R (RingHom.id A) (algebraMap B T)
      (fun a => IsScalarTower.algebraMap_apply A B T a) ω := by
    intro ω
    let g : Ω[B⁄A] →ₛₗ[algebraMap B T] Ω[T⁄A] :=
      { toFun := KaehlerDifferential.map A A B T
        map_add' := map_add _
        map_smul' := fun b x => by rw [map_smul, algebraMap_smul] }
    refine lift_unique R 0 (algebraMap B T) (g.comp (kd R (RingHom.id A) (RingHom.id B)
      (fun _ => rfl))) (kd R (RingHom.id A) (algebraMap B T) _) (fun r => ?_) ω
    change KaehlerDifferential.map A A B T (kd R _ _ _ (del R 0 r)) = _
    rw [kd_del, kd_del, KaehlerDifferential.map_D]
    rfl
  rw [← e] at h
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff S (KaehlerDifferential.map A A B T)).1 h
  exact ⟨s, s.2, kd_ker R _ ((LinearMap.map_smulₛₗ _ _ _).trans hs)⟩

private theorem sur0 (y : Ω[T⁄A]) : ∃ s ∈ S, ∃ ω, kd R (RingHom.id A) (algebraMap B T)
    (fun a => IsScalarTower.algebraMap_apply A B T a) ω = algebraMap B T s • y := by
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj S (KaehlerDifferential.map A A B T) y
  obtain ⟨ω, rfl⟩ := kd_surjective R x
  refine ⟨s, s.2, ω, ?_⟩
  rw [algebraMap_smul]
  refine Eq.trans ?_ hs.symm
  let g : Ω[B⁄A] →ₛₗ[algebraMap B T] Ω[T⁄A] :=
    { toFun := KaehlerDifferential.map A A B T
      map_add' := map_add _
      map_smul' := fun b x => by rw [map_smul, algebraMap_smul] }
  refine lift_unique R 0 (algebraMap B T) (kd R (RingHom.id A) (algebraMap B T) _)
    (g.comp (kd R (RingHom.id A) (RingHom.id B) (fun _ => rfl))) (fun r => ?_) ω
  change _ = KaehlerDifferential.map A A B T (kd R _ _ _ (del R 0 r))
  rw [kd_del, kd_del, KaehlerDifferential.map_D]
  rfl

variable {E : Algebra.Extension.{0} A T} (l : Lift R E (RingHom.id A) (algebraMap B T))
  (hE : E.Hom (Algebra.Generators.self A T).toExtension)
include hE

private theorem tor1 (ω : (affineComplex R).X (-((1 : ℕ) : ℤ))) (hω : dA1 R ω = 0)
    (h : nl1 l ω = 0) :
    ∃ s ∈ S, ∃ η, dA2 R η = s • ω := by
  obtain ⟨g⟩ := exists_hom_self R
  let c : (extR R).H1Cotangent := ⟨nl1 (idLift R) ω, by
    change (extR R).cotangentComplex _ = 0
    rw [nl_comm]
    exact (congrArg (nl0 (idLift R)) hω).trans (map_zero _)⟩
  obtain ⟨s, hs, hc⟩ := h1_torsion S (extR R) E (liftHom R l) g hE c (by
    ext1
    rw [Algebra.Extension.H1Cotangent.map_apply_coe]
    exact (map_nl1 R l ω).trans h)
  refine ⟨s, hs, nl1_ker R _ ?_⟩
  exact (LinearMap.map_smulₛₗ _ _ _).trans (congrArg Subtype.val hc)

private theorem sur1 (c : E.Cotangent) (hc : E.cotangentComplex c = 0) :
    ∃ s ∈ S, ∃ ω, dA1 R ω = 0 ∧ nl1 l ω = algebraMap B T s • c := by
  obtain ⟨c', s, hs, h⟩ := h1_surj S (extR R) E (liftHom R l) hE ⟨c, hc⟩
  obtain ⟨ω, hω⟩ := nl1_surjective R c'.1
  refine ⟨s, hs, ω, ?_, ?_⟩
  · refine nl0_injective R _ ((nl_comm (idLift R) ω).symm.trans ?_)
    rw [hω]
    exact c'.2
  · rw [← map_nl1 R l, hω, algebraMap_smul]
    exact (Algebra.Extension.H1Cotangent.map_apply_coe (liftHom R l) c').symm.trans
      (congrArg Subtype.val h)

end loc

end

/-! ### The localized resolution and a naive cotangent complex -/

noncomputable section

open CategoryTheory Limits Opposite Category AlgebraicTopology Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (R : PolynomialResolution A B)
  {T : Type} [CommRing T] (e : B →+* T)

/-- Extension of scalars on linear maps. -/
private def btMap {M M' : Type} [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B M']
    (g : M →ₗ[B] M') : BT e M →ₗ[T] BT e M' := btLift e ((inc e).comp g)

@[simp] private theorem btMap_inc {M M' : Type} [AddCommGroup M] [Module B M] [AddCommGroup M']
    [Module B M'] (g : M →ₗ[B] M') (m : M) : btMap e g (inc e m) = inc e (g m) :=
  btLift_inc e _ m

/-- Terms of the affine complex. -/
private abbrev Lam (n : ℕ) : Type := (affineComplex R).X (-(n : ℤ))

/-- The base-changed differentials. -/
private abbrev bd1 : BT e (Lam R 1) →ₗ[T] BT e (Lam R 0) := btMap e (dA1 R).hom
private abbrev bd2 : BT e (Lam R 2) →ₗ[T] BT e (Lam R 1) := btMap e (dA2 R).hom

variable {R e}
variable [Algebra A T] (hc : ∀ a, algebraMap A T a = e (algebraMap A B a))
  {S : Submonoid B} (hS : @IsLocalization B _ S T _ e.toAlgebra)
include hc hS

private theorem btor0 (k : BT e (Lam R 0)) (h : btLift e (kd R (RingHom.id A) e hc) k = 0) :
    ∃ k', bd1 R e k' = k := by
  let _ := e.toAlgebra
  have : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq hc
  have hl := isLocAt_of e S hS
  obtain ⟨s, hs, m, hm⟩ := BT_surj hl k
  have h1 : kd R (RingHom.id A) e hc m = 0 := by
    rw [← btLift_inc e, ← hm, map_smul, h, smul_zero]
  obtain ⟨s', hs', η, hη⟩ := tor0 R S m h1
  obtain ⟨u, hu⟩ := hl.unit _ (S.mul_mem hs' hs)
  refine ⟨(↑u⁻¹ : T) • inc e η, ?_⟩
  rw [map_smul, btMap_inc]
  have : inc e ((dA1 R).hom η) = (u : T) • k := by
    rw [hu, map_mul, mul_smul, hm, ← (inc e).map_smulₛₗ]
    exact congrArg _ hη
  rw [this, smul_smul, Units.inv_mul, one_smul]

private theorem bsur0 (y : Ω[T⁄A]) : ∃ k, btLift e (kd R (RingHom.id A) e hc) k = y := by
  let _ := e.toAlgebra
  have : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq hc
  have hl := isLocAt_of e S hS
  obtain ⟨s, hs, ω, hω⟩ := sur0 R S y
  obtain ⟨u, hu⟩ := hl.unit _ hs
  refine ⟨(↑u⁻¹ : T) • inc e ω, ?_⟩
  rw [map_smul, btLift_inc]
  refine (congrArg _ hω).trans ?_
  change _ • (e s • y) = y
  rw [← hu, smul_smul, Units.inv_mul, one_smul]

variable {E : Algebra.Extension.{0} A T} (l : Lift R E (RingHom.id A) e)
  (hE : E.Hom (Algebra.Generators.self A T).toExtension)
include hE

private theorem btor1 (k : BT e (Lam R 1)) (hk : bd1 R e k = 0) (h : btLift e (nl1 l) k = 0) :
    ∃ k', bd2 R e k' = k := by
  let _ := e.toAlgebra
  have : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq hc
  have hl := isLocAt_of e S hS
  obtain ⟨s, hs, m, hm⟩ := BT_surj hl k
  have h0 : inc e ((dA1 R).hom m) = 0 := by
    rw [← btMap_inc, ← hm, map_smul, hk, smul_zero]
  obtain ⟨s', hs', h0'⟩ := inc_eq_zero hS _ h0
  have h1 : nl1 l (s' • m) = 0 := by
    rw [(nl1 l).map_smulₛₗ, ← btLift_inc e, ← hm, map_smul, h, smul_zero, smul_zero]
  obtain ⟨s'', hs'', η, hη⟩ := tor1 R S l hE (s' • m)
    ((map_smul (dA1 R).hom s' m).trans h0') h1
  obtain ⟨u, hu⟩ := hl.unit _ (S.mul_mem (S.mul_mem hs'' hs') hs)
  refine ⟨(↑u⁻¹ : T) • inc e η, ?_⟩
  rw [map_smul, btMap_inc]
  have : inc e ((dA2 R).hom η) = (u : T) • k := by
    rw [hu, map_mul, mul_smul, hm, ← (inc e).map_smulₛₗ, mul_smul]
    exact congrArg _ hη
  rw [this, smul_smul, Units.inv_mul, one_smul]

private theorem bsur1 (c : E.Cotangent) (h : E.cotangentComplex c = 0) :
    ∃ k, bd1 R e k = 0 ∧ btLift e (nl1 l) k = c := by
  let _ := e.toAlgebra
  have : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq hc
  have hl := isLocAt_of e S hS
  obtain ⟨s, hs, ω, hω, hs'⟩ := sur1 R S l hE c h
  obtain ⟨u, hu⟩ := hl.unit _ hs
  refine ⟨(↑u⁻¹ : T) • inc e ω, ?_, ?_⟩
  · rw [map_smul, btMap_inc]
    refine (congrArg (fun x => (↑u⁻¹ : T) • inc e x) hω).trans ?_
    rw [map_zero, smul_zero]
  · rw [map_smul, btLift_inc]
    refine (congrArg _ hs').trans ?_
    change _ • (e s • c) = c
    rw [← hu, smul_smul, Units.inv_mul, one_smul]

/-- The comparison with a naive cotangent complex is good. -/
private theorem goodNL :
    GoodMap (bd2 R e) (bd1 R e) (0 : PUnit.{1} →ₗ[T] E.Cotangent) E.cotangentComplex
    (btLift e (nl1 l)) (btLift e (nl0 l)) := by
  have comm : ∀ k, E.cotangentComplex (btLift e (nl1 l) k) = btLift e (nl0 l) (bd1 R e k) := by
    intro k
    refine congr($(BT_ext e (f := E.cotangentComplex.comp (btLift e (nl1 l)))
      (g := (btLift e (nl0 l)).comp (bd1 R e)) fun m => ?_) k)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, btLift_inc, btMap_inc, btLift_inc]
    exact nl_comm l m
  have kdnl : ∀ k, E.toKaehler (btLift e (nl0 l) k) = btLift e (kd R (RingHom.id A) e hc) k := by
    intro k
    refine congr($(BT_ext e (f := E.toKaehler.comp (btLift e (nl0 l)))
      (g := btLift e (kd R (RingHom.id A) e hc)) fun m => ?_) k)
    rw [LinearMap.comp_apply, btLift_inc, btLift_inc]
    exact toKaehler_nl0 R l hc m
  refine ⟨comm, fun k => ⟨0, ?_⟩, fun k m h => ?_, fun y => ?_, fun k hk m h => ?_, fun c h => ?_⟩
  · rw [LinearMap.zero_apply]
    refine congr($(BT_ext e (f := (btLift e (nl1 l)).comp (bd2 R e)) (g := 0) fun m => ?_) k)
    rw [LinearMap.comp_apply, btMap_inc, btLift_inc]
    exact nl1_dA2 R l m
  · refine btor0 hc hS k ?_
    rw [← kdnl, h]
    exact E.exact_cotangentComplex_toKaehler.apply_apply_eq_zero m
  · obtain ⟨k, hk⟩ := bsur0 (R := R) hc hS (E.toKaehler y)
    obtain ⟨m, hm⟩ := (E.exact_cotangentComplex_toKaehler (y - btLift e (nl0 l) k)).1 (by
      rw [map_sub, kdnl, hk, sub_self])
    exact ⟨k, m, by rw [hm]; abel⟩
  · exact btor1 hc hS l hE k hk (by rw [h, LinearMap.zero_apply])
  · obtain ⟨k, hk, h'⟩ := bsur1 hc hS l hE c h
    exact ⟨k, hk, 0, by rw [h', map_zero, add_zero]⟩

end

/-! ### Refinement of a chart -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory

variable {X Y : Scheme.{0}} {f : X ⟶ Y} (C : CotangentNormalization f)

/-- The germ map of a chart. -/
private abbrev eg (a : AffineChart f) (x : X) (hx : x ∈ a.source) : a.ring →+* X.presheaf.stalk x :=
  (X.presheaf.germ a.source x hx).hom

private theorem eg_shrink (a : AffineChart f) (U : X.Opens) (hU : IsAffineOpen U) (h : U ≤ a.source)
    (x : X) (hx : x ∈ U) (r : a.base) :
    eg (shrink a U hU h) x hx (algebraMap (shrink a U hU h).base (shrink a U hU h).ring r) =
      eg a x (h hx) (algebraMap a.base a.ring r) := by
  change X.presheaf.germ U x hx ((f.appLE a.target U (h.trans a.over)).hom r) =
    X.presheaf.germ a.source x (h hx) ((f.appLE a.target a.source a.over).hom r)
  rw [← X.presheaf.germ_res_apply (homOfLE h) x hx]
  congr 1
  exact congr($((f.appLE_map a.over (homOfLE h).op).symm) r)

variable (a : AffineChart f) (U : X.Opens) (hU : IsAffineOpen U) (h : U ≤ a.source)

/-- The polynomial map of a restriction in degree `n`. -/
private abbrev polyR (n : SimplexCategoryᵒᵖ) : (C.resolution a).algebra.obj n →+*
    (C.resolution (shrink a U hU h)).algebra.obj n :=
  (C.refinement a (shrink a U hU h) h le_rfl).polynomialMap n

private theorem refin_del (n : ℕ) (r : (C.resolution a).algebra.obj (op ⦋n⦌)) :
    refin C a (shrink a U hU h) h le_rfl (-(n : ℤ)) (del (C.resolution a) n r) =
      del (C.resolution (shrink a U hU h)) n (polyR C a U hU h _ r) := by
  have := (C.refinement a (shrink a U hU h) h le_rfl).pure_differential n r
  have e := congrArg (affineDegreeIso (C.resolution (shrink a U hU h)) n).inv this
  refine Eq.trans ?_ e
  exact congr($((affineDegreeIso (C.resolution (shrink a U hU h)) n).hom_inv_id.symm) _)

/-- Restriction of functions to a smaller chart. -/
private def resHom : a.ring →+* (shrink a U hU h).ring := (X.presheaf.map (homOfLE h).op).hom

/-- Restriction as a semilinear map. -/
private def refinL (n : ℕ) : Lam (C.resolution a) n →ₛₗ[resHom a U hU h]
    Lam (C.resolution (shrink a U hU h)) n where
  toFun := refin C a (shrink a U hU h) h le_rfl (-(n : ℤ))
  map_add' := map_add ((C.refinement a (shrink a U hU h) h le_rfl).cotangentMap.f (-(n : ℤ))).hom
  map_smul' := map_smul
    ((C.refinement a (shrink a U hU h) h le_rfl).cotangentMap.f (-(n : ℤ))).hom

private theorem refinL_del (n : ℕ) (r : (C.resolution a).algebra.obj (op ⦋n⦌)) :
    refinL C a U hU h n (del (C.resolution a) n r) =
      del (C.resolution (shrink a U hU h)) n (polyR C a U hU h _ r) :=
  refin_del C a U hU h n r

private theorem eg_comp (x : X) (hx : x ∈ U) :
    (eg (shrink a U hU h) x hx).comp (resHom a U hU h) = eg a x (h hx) := by
  ext r
  exact X.presheaf.germ_res_apply (homOfLE h) x hx r

private instance ringHomCompTriple_eg (x : X) (hx : x ∈ U) :
    RingHomCompTriple (resHom a U hU h) (eg (shrink a U hU h) x hx)
      (eg a x (h hx)) := ⟨eg_comp a U hU h x hx⟩

private theorem polyR_base (n : SimplexCategoryᵒᵖ) (r : a.base) :
    polyR C a U hU h n (algebraMap a.base _ r) =
      algebraMap (shrink a U hU h).base ((C.resolution (shrink a U hU h)).algebra.obj n) r := by
  refine ((C.refinement a (shrink a U hU h) h le_rfl).scalar n r).trans ?_
  congr 1
  have : (homOfLE (le_refl a.target)).op = 𝟙 (op a.target) := rfl
  exact congr($(Y.presheaf.map_id (op a.target)) r)

variable {x : X} (hx : x ∈ U) {k : Type} [CommRing k] [Algebra k (X.presheaf.stalk x)]
  {E : Algebra.Extension.{0} k (X.presheaf.stalk x)} {b : a.base →+* k}

/-- Restrict a lift to a bigger chart. -/
private def pullLift (l : Lift (C.resolution (shrink a U hU h)) E b (eg (shrink a U hU h) x hx)) :
    Lift (C.resolution a) E b (eg a x (h hx)) where
  hom := l.hom.comp (polyR C a U hU h _)
  aug r := by
    refine (l.aug _).trans ?_
    have := (C.refinement a (shrink a U hU h) h le_rfl).augmentation (op ⦋0⦌) r
    refine (congrArg (eg (shrink a U hU h) x hx) this).trans ?_
    exact X.presheaf.germ_res_apply (homOfLE h) x hx _
  base r := by
    change l.hom (polyR C a U hU h _ (algebraMap a.base _ r)) = _
    rw [polyR_base]
    exact l.base r

private theorem polyR_face (n : ℕ) (i : Fin (n + 2))
    (q : (C.resolution a).algebra.obj (op ⦋n + 1⦌)) :
    polyR C a U hU h _ (face (C.resolution a) n i q) =
      face (C.resolution (shrink a U hU h)) n i (polyR C a U hU h _ q) :=
  (C.refinement a (shrink a U hU h) h le_rfl).simplicial _ q

private theorem nl1_refin
    (l : Lift (C.resolution (shrink a U hU h)) E b (eg (shrink a U hU h) x hx))
    (ω : Lam (C.resolution a) 1) :
    nl1 l (refinL C a U hU h 1 ω) = nl1 (pullLift C a U hU h hx l) ω := by
  refine lift_unique _ 1 (eg a x (h hx)) ((nl1 l).comp (refinL C a U hU h 1))
    (nl1 (pullLift C a U hU h hx l)) (fun q => ?_) ω
  change nl1 l (refinL C a U hU h 1 (del (C.resolution a) 1 q)) = _
  rw [refinL_del, nl1_del]
  refine (nl1_del l _).trans ?_
  refine mk_eq ?_
  change _ = l.hom (polyR C a U hU h _ (face _ 0 0 q)) - l.hom (polyR C a U hU h _ (face _ 0 1 q))
  rw [polyR_face, polyR_face]

private theorem kd_refin (b' : (shrink a U hU h).base →+* k)
    (hc : ∀ r, algebraMap k (X.presheaf.stalk x) (b r) =
      eg a x (h hx) (algebraMap a.base a.ring r))
    (hc' : ∀ r, algebraMap k (X.presheaf.stalk x) (b' r) = eg (shrink a U hU h) x hx
      (algebraMap (shrink a U hU h).base (shrink a U hU h).ring r))
    (ω : Lam (C.resolution a) 0) :
    kd (C.resolution (shrink a U hU h)) b' (eg (shrink a U hU h) x hx) hc'
      (refinL C a U hU h 0 ω) = kd (C.resolution a) b (eg a x (h hx)) hc ω := by
  refine lift_unique _ 0 (eg a x (h hx)) ((kd (C.resolution (shrink a U hU h)) b' _ hc').comp
    (refinL C a U hU h 0)) (kd (C.resolution a) b _ hc) (fun r => ?_) ω
  change kd (C.resolution (shrink a U hU h)) b' _ hc'
    (refinL C a U hU h 0 (del (C.resolution a) 0 r)) = _
  rw [refinL_del, kd_del, kd_del]
  congr 1
  refine (congrArg (eg (shrink a U hU h) x hx)
    ((C.refinement a (shrink a U hU h) h le_rfl).augmentation (op ⦋0⦌) r)).trans ?_
  exact X.presheaf.germ_res_apply (homOfLE h) x hx _

end

/-! ### The localized resolution and the stalk of the cotangent complex -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory

private theorem affine_one {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (R : PolynomialResolution A B) (ω : (affineComplex R).X 1) : ω = 0 := by
  have h : IsZero ((affineComplex R).X 1) :=
    HomologicalComplex.isZero_extend_X _ (ComplexShape.embeddingUpIntLE 0) 1 (fun n => by
      simp [ComplexShape.embeddingUpIntLE]; lia)
  have := ModuleCat.isZero_iff_subsingleton.1 h
  exact Subsingleton.elim _ _

variable {X Y : Scheme.{0}} {f : X ⟶ Y} (C : CotangentNormalization f)

/-- Terms of the stalk complex. -/
private abbrev Lx (L : Complex X) (x : X) (n : ℕ) : Type := ((SC x).obj L).X (-(n : ℤ))

/-- The differentials of the stalk complex. -/
private abbrev dL (L : Complex X) (x : X) (n : ℕ) :
    Lx L x (n + 1) →ₗ[X.presheaf.stalk x] Lx L x n :=
  (((SC x).obj L).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))).hom

/-- Cocycles in degree zero of the stalk complex. -/
private abbrev LZ (L : Complex X) (x : X) : Submodule (X.presheaf.stalk x) (Lx L x 0) :=
  LinearMap.ker (((SC x).obj L).d (-((0 : ℕ) : ℤ)) 1).hom

/-- The differential into cocycles. -/
private def dLZ (L : Complex X) (x : X) : Lx L x 1 →ₗ[X.presheaf.stalk x] LZ L x :=
  (dL L x 0).codRestrict _ (fun y =>
    congr($(((SC x).obj L).d_comp_d (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) 1) y))

variable (a : AffineChart f) (x : X) (hx : x ∈ a.source)

/-- Germs as a semilinear map. -/
private def gmS (n : ℕ) : Lam (C.resolution a) n →ₛₗ[eg a x hx] Lx C.complex x n where
  toFun := gm C a x hx (-(n : ℤ))
  map_add' := map_add _
  map_smul' := gm_smul C a x hx _

/-- Germs in degree zero are cocycles. -/
private def gmZ : Lam (C.resolution a) 0 →ₛₗ[eg a x hx] LZ C.complex x where
  toFun ω := ⟨gmS C a x hx 0 ω, by
    refine (gm_d C a x hx _ _ ω).trans ?_
    rw [affine_one _ ((LamC C a).d (-((0 : ℕ) : ℤ)) 1 ω), map_zero]⟩
  map_add' ω ω' := Subtype.ext (map_add _ _ _)
  map_smul' r ω := Subtype.ext ((gmS C a x hx 0).map_smulₛₗ r ω)

/-- The comparison with the stalk complex in degree minus one. -/
private abbrev ux1 :
    BT (eg a x hx) (Lam (C.resolution a) 1) →ₗ[X.presheaf.stalk x] Lx C.complex x 1 :=
  btLift _ (gmS C a x hx 1)

/-- The comparison with the stalk complex in degree zero. -/
private abbrev ux0 :
    BT (eg a x hx) (Lam (C.resolution a) 0) →ₗ[X.presheaf.stalk x] LZ C.complex x :=
  btLift _ (gmZ C a x hx)

private theorem ux_comm (k) : dLZ C.complex x (ux1 C a x hx k) = ux0 C a x hx (bd1 _ _ k) := by
  refine congr($(BT_ext _ (f := (dLZ C.complex x).comp (ux1 C a x hx))
    (g := (ux0 C a x hx).comp (bd1 _ _)) fun m => ?_) k)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, btLift_inc, btMap_inc, btLift_inc]
  exact Subtype.ext (gm_d C a x hx _ _ m)

private theorem ux_comm2 (k) : ux1 C a x hx (bd2 _ _ k) =
    dL C.complex x 1 (btLift _ (gmS C a x hx 2) k) := by
  refine congr($(BT_ext _ (f := (ux1 C a x hx).comp (bd2 _ _))
    (g := (dL C.complex x 1).comp (btLift _ (gmS C a x hx 2))) fun m => ?_) k)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, btLift_inc, btMap_inc, btLift_inc]
  exact (gm_d C a x hx _ _ m).symm

/-- The multiplicative set of a point in a chart. -/
private def locS : Submonoid a.ring := (a.source_affine.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl

private theorem locS_spec : @IsLocalization a.ring _ (locS a x hx) (X.presheaf.stalk x) _
    (eg a x hx).toAlgebra := a.source_affine.isLocalization_stalk ⟨x, hx⟩

/-- The comparison with the stalk of a normalized cotangent complex is good. -/
private theorem goodStalk :
    GoodMap (bd2 (C.resolution a) (eg a x hx)) (bd1 (C.resolution a) (eg a x hx))
    (dL C.complex x 1) (dLZ C.complex x) (ux1 C a x hx) (ux0 C a x hx) := by
  let ia : Algebra a.base (X.presheaf.stalk x) :=
    ((eg a x hx).comp (algebraMap a.base a.ring)).toAlgebra
  have hc : ∀ r, algebraMap a.base (X.presheaf.stalk x) r =
      eg a x hx (algebraMap a.base a.ring r) := fun _ => rfl
  have hl := isLocAt_of _ _ (locS_spec a x hx)
  let E := (Algebra.Generators.self a.base (X.presheaf.stalk x)).toExtension
  let hE : E.Hom (Algebra.Generators.self a.base (X.presheaf.stalk x)).toExtension :=
    Algebra.Extension.Hom.id E
  have hcb : ∀ (U : X.Opens) (hU : IsAffineOpen U) (h : U ≤ a.source) (hxU : x ∈ U)
      (r : (shrink a U hU h).base), algebraMap a.base (X.presheaf.stalk x) r =
      eg (shrink a U hU h) x hxU (algebraMap (shrink a U hU h).base (shrink a U hU h).ring r) :=
    fun U hU h hxU r => (eg_shrink a U hU h x hxU r).symm
  refine ⟨ux_comm C a x hx, fun k => ⟨_, ux_comm2 C a x hx k⟩, ?_, ?_, ?_, ?_⟩
  · intro k l h
    refine btor0 hc (locS_spec a x hx) k ?_
    obtain ⟨s, hs, ω, hω⟩ := BT_surj hl k
    refine unit_smul_eq_zero hl hs ?_
    rw [← map_smul, hω, btLift_inc]
    have h1 : gmZ C a x hx ω = dLZ C.complex x (eg a x hx s • l) := by
      rw [← btLift_inc (eg a x hx) (gmZ C a x hx), ← hω, map_smul, map_smul]
      exact congrArg _ h
    obtain ⟨U, hU, hUa, hxU, η, hη⟩ := chart_boundary C a x hx (-((0 : ℕ) : ℤ)) (-((1 : ℕ) : ℤ)) 1
      (by simp) (by simp) ω (affine_one _ _) (eg a x hx s • l) (congrArg Subtype.val h1).symm
    refine (kd_refin C a U hU hUa hxU (k := a.base) (b := RingHom.id a.base)
      (RingHom.id a.base) hc (hcb U hU hUa hxU) ω).symm.trans ?_
    refine (congrArg _ hη.symm).trans ?_
    exact kd_dA1 _ _ _ _ η
  · intro l
    obtain ⟨U, hU, hUa, hxU, ωb, -, g, hg⟩ := chart_cycle C a x hx (-((0 : ℕ) : ℤ))
      (-((1 : ℕ) : ℤ)) 1 (by simp) (by simp) l.1 l.2
    let ib : Algebra (shrink a U hU hUa).base (X.presheaf.stalk x) := ia
    let kdb := kd (C.resolution (shrink a U hU hUa)) (k := a.base) (RingHom.id a.base)
      (eg (shrink a U hU hUa) x hxU) (hcb U hU hUa hxU)
    obtain ⟨k, hk⟩ := bsur0 (R := C.resolution a) hc (locS_spec a x hx) (kdb ωb)
    obtain ⟨s, hs, ωa, hωa⟩ := BT_surj hl k
    let ω' := resHom a U hU hUa s • ωb - refinL C a U hU hUa 0 ωa
    have hres : eg (shrink a U hU hUa) x hxU (resHom a U hU hUa s) = eg a x hx s :=
      congr($(eg_comp a U hU hUa x hxU) s)
    have h1 : kdb ω' = 0 := by
      simp only [ω']
      rw [map_sub, kdb.map_smulₛₗ, hres, ← hk]
      rw [sub_eq_zero]
      refine Eq.trans ?_ (kd_refin C a U hU hUa hxU (k := a.base) (b := RingHom.id a.base)
        (RingHom.id a.base) hc (hcb U hU hUa hxU) ωa).symm
      rw [← map_smul, hωa, btLift_inc]
    obtain ⟨k', hk'⟩ := btor0 (R := C.resolution (shrink a U hU hUa)) (hcb U hU hUa hxU)
      (locS_spec (shrink a U hU hUa) x hxU) (inc _ ω') (by rw [btLift_inc]; exact h1)
    have h2 := ux_comm C (shrink a U hU hUa) x hxU k'
    rw [hk', btLift_inc] at h2
    obtain ⟨u, hu⟩ := hl.unit s hs
    have h3 : gmZ C (shrink a U hU hUa) x hxU ω' = (u : X.presheaf.stalk x) •
        (gmZ C (shrink a U hU hUa) x hxU ωb - ux0 C a x hx k) := by
      simp only [ω']
      rw [← hu] at hωa hres
      rw [map_sub, (gmZ C (shrink a U hU hUa) x hxU).map_smulₛₗ, hres, smul_sub,
        ← map_smul (ux0 C a x hx), hωa, btLift_inc]
      congr 1
      exact Subtype.ext (gm_refin C a (shrink a U hU hUa) hUa le_rfl x hxU _ ωa)
    refine ⟨k, g + (↑u⁻¹ : X.presheaf.stalk x) •
      ux1 C (shrink a U hU hUa) x hxU k', ?_⟩
    rw [map_add, map_smul, h2, h3, smul_smul, Units.inv_mul, one_smul]
    have h4 : dLZ C.complex x g = l - gmZ C (shrink a U hU hUa) x hxU ωb := Subtype.ext hg
    rw [h4]; abel
  · intro k hk l h
    obtain ⟨s, hs, ω, hω⟩ := BT_surj hl k
    have h0 : inc (eg a x hx) ((dA1 (C.resolution a)).hom ω) = 0 := by
      rw [← btMap_inc, ← hω, map_smul, hk, smul_zero]
    obtain ⟨s', hs', h0'⟩ := inc_eq_zero (locS_spec a x hx) _ h0
    have h1 : (LamC C a).d (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) (s' • ω) = 0 :=
      (map_smul (dA1 (C.resolution a)).hom s' ω).trans h0'
    have hω' : inc (eg a x hx) (s' • ω) = eg a x hx (s' * s) • k := by
      rw [(inc _).map_smulₛₗ, ← hω, smul_smul, ← map_mul]
    have h2 : gmS C a x hx 1 (s' • ω) = dL C.complex x 1 (eg a x hx (s' * s) • l) := by
      rw [← btLift_inc (eg a x hx) (gmS C a x hx 1), hω', map_smul, map_smul]
      exact congrArg _ h
    obtain ⟨U, hU, hUa, hxU, η, hη⟩ := chart_boundary C a x hx (-((1 : ℕ) : ℤ)) (-((2 : ℕ) : ℤ))
      (-((0 : ℕ) : ℤ)) (by simp) (by simp) (s' • ω) h1 _ h2.symm
    let ib : Algebra (shrink a U hU hUa).base (X.presheaf.stalk x) := ia
    obtain ⟨lb⟩ := exists_Lift (C.resolution (shrink a U hU hUa)) E (RingHom.id a.base)
      (eg (shrink a U hU hUa) x hxU) (hcb U hU hUa hxU)
    let la := pullLift C a U hU hUa hxU lb
    refine btor1 hc (locS_spec a x hx) la hE k hk ?_
    refine unit_smul_eq_zero hl ((locS a x hx).mul_mem hs' hs) ?_
    rw [← map_smul, ← hω', btLift_inc]
    refine (nl1_refin C a U hU hUa hxU lb _).symm.trans ?_
    exact (congrArg (nl1 lb) hη.symm).trans (nl1_dA2 _ lb η)
  · intro l hlz
    obtain ⟨U, hU, hUa, hxU, ωb, hωb, g, hg⟩ := chart_cycle C a x hx (-((1 : ℕ) : ℤ))
      (-((2 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) (by simp) (by simp) l (congrArg Subtype.val hlz)
    let ib : Algebra (shrink a U hU hUa).base (X.presheaf.stalk x) := ia
    obtain ⟨lb⟩ := exists_Lift (C.resolution (shrink a U hU hUa)) E (RingHom.id a.base)
      (eg (shrink a U hU hUa) x hxU) (hcb U hU hUa hxU)
    let la := pullLift C a U hU hUa hxU lb
    obtain ⟨k, hk, hk'⟩ := bsur1 hc (locS_spec a x hx) la hE (nl1 lb ωb) (by
      refine (nl_comm lb ωb).trans ?_
      exact (congrArg (nl0 lb) hωb).trans (map_zero _))
    obtain ⟨s, hs, ω, hω⟩ := BT_surj hl k
    have h0 : inc (eg a x hx) ((dA1 (C.resolution a)).hom ω) = 0 := by
      rw [← btMap_inc, ← hω, map_smul, hk, smul_zero]
    obtain ⟨s', hs', h0'⟩ := inc_eq_zero (locS_spec a x hx) _ h0
    have h1 : (LamC C a).d (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) (s' • ω) = 0 :=
      (map_smul (dA1 (C.resolution a)).hom s' ω).trans h0'
    obtain ⟨u, hu⟩ := hl.unit (s' * s) ((locS a x hx).mul_mem hs' hs)
    have hω' : inc (eg a x hx) (s' • ω) = (u : X.presheaf.stalk x) • k := by
      rw [(inc _).map_smulₛₗ, ← hω, smul_smul, ← map_mul, hu]
    let ω' := resHom a U hU hUa (s' * s) • ωb - refinL C a U hU hUa 1 (s' • ω)
    have hres : eg (shrink a U hU hUa) x hxU (resHom a U hU hUa (s' * s)) = u :=
      (congr($(eg_comp a U hU hUa x hxU) (s' * s))).trans hu.symm
    have h2 : (dA1 (C.resolution (shrink a U hU hUa))).hom ω' = 0 := by
      simp only [ω']
      rw [map_sub, map_smul]
      refine (congrArg₂ (· - ·) (congrArg _ hωb) ((refin_d C a (shrink a U hU hUa) hUa le_rfl
        (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) (s' • ω)).trans (congrArg _ h1))).trans ?_
      rw [smul_zero, zero_sub, neg_eq_zero]
      exact map_zero (refinL C a U hU hUa 0)
    have h3 : nl1 lb ω' = 0 := by
      simp only [ω']
      rw [map_sub, (nl1 lb).map_smulₛₗ, hres, ← hk', sub_eq_zero]
      refine Eq.trans ?_ (nl1_refin C a U hU hUa hxU lb (s' • ω)).symm
      rw [← map_smul, ← hω', btLift_inc]
    have h3' : btLift (eg (shrink a U hU hUa) x hxU) (nl1 lb) (inc _ ω') = 0 := by
      rw [btLift_inc]; exact h3
    obtain ⟨k', hk''⟩ := btor1 (R := C.resolution (shrink a U hU hUa)) (hcb U hU hUa hxU)
      (locS_spec (shrink a U hU hUa) x hxU) lb hE (inc _ ω') (by
        rw [btMap_inc, h2, map_zero]) h3'
    have h4 := ux_comm2 C (shrink a U hU hUa) x hxU k'
    rw [hk'', btLift_inc] at h4
    have h5 : gmS C (shrink a U hU hUa) x hxU 1 ω' = (u : X.presheaf.stalk x) •
        (gmS C (shrink a U hU hUa) x hxU 1 ωb - ux1 C a x hx k) := by
      simp only [ω']
      rw [map_sub, (gmS C (shrink a U hU hUa) x hxU 1).map_smulₛₗ, hres, smul_sub,
        ← map_smul (ux1 C a x hx), ← hω', btLift_inc]
      congr 1
      exact gm_refin C a (shrink a U hU hUa) hUa le_rfl x hxU _ (s' • ω)
    refine ⟨k, hk, g + (↑u⁻¹ : X.presheaf.stalk x) •
      btLift _ (gmS C (shrink a U hU hUa) x hxU 2) k', ?_⟩
    rw [map_add, map_smul, ← h4, h5, smul_smul, Units.inv_mul, one_smul]
    have h6 : dL C.complex x 1 g = l - gmS C (shrink a U hU hUa) x hxU 1 ωb := hg
    rw [h6]; abel

end

/-! ### The cotangent map of a square on a chart -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.CotangentSquareResolutionMaps
open MathlibExt.AlgebraicGeometry.GlobalCotangentSquareMaps

private theorem inc_isExt {B T : Type} [CommRing B] [CommRing T] (e : B →+* T) (M : Type)
    [AddCommGroup M] [Module B M] : IsExt e (inc e (M := M)).toAddMonoidHom where
  semi b m := (inc e).map_smulₛₗ b m
  span n := BT_induction e (p := fun n => n ∈ Submodule.span T (Set.range (inc e (M := M))))
    (fun _ m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩))
    (fun _ _ ha hb => add_mem ha hb) n
  lift Y _ _ g hg :=
    exists_BT_lift e (N := Y) { toFun := g, map_add' := map_add g, map_smul' := hg }

private theorem pl_isExt {W X : Scheme.{0}} (f : W ⟶ X) (w : W) (x : X) (h : f w = x)
    (M : X.Modules) :
    IsExt (lmap f w x h) (pl f w x h M).toAddMonoidHom where
  semi a m := (pl f w x h M).map_smulₛₗ a m
  span n := pl_span f w x h M n
  lift Y _ _ g hg := exists_pl_lift f w x h M (N := Y)
    { toFun := g, map_add' := map_add g, map_smul' := hg }

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {S : SchemeSquare f f'}
  {C : CotangentNormalization f} {C' : CotangentNormalization f'} (M : SquareMap S C C')
  (a : AffineSquare S) (w : X') (hw : w ∈ a.changed.source) (x : X) (hx : x ∈ a.original.source)
  (h : S.top w = x)

/-- The map on terms of the resolutions of a square. -/
private def sqL (n : ℕ) : Lam (C.resolution a.original) n →+ Lam (C'.resolution a.changed) n :=
  ((M.resolution a).map.f (-(n : ℤ))).hom.toAddMonoidHom

private theorem sqL_smul (n : ℕ) (r : a.original.ring) (ω) :
    sqL M a n (r • ω) = sourceRingMap S a r • sqL M a n ω :=
  ((M.resolution a).map.f (-(n : ℤ))).hom.map_smul r ω

private theorem sqL_d (n m : ℕ) (ω : Lam (C.resolution a.original) n) :
    (affineComplex (C'.resolution a.changed)).d (-(n : ℤ)) (-(m : ℤ)) (sqL M a n ω) =
      sqL M a m ((affineComplex (C.resolution a.original)).d (-(n : ℤ)) (-(m : ℤ)) ω) :=
  congr($((M.resolution a).map.comm (-(n : ℤ)) (-(m : ℤ))) ω)

private theorem sqL_del (n : ℕ) (r : (C.resolution a.original).algebra.obj (op ⦋n⦌)) :
    sqL M a n (del (C.resolution a.original) n r) =
      del (C'.resolution a.changed) n ((M.resolution a).polynomialMap _ r) := by
  have e := congrArg (affineDegreeIso (C'.resolution a.changed) n).inv
    ((M.resolution a).pure n r)
  refine Eq.trans ?_ e
  exact congr($((affineDegreeIso (C'.resolution a.changed) n).hom_inv_id.symm) _)

private theorem lmap_eg (r : a.original.ring) : lmap S.top w x h (eg a.original x hx r) =
    eg a.changed w hw (sourceRingMap S a r) := by
  refine (lmap_germ S.top w x h a.original.source hx (a.source hw) r).trans ?_
  exact (X'.presheaf.germ_res_apply (homOfLE a.source) w hw _).symm

/-- The cochain square map on stalks. -/
private def kap (n : ℕ) : Lx C.complex x n →+ Lx C'.complex w n :=
  (((SC w).map M.cochain).f (-(n : ℤ))).hom.toAddMonoidHom.comp
    (pl S.top w x h (C.complex.X (-(n : ℤ)))).toAddMonoidHom

private theorem kap_smul (n : ℕ) (t : X.presheaf.stalk x) (l) :
    kap M w x h n (t • l) = lmap S.top w x h t • kap M w x h n l := by
  refine (congrArg (((SC w).map M.cochain).f (-(n : ℤ))).hom
    ((pl S.top w x h (C.complex.X (-(n : ℤ)))).map_smulₛₗ t l)).trans ?_
  exact map_smul _ _ _

private theorem kap_d (n : ℕ) (m : ℤ) (l : Lx C.complex x n) :
    ((SC w).obj C'.complex).d (-(n : ℤ)) m (kap M w x h n l) =
      ((SC w).map M.cochain).f m (pl S.top w x h (C.complex.X m)
        (((SC x).obj C.complex).d (-(n : ℤ)) m l)) := by
  refine (congr($(((SC w).map M.cochain).comm (-(n : ℤ)) m)
    (pl S.top w x h (C.complex.X (-(n : ℤ))) l))).trans ?_
  exact congrArg (((SC w).map M.cochain).f m) (pl_naturality S.top w x h
    (C.complex.d (-(n : ℤ)) m) l).symm

private theorem kap_gm (n : ℕ) (ω : Lam (C.resolution a.original) n) :
    kap M w x h n (gmS C a.original x hx n ω) = gmS C' a.changed w hw n (sqL M a n ω) := by
  let e := (eg a.changed w hw).comp (sourceRingMap S a)
  refine lift_unique _ n e
    { toFun := fun ω => kap M w x h n (gmS C a.original x hx n ω)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun r ω => by
        rw [(gmS C a.original x hx n).map_smulₛₗ, kap_smul, lmap_eg a w hw x hx h]; rfl }
    { toFun := fun ω => gmS C' a.changed w hw n (sqL M a n ω)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun r ω => by
        rw [sqL_smul, (gmS C' a.changed w hw n).map_smulₛₗ]; rfl } (fun r => ?_) ω
  change kap M w x h n (gmS C a.original x hx n (del _ n r)) =
    gmS C' a.changed w hw n (sqL M a n (del _ n r))
  rw [sqL_del]
  refine (congrArg (((SC w).map M.cochain).f (-(n : ℤ)))
    (pl_germ S.top w x h (C.complex.X (-(n : ℤ))) a.original.source hx (a.source hw) _)).trans ?_
  refine (germ_map w (M.cochain.f (-(n : ℤ))) _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (germ w (C'.complex.X (-(n : ℤ))) a.changed.source hw)
    (M.normalized a n r))
  refine (TopCat.Presheaf.germ_res_apply (C'.complex.X (-(n : ℤ))).presheaf
    (homOfLE a.source) w hw _).symm.trans ?_
  refine congrArg (germ w (C'.complex.X (-(n : ℤ))) a.changed.source hw) ?_
  exact congr($((M.cochain.f (-(n : ℤ))).mapPresheaf.naturality (homOfLE a.source).op) _).symm

end

/-! ### First-order neighbourhoods of the fixed locus on stalks -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.TorusFixedSchemeModels

section chart
variable {X : Over base} {U : X.left.Opens} (hU : IsAffineOpen U)

/-- The complex algebra structure on the functions of a chart. -/
@[implicit_reducible] private def algU : Algebra ℂ Γ(X.left, U) :=
  (Spec.preimage (hU.fromSpec ≫ X.hom)).hom.toAlgebra

/-- The chart as a map over the base. -/
private def jU : @SpO Γ(X.left, U) _ (algU hU) ⟶ X :=
  letI := algU hU
  Over.homMk (U := SpO Γ(X.left, U)) hU.fromSpec (by
    change _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, U)))
    exact (Spec.map_preimage (hU.fromSpec ≫ X.hom)).symm)

private instance instIsOpenImmersionJU : IsOpenImmersion (jU hU).left :=
  inferInstanceAs (IsOpenImmersion hU.fromSpec)

private theorem range_jU : Set.range (jU hU).left = U := hU.range_fromSpec

variable {F : Over base} (i : F ⟶ X) [IsClosedImmersion i.left]

/-- Restriction of functions to the closed subscheme. -/
private def resU : letI := algU hU; letI := algU (X := F) (hU.preimage i.left)
    Γ(X.left, U) →ₐ[ℂ] Γ(F.left, i.left ⁻¹ᵁ U) :=
  letI := algU hU
  letI := algU (X := F) (hU.preimage i.left)
  { (i.left.app U).hom with
    commutes' := fun r => by
      have h1 : Spec.map (i.left.app U) ≫ hU.fromSpec = (hU.preimage i.left).fromSpec ≫ i.left := by
        have := IsAffineOpen.SpecMap_appLE_fromSpec i.left hU (hU.preimage i.left) le_rfl
        rwa [Scheme.Hom.appLE_eq_app] at this
      have h2 : CommRingCat.ofHom (algebraMap ℂ Γ(X.left, U)) ≫ i.left.app U =
          CommRingCat.ofHom (algebraMap ℂ Γ(F.left, i.left ⁻¹ᵁ U)) := by
        apply Spec.map_injective
        rw [Spec.map_comp]
        have e1 : Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, U))) = hU.fromSpec ≫ X.hom :=
          Spec.map_preimage _
        have e2 : Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(F.left, i.left ⁻¹ᵁ U))) =
          (hU.preimage i.left).fromSpec ≫ F.hom := Spec.map_preimage _
        rw [e1, e2, ← Category.assoc, h1, Category.assoc, Over.w i]
      exact congr($h2 r) }

private theorem jU_res : letI := algU hU; letI := algU (X := F) (hU.preimage i.left)
    jU (hU.preimage i.left) ≫ i = mapO (resU hU i) ≫ jU hU := by
  ext1
  have := IsAffineOpen.SpecMap_appLE_fromSpec i.left hU (hU.preimage i.left) le_rfl
  rw [Scheme.Hom.appLE_eq_app] at this
  exact this.symm

private theorem resU_surjective : letI := algU hU; letI := algU (X := F) (hU.preimage i.left)
    Function.Surjective (resU hU i) := i.left.app_surjective U hU

end chart

section stalk
variable {X F : Over base} [ModObj Gm X] (i : F ⟶ X) [IsClosedImmersion i.left]
  (hi : FixedPoint Gm X i)
  (HU : ∀ {U : X.left.Opens} (hU : IsAffineOpen U), letI := algU hU;
    letI := algU (X := F) (hU.preimage i.left);
    ∀ (D : Type) [CommRing D] [Algebra ℂ D] (q : Γ(X.left, U) →ₐ[ℂ] D), Function.Surjective q →
      (∀ c, q c = 0 → resU hU i c = 0) →
      (∀ a b, resU hU i a = 0 → resU hU i b = 0 → q (a * b) = 0) →
      FixedPoint Gm X (mapO q ≫ jU hU) → ∀ c, resU hU i c = 0 → q c = 0)
  (t : ℂˣ) (ht : ∀ n : ℤ, n ≠ 0 → t ^ n ≠ 1) (τX : X ⟶ X)
  (hτX : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (x : SpO R ⟶ X),
    act (Units.map (algebraMap ℂ R).toMonoidHom t) x = x ≫ τX)
  (hτi : i ≫ τX = i) (z : F.left) (x : X.left) (h : i.left z = x) (h' : τX.left x = x)

omit [ModObj Gm X] in
private theorem lmap_eg_unit {U : X.left.Opens} (hU : IsAffineOpen U) (hx : x ∈ U)
    (a : X.left.presheaf.stalk x) (ha : lmap i.left z x h a = 0) :
    ∃ s c : Γ(X.left, U), IsUnit (X.left.presheaf.germ U x hx s) ∧ i.left.app U c = 0 ∧
      X.left.presheaf.germ U x hx s * a = X.left.presheaf.germ U x hx c := by
  have hz : z ∈ i.left ⁻¹ᵁ U := by change i.left z ∈ U; rwa [h]
  let M := (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  let _ : Algebra Γ(X.left, U) (X.left.presheaf.stalk x) :=
    (X.left.presheaf.germ U x hx).hom.toAlgebra
  have hl : IsLocalization M (X.left.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨a', b, hb⟩, h1⟩ := IsLocalization.surj M a
  have hbu : IsUnit (X.left.presheaf.germ U x hx b) :=
    IsLocalization.map_units (X.left.presheaf.stalk x) (⟨b, hb⟩ : M)
  have h1' : a * X.left.presheaf.germ U x hx b = X.left.presheaf.germ U x hx a' := h1
  let M' := ((hU.preimage i.left).primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl
  let _ : Algebra Γ(F.left, i.left ⁻¹ᵁ U) (F.left.presheaf.stalk z) :=
    (F.left.presheaf.germ (i.left ⁻¹ᵁ U) z hz).hom.toAlgebra
  have hl' : IsLocalization M' (F.left.presheaf.stalk z) :=
    (hU.preimage i.left).isLocalization_stalk ⟨z, hz⟩
  have h2 : F.left.presheaf.germ (i.left ⁻¹ᵁ U) z hz (i.left.app U a') = 0 := by
    rw [← lmap_germ i.left z x h U hx hz, ← h1', map_mul, ha, zero_mul]
  obtain ⟨⟨s₂, hs₂⟩, h3⟩ := (IsLocalization.map_eq_zero_iff M' (F.left.presheaf.stalk z) _).1 h2
  have hs₂u : IsUnit (F.left.presheaf.germ (i.left ⁻¹ᵁ U) z hz s₂) :=
    IsLocalization.map_units (F.left.presheaf.stalk z) (⟨s₂, hs₂⟩ : M')
  obtain ⟨s₃, rfl⟩ := i.left.app_surjective U hU s₂
  have hs₃u : IsUnit (X.left.presheaf.germ U x hx s₃) := by
    refine isUnit_of_lmap i.left z x h _ ?_
    rw [lmap_germ i.left z x h U hx hz]
    exact hs₂u
  refine ⟨s₃ * b, s₃ * a', ?_, ?_, ?_⟩
  · rw [map_mul]; exact hs₃u.mul hbu
  · rw [map_mul]; exact h3
  · rw [map_mul, map_mul, ← h1']; ring

omit [ModObj Gm X] in
private theorem lmap_chart {U : X.left.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) {R : Type}
    [CommRing R]
    (r : Γ(X.left, U) →+* R) (g : Spec (.of R) ⟶ X.left)
    (hg : g = Spec.map (CommRingCat.ofHom r) ≫ hU.fromSpec) (y : Spec (.of R)) (hy : g y = x)
    (c : Γ(X.left, U)) : lmap g y x hy (X.left.presheaf.germ U x hx c) = gsp y (r c) := by
  subst hg
  refine (lmap_comp (Spec.map (CommRingCat.ofHom r)) hU.fromSpec y _ x rfl hy hy _).symm.trans ?_
  refine (congrArg _ (lmap_fromSpec hU _ x hy hx c)).trans ?_
  exact lmap_spec r y _ rfl c

include hi HU ht hτX hτi in
/-- At a point of the fixed locus, an element of the conormal module which is invariant under a
general point of the torus vanishes. -/
private theorem KBstalk (u : X.left.presheaf.stalk x) (hu : lmap i.left z x h u = 0)
    (h2 : lmap τX.left x x h' u - u ∈ (RingHom.ker (lmap i.left z x h)) ^ 2) :
    u ∈ (RingHom.ker (lmap i.left z x h)) ^ 2 := by
  obtain ⟨U, hU, hx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X.left) (x := x) (U := ⊤) trivial
  have hz : z ∈ i.left ⁻¹ᵁ U := by change i.left z ∈ U; rwa [h]
  let _ := algU hU
  let _ := algU (X := F) (hU.preimage i.left)
  let π := resU hU i
  let J := RingHom.ker (lmap i.left z x h)
  let eg : Γ(X.left, U) →+* X.left.presheaf.stalk x := (X.left.presheaf.germ U x hx).hom
  have hegJ : ∀ c, π c = 0 → eg c ∈ J := by
    intro c hc
    change lmap i.left z x h (X.left.presheaf.germ U x hx c) = 0
    rw [lmap_germ i.left z x h U hx hz]
    exact (congrArg (F.left.presheaf.germ _ z hz) hc).trans (map_zero _)
  obtain ⟨s₁, c, hs₁, hc, hsc⟩ := lmap_eg_unit i z x h hU hx u hu
  obtain ⟨ρ, hρ, -⟩ := exists_coaction (jU hU) i hi (jU (hU.preimage i.left)) π
    (resU_surjective hU i) (jU_res hU i)
  obtain ⟨rt, hrt, -⟩ := exists_act_eval (jU hU) π hρ (AlgHom.id ℂ _)
    (Units.map (algebraMap ℂ (Nb π)).toMonoidHom t)
  rw [mapO_id, Category.id_comp] at hrt
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, (jU (hU.preimage i.left)).left y₀ = z := by
    have := range_jU (hU.preimage i.left)
    exact (this ▸ hz : z ∈ Set.range (jU (hU.preimage i.left)).left)
  let y₁ : Spec (.of (Nb π)) := (mapO (resN π)).left y₀
  let g : Spec (.of (Nb π)) ⟶ X.left := (mapO (mkN π) ≫ jU hU).left
  have hgy : g y₁ = x := by
    have e1 : mapO (resN π) ≫ mapO (mkN π) ≫ jU hU = jU (hU.preimage i.left) ≫ i := by
      rw [← Category.assoc, mapO_comp]
      exact (jU_res hU i).symm
    have e2 := congr($(congrArg Over.Hom.left e1) y₀)
    refine (?_ : g y₁ = _).trans (e2.trans ?_)
    · rfl
    · change i.left ((jU (hU.preimage i.left)).left y₀) = x
      rw [hy₀, h]
  have hL : ∀ a, lmap g y₁ x hgy (eg a) = gsp y₁ (mkN π a) := fun a =>
    lmap_chart x hU hx (mkN π).toRingHom g rfl y₁ hgy a
  have hLt : ∀ a, lmap g y₁ x hgy (lmap τX.left x x h' (eg a)) = gsp y₁ (rt a) := by
    intro a
    have e3 : (mapO (mkN π) ≫ jU hU) ≫ τX = mapO rt ≫ jU hU := by rw [← hτX, hrt]
    have e4 : (g ≫ τX.left) y₁ = x := by
      change τX.left (g y₁) = x
      rw [hgy, h']
    refine (lmap_comp g τX.left y₁ x x hgy h' e4 _).trans ?_
    exact lmap_chart x hU hx rt.toRingHom (g ≫ τX.left) (congrArg Over.Hom.left e3) y₁ e4 a
  have hLJ : J ^ 2 ≤ RingHom.ker (lmap g y₁ x hgy) := by
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨s, c, hs, hc, hsc⟩ := lmap_eg_unit i z x h hU hx a ha
    obtain ⟨s', c', hs', hc', hsc'⟩ := lmap_eg_unit i z x h hU hx b hb
    have e5 : (eg s * eg s') * (a * b) = eg (c * c') := by
      rw [map_mul]
      change _ = X.left.presheaf.germ U x hx c * X.left.presheaf.germ U x hx c'
      rw [← hsc, ← hsc']
      change X.left.presheaf.germ U x hx s * X.left.presheaf.germ U x hx s' * (a * b) = _
      ring
    have e6 : mkN π (c * c') = 0 := by
      rw [mkN_eq_zero, pow_two]
      exact Ideal.mul_mem_mul hc hc'
    have e7 := congrArg (lmap g y₁ x hgy) e5
    rw [hL, e6, map_zero, map_mul] at e7
    exact ((hs.mul hs').map (lmap g y₁ x hgy)).mul_right_eq_zero.1 e7
  have hτJ : ∀ a, lmap τX.left x x h' a - a ∈ J := by
    intro a
    change lmap i.left z x h _ = 0
    have e8 : (i.left ≫ τX.left) z = x := by
      change τX.left (i.left z) = x
      rw [h, h']
    have e8' : i.left ≫ τX.left = i.left := congrArg Over.Hom.left hτi
    rw [map_sub, lmap_comp i.left τX.left z x x h h' e8, lmap_congr e8' z x e8 h, sub_self]
  have hw : gsp y₁ (rt c - mkN π c) = 0 := by
    rw [map_sub, ← hLt, ← hL, ← map_sub]
    refine hLJ ?_
    have e9 : lmap τX.left x x h' (eg c) - eg c =
        (lmap τX.left x x h' (eg s₁) - eg s₁) * lmap τX.left x x h' u +
          eg s₁ * (lmap τX.left x x h' u - u) := by
      rw [show eg c = eg s₁ * u from hsc.symm, map_mul]; ring
    rw [e9]
    refine add_mem ?_ (Ideal.mul_mem_left _ _ h2)
    rw [pow_two]
    refine Ideal.mul_mem_mul (hτJ _) ?_
    have := add_mem (hτJ u) (show u ∈ J from hu)
    rwa [sub_add_cancel] at this
  obtain ⟨s₂', hs₂', h3⟩ := gsp_eq_zero y₁ _ hw
  obtain ⟨s₂, rfl⟩ := Ideal.Quotient.mk_surjective s₂'
  have h4 := KBgeo (jU hU) i hi (jU (hU.preimage i.left)) π (resU_surjective hU i) (jU_res hU i)
    (HU hU) t ht rt hrt c hc s₂ h3
  have hs₂ : IsUnit (eg s₂) := by
    refine isUnit_of_lmap g y₁ x hgy _ ?_
    rw [hL]
    exact hs₂'
  have h5 : eg (s₂ * c) ∈ J ^ 2 := by
    have h6 := Ideal.mem_map_of_mem eg h4
    rw [Ideal.map_pow] at h6
    have hle : (RingHom.ker π.toRingHom).map eg ≤ J := by
      refine Ideal.map_le_iff_le_comap.2 fun a ha => ?_
      exact Ideal.mem_comap.2 (hegJ a ha)
    exact Ideal.pow_right_mono hle 2 h6
  have h7 : eg (s₂ * c) = (eg s₂ * eg s₁) * u := by
    rw [map_mul, show eg c = eg s₁ * u from hsc.symm]; ring
  rw [h7] at h5
  exact (Ideal.unit_mul_mem_iff_mem _ (hs₂.mul hs₁)).1 h5

end stalk

end

/-! ### Translation by a complex point of the torus -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open LaurentPolynomial CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.TorusFixedSchemeModels

/-- The complex point of the torus attached to a nonzero complex number. -/
private def tp (t : ℂˣ) : 𝟙_ (Over base) ⟶ Gm :=
  Over.homMk (Spec.map (CommRingCat.ofHom (evA t).toRingHom)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[T;T⁻¹])) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id, ← CommRingCat.ofHom_comp]
    congr 1
    ext1
    exact RingHom.ext fun r => (evA t).commutes r)

private theorem pt_const {R : Type} [CommRing R] [Algebra ℂ R] (t : ℂˣ) :
    pt (Units.map (algebraMap ℂ R).toMonoidHom t) = toUnit (SpO R) ≫ tp t := by
  ext1
  change Spec.map _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) ≫ Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine laurent_ringHom_ext (fun a => ?_) ?_
  · exact ((evA _).commutes a).trans (congrArg (algebraMap ℂ R) ((evA t).commutes a)).symm
  · change evA _ (T 1) = algebraMap ℂ R (evA t (T 1))
    rw [evA_T, evA_T, zpow_one, zpow_one]
    rfl

variable (t : ℂˣ) (X : Over base)

/-- The section of the projection at a point of the torus. -/
private def sec : X ⟶ Gm ⊗ X := lift (toUnit X ≫ tp t) (𝟙 X)

private theorem sec_snd : sec t X ≫ snd Gm X = 𝟙 X := lift_snd _ _

private theorem sec_fst : sec t X ≫ fst Gm X = toUnit X ≫ tp t := lift_fst _ _

variable {X} {F : Over base} (i : F ⟶ X)

private theorem comp_sec : i ≫ sec t X = sec t F ≫ (Gm ◁ i) := by
  rw [sec, sec, comp_lift, lift_whiskerLeft, Category.comp_id, Category.id_comp,
    ← Category.assoc, toUnit_unique (i ≫ toUnit X) (toUnit F)]

variable (X) [ModObj Gm X]

/-- Translation by a point of the torus. -/
private def tau : X ⟶ X := sec t X ≫ γ[Gm, X]

variable {X}

private theorem act_tau {R : Type} [CommRing R] [Algebra ℂ R] (x : SpO R ⟶ X) :
    act (Units.map (algebraMap ℂ R).toMonoidHom t) x = x ≫ tau t X := by
  rw [act, pt_const, tau, sec, comp_lift_assoc, Category.comp_id, ← Category.assoc x,
    toUnit_unique (x ≫ toUnit X) (toUnit _)]

private theorem fixed_tau (hi : FixedPoint Gm X i) : i ≫ tau t X = i := by
  rw [tau, ← Category.assoc, comp_sec, Category.assoc, hi, ← Category.assoc, sec_snd,
    Category.id_comp]

section component
variable (S : FixedSchemeModel Gm X) (Z : FixedComponent Gm X S)

private theorem mono_fixed {T : Over base} {f f' : T ⟶ S.scheme}
    (h : f ≫ S.inclusion = f' ≫ S.inclusion) :
    f = f' := by
  obtain ⟨g, -, hg⟩ := S.universal T (f ≫ S.inclusion) (fixedReindex Gm X f S.inclusion S.fixed)
  rw [hg f rfl, hg f' h.symm]

private instance instIsClosedImmersionToAmbient : IsClosedImmersion (Z.toAmbient Gm X).left :=
  inferInstanceAs (IsClosedImmersion (Z.inclusion.left ≫ S.inclusion.left))

/-- The universal property of the fixed scheme, in the chart form used for the conormal module. -/
private theorem HU_component {U : X.left.Opens} (hU : IsAffineOpen U) : letI := algU hU;
    letI := algU (X := Z.data.scheme) (hU.preimage (Z.toAmbient Gm X).left);
    ∀ (D : Type) [CommRing D] [Algebra ℂ D] (q : Γ(X.left, U) →ₐ[ℂ] D), Function.Surjective q →
      (∀ c, q c = 0 → resU hU (Z.toAmbient Gm X) c = 0) →
      (∀ a b, resU hU (Z.toAmbient Gm X) a = 0 → resU hU (Z.toAmbient Gm X) b = 0 →
        q (a * b) = 0) →
      FixedPoint Gm X (mapO q ≫ jU hU) → ∀ c, resU hU (Z.toAmbient Gm X) c = 0 → q c = 0 := by
  let _ := algU hU
  let _ := algU (X := Z.data.scheme) (hU.preimage (Z.toAmbient Gm X).left)
  intro D _ _ q hq hk hsq hfix c hc
  let π := resU hU (Z.toAmbient Gm X)
  let jF := jU (X := Z.data.scheme) (hU.preimage (Z.toAmbient Gm X).left)
  have hjF : jF ≫ Z.toAmbient Gm X = mapO π ≫ jU hU := jU_res hU (Z.toAmbient Gm X)
  obtain ⟨f, hf, -⟩ := S.universal _ _ hfix
  let q'' : D →ₐ[ℂ] _ := AlgHom.liftOfSurjective q hq π (fun a ha => hk a ha)
  have hq'' : q''.comp q = π := AlgHom.liftOfSurjective_comp q hq π _
  have hs : Function.Surjective q'' := by
    intro b
    obtain ⟨a, rfl⟩ := resU_surjective hU (Z.toAmbient Gm X) b
    exact ⟨q a, congr($hq'' a)⟩
  have hn : RingHom.ker q''.toRingHom ≤ nilradical D := by
    intro d hd
    obtain ⟨a, rfl⟩ := hq d
    have h1 : π a = 0 := (congr($hq'' a)).symm.trans hd
    refine ⟨2, ?_⟩
    rw [pow_two, ← map_mul]
    exact hsq a a h1 h1
  have hcomp : mapO q'' ≫ f = jF ≫ Z.inclusion := by
    refine mono_fixed S ?_
    rw [Category.assoc, hf, ← Category.assoc, mapO_comp, hq'', Category.assoc]
    exact hjF.symm
  have hr : Set.range f.left ⊆ Set.range Z.inclusion.left := by
    refine range_of_nilpotent q'' hs hn f ?_
    rw [hcomp]
    rintro _ ⟨y, rfl⟩
    exact ⟨jF.left y, rfl⟩
  let f' : SpO D ⟶ Z.data.scheme := Over.homMk (IsOpenImmersion.lift Z.inclusion.left f.left hr) (by
    have h1 : Z.inclusion.left ≫ S.scheme.hom = Z.data.scheme.hom := Over.w Z.inclusion
    rw [← h1, ← Category.assoc, IsOpenImmersion.lift_fac]
    exact Over.w f)
  have hf' : f' ≫ Z.inclusion = f := by
    ext1
    exact IsOpenImmersion.lift_fac _ _ _
  have hf'' : f' ≫ Z.toAmbient Gm X = mapO q ≫ jU hU := by
    rw [← hf, ← hf', Category.assoc]
    rfl
  have hr' : Set.range f'.left ⊆ Set.range jF.left := by
    rw [range_jU]
    rintro _ ⟨y, rfl⟩
    change (Z.toAmbient Gm X).left (f'.left y) ∈ U
    have h2 : (Z.toAmbient Gm X).left (f'.left y) = (mapO q ≫ jU hU).left y :=
      congr($(congrArg Over.Hom.left hf'') y)
    have h3 : (mapO q ≫ jU hU).left y ∈ Set.range (jU hU).left := ⟨(mapO q).left y, rfl⟩
    rw [range_jU] at h3
    rw [h2]
    exact h3
  obtain ⟨r, hr⟩ := exists_gO jF f' hr'
  have h4 : r.comp π = q := by
    refine gO_inj (jU hU) ?_
    rw [← mapO_comp, Category.assoc, ← hjF, ← Category.assoc, ← hr, hf'']
  rw [← h4, AlgHom.comp_apply, show π c = 0 from hc, map_zero]

end component

end

/-! ### Operators on stalks at a fixed point -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry

section sp
variable {W X : Scheme.{0}} (p : W ⟶ X) (s : X ⟶ W) (hs : s ≫ p = 𝟙 X) (x : X) (w : W)
  (hw : s x = w) (hp : p w = x)

include hs in
private theorem lmap_section (a : X.presheaf.stalk x) : lmap s x w hw (lmap p w x hp a) = a := by
  have h : (s ≫ p) x = x := by rw [hs]; rfl
  rw [lmap_comp s p x w x hw hp h, lmap_congr hs x x h rfl]
  exact lmap_id x rfl a

include hs in
private theorem exists_sp (M : X.Modules) :
    ∃ q : (stalkF w).obj ((Scheme.Modules.pullback p).obj M) →+ (stalkF x).obj M,
      (∀ (t : W.presheaf.stalk w) m, q (t • m) = lmap s x w hw t • q m) ∧
        ∀ m, q (pl p w x hp M m) = m :=
  (pl_isExt p w x hp M).lift_semi (lmap s x w hw) (AddMonoidHom.id _) (fun a m => by
    rw [lmap_section p s hs x w hw hp]; rfl)

/-- Specialization of the stalk of a pullback along a section. -/
private def sp (M : X.Modules) :
    (stalkF w).obj ((Scheme.Modules.pullback p).obj M) →+ (stalkF x).obj M :=
  (exists_sp p s hs x w hw hp M).choose

private theorem sp_smul (M : X.Modules) (t : W.presheaf.stalk w) (m) :
    sp p s hs x w hw hp M (t • m) = lmap s x w hw t • sp p s hs x w hw hp M m :=
  (exists_sp p s hs x w hw hp M).choose_spec.1 t m

private theorem sp_pl (M : X.Modules) (m) : sp p s hs x w hw hp M (pl p w x hp M m) = m :=
  (exists_sp p s hs x w hw hp M).choose_spec.2 m

private theorem sp_nat {M N : X.Modules} (φ : M ⟶ N) (m) :
    sp p s hs x w hw hp N ((stalkF w).map ((Scheme.Modules.pullback p).map φ) m) =
      (stalkF x).map φ (sp p s hs x w hw hp M m) := by
  refine (pl_isExt p w x hp M).eq (lmap s x w hw)
    ((sp p s hs x w hw hp N).comp
      ((stalkF w).map ((Scheme.Modules.pullback p).map φ)).hom.toAddMonoidHom)
    (((stalkF x).map φ).hom.toAddMonoidHom.comp (sp p s hs x w hw hp M))
    (fun t n => ?_) (fun t n => ?_) (fun m => ?_) m
  · refine (congrArg (sp p s hs x w hw hp N)
      (map_smul ((stalkF w).map ((Scheme.Modules.pullback p).map φ)).hom t n)).trans ?_
    exact sp_smul p s hs x w hw hp N t _
  · refine (congrArg ((stalkF x).map φ).hom (sp_smul p s hs x w hw hp M t n)).trans ?_
    exact map_smul _ _ _
  · refine (congrArg (sp p s hs x w hw hp N) (pl_naturality p w x hp φ m).symm).trans ?_
    refine (sp_pl p s hs x w hw hp N _).trans ?_
    exact congrArg ((stalkF x).map φ).hom (sp_pl p s hs x w hw hp M m).symm

end sp

section act
variable {W X F : Scheme.{0}} (a p : W ⟶ X) (s : X ⟶ W) (hs : s ≫ p = 𝟙 X) (i : F ⟶ X)
  (z : F) (x : X) (w : W) (hz : i z = x) (hw : s x = w) (hp : p w = x) (ha : a w = x)
  (hi : i ≫ s ≫ a = i)

include hi in
private theorem lmap_fix (r : X.presheaf.stalk x) :
    lmap i z x hz (lmap s x w hw (lmap a w x ha r)) = lmap i z x hz r := by
  have h1 : (s ≫ a) x = x := by change a (s x) = x; rw [hw, ha]
  have h2 : (i ≫ s ≫ a) z = x := by change (s ≫ a) (i z) = x; rw [hz, h1]
  rw [lmap_comp s a x w x hw ha h1, lmap_comp i (s ≫ a) z x x hz h1 h2, lmap_congr hi z x h2 hz]

include hi in
/-- The operator of a point of the torus on the restriction to the fixed locus. -/
private theorem exists_op {M : X.Modules} (S : (Scheme.Modules.pullback a).obj M ⟶
      (Scheme.Modules.pullback p).obj M) :
    ∃ T : (stalkF z).obj ((Scheme.Modules.pullback i).obj M) →ₗ[F.presheaf.stalk z]
        (stalkF z).obj ((Scheme.Modules.pullback i).obj M),
      ∀ m, T (pl i z x hz M m) =
        pl i z x hz M (sp p s hs x w hw hp M ((stalkF w).map S (pl a w x ha M m))) := by
  refine (pl_isExt i z x hz M).lift _ ((pl i z x hz M).toAddMonoidHom.comp
    ((sp p s hs x w hw hp M).comp (((stalkF w).map S).hom.toAddMonoidHom.comp
      (pl a w x ha M).toAddMonoidHom))) (fun r m => ?_)
  change pl i z x hz M (sp p s hs x w hw hp M (((stalkF w).map S).hom (pl a w x ha M (r • m)))) =
    lmap i z x hz r • pl i z x hz M (sp p s hs x w hw hp M (((stalkF w).map S).hom
      (pl a w x ha M m)))
  rw [(pl a w x ha M).map_smulₛₗ, map_smul, sp_smul, (pl i z x hz M).map_smulₛₗ,
    lmap_fix a s i z x w hz hw ha hi]

/-- The operator of a point of the torus. -/
private def opT {M : X.Modules} (S : (Scheme.Modules.pullback a).obj M ⟶
      (Scheme.Modules.pullback p).obj M) :
    (stalkF z).obj ((Scheme.Modules.pullback i).obj M) →ₗ[F.presheaf.stalk z]
        (stalkF z).obj ((Scheme.Modules.pullback i).obj M) :=
  (exists_op a p s hs i z x w hz hw hp ha hi S).choose

private theorem opT_pl {M : X.Modules} (S : (Scheme.Modules.pullback a).obj M ⟶
      (Scheme.Modules.pullback p).obj M) (m) :
    opT a p s hs i z x w hz hw hp ha hi S (pl i z x hz M m) =
      pl i z x hz M (sp p s hs x w hw hp M ((stalkF w).map S (pl a w x ha M m))) :=
  (exists_op a p s hs i z x w hz hw hp ha hi S).choose_spec m

private theorem opT_nat {M N : X.Modules} (S : (Scheme.Modules.pullback a).obj M ⟶
      (Scheme.Modules.pullback p).obj M) (S' : (Scheme.Modules.pullback a).obj N ⟶
      (Scheme.Modules.pullback p).obj N) (φ : M ⟶ N)
    (h : (Scheme.Modules.pullback a).map φ ≫ S' = S ≫ (Scheme.Modules.pullback p).map φ) (m) :
    opT a p s hs i z x w hz hw hp ha hi S'
        ((stalkF z).map ((Scheme.Modules.pullback i).map φ) m) =
      (stalkF z).map ((Scheme.Modules.pullback i).map φ)
        (opT a p s hs i z x w hz hw hp ha hi S m) := by
  refine (pl_isExt i z x hz M).eqL
    ((opT a p s hs i z x w hz hw hp ha hi S').comp
      ((stalkF z).map ((Scheme.Modules.pullback i).map φ)).hom)
    (((stalkF z).map ((Scheme.Modules.pullback i).map φ)).hom.comp
      (opT a p s hs i z x w hz hw hp ha hi S)) (fun m => ?_) m
  change opT a p s hs i z x w hz hw hp ha hi S' (((stalkF z).map
    ((Scheme.Modules.pullback i).map φ)).hom (pl i z x hz M m)) =
    ((stalkF z).map ((Scheme.Modules.pullback i).map φ)).hom
      (opT a p s hs i z x w hz hw hp ha hi S (pl i z x hz M m))
  rw [opT_pl]
  refine (congrArg (opT a p s hs i z x w hz hw hp ha hi S')
    (pl_naturality i z x hz φ m).symm).trans ?_
  rw [opT_pl]
  refine Eq.trans ?_ (pl_naturality i z x hz φ _)
  congr 1
  refine Eq.trans ?_ (sp_nat p s hs x w hw hp φ _)
  congr 1
  refine (congrArg ((stalkF w).map S').hom (pl_naturality a w x ha φ m)).trans ?_
  have h2 := congrArg (stalkF w).map h
  rw [Functor.map_comp, Functor.map_comp] at h2
  exact congr($h2 _)

end act

end

/-! ### The operator of a linearization -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open LaurentPolynomial CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.TorusFixedSchemeModels
open MathlibExt.AlgebraicGeometry.LinearizedLineBundles

private theorem stalk_scalarEnd (Y : Scheme.{0}) (E : Y.Modules) (r : Γ(Y, ⊤)) (y : Y)
    (m : (stalkF y).obj E) :
    (stalkF y).map (scalarEnd Y E r) m = Y.presheaf.germ ⊤ y trivial r • m := by
  obtain ⟨U, hU, s, rfl⟩ := E.presheaf.exists_germ_eq m
  refine (germ_map y (scalarEnd Y E r) U hU s).trans ?_
  have h1 : Y.presheaf.germ ⊤ y trivial r =
      Y.presheaf.germ U y hU (Y.presheaf.map (homOfLE le_top).op r) :=
    (Y.presheaf.germ_res_apply (homOfLE le_top) y hU r).symm
  rw [h1]
  exact Scheme.Modules.germ_smul E y U hU _ s

variable {X F : Over base} [ModObj Gm X] (t : ℂˣ) (i : F ⟶ X) (hi : FixedPoint Gm X i)
  (z : F.left) (x : X.left) (w : (Gm ⊗ X).left) (v : (Gm ⊗ F).left) (hz : i.left z = x)
  (hw : (sec t X).left x = w) (hv : (sec t F).left z = v)
  (hp : (projection Gm X) w = x) (ha : (action Gm X) w = x) (hvp : (snd Gm F).left v = z)
  (hvw : (Gm ◁ i).left v = w)

omit [ModObj Gm X] in
private theorem secX_left : (sec t X).left ≫ projection Gm X = 𝟙 X.left :=
  congrArg Over.Hom.left (sec_snd t X)

private theorem secF_left : (sec t F).left ≫ (snd Gm F).left = 𝟙 F.left :=
  congrArg Over.Hom.left (sec_snd t F)

include hi in
private theorem fix_left : i.left ≫ (sec t X).left ≫ action Gm X = i.left :=
  congrArg Over.Hom.left (fixed_tau t i hi)

private theorem stalk_comp_apply {Y : Scheme.{0}} (y : Y) {M N K : Y.Modules} (f : M ⟶ N)
    (g : N ⟶ K) (m) :
    (stalkF y).map (f ≫ g) m = (stalkF y).map g ((stalkF y).map f m) := by
  rw [Functor.map_comp]; rfl

/-- The second half of the fixed comparison. -/
private def fixR (N : X.left.Modules) : (Scheme.Modules.pullback (Gm ◁ i).left).obj
      ((Scheme.Modules.pullback (projection Gm X)).obj N) ⟶
    (Scheme.Modules.pullback (snd Gm F).left).obj ((Scheme.Modules.pullback i.left).obj N) :=
  (Scheme.Modules.pullbackComp (Gm ◁ i).left (projection Gm X)).hom.app N ≫
    (Scheme.Modules.pullbackCongr (congrArg Over.Hom.left (whiskerLeft_snd Gm i))).hom.app N ≫
    (Scheme.Modules.pullbackComp (snd Gm F).left i.left).inv.app N

omit [ModObj Gm X] in
private theorem fixR_pl (N : X.left.Modules) (m : (stalkF x).obj N) :
    (stalkF v).map (fixR i N) (pl (Gm ◁ i).left v w hvw _ (pl (projection Gm X) w x hp N m)) =
      pl (snd Gm F).left v z hvp _ (pl i.left z x hz N m) := by
  have h1 : ((Gm ◁ i).left ≫ projection Gm X) v = x := by
    change (projection Gm X) ((Gm ◁ i).left v) = x; rw [hvw, hp]
  have h2 : ((snd Gm F).left ≫ i.left) v = x := by
    change i.left ((snd Gm F).left v) = x; rw [hvp, hz]
  rw [fixR, stalk_comp_apply, stalk_comp_apply]
  refine (congrArg _ (congrArg _
    (pl_comp (Gm ◁ i).left (projection Gm X) v w x hvw hp h1 N m))).trans ?_
  refine (congrArg _
    (pl_congr (congrArg Over.Hom.left (whiskerLeft_snd Gm i)) v x h1 h2 N m)).trans ?_
  exact pl_comp_inv (snd Gm F).left i.left v z x hvp hz h2 N m

omit [ModObj Gm X] in
private theorem sp_fixR (N : X.left.Modules)
    (y : (stalkF w).obj ((Scheme.Modules.pullback (projection Gm X)).obj N)) :
    sp (snd Gm F).left (sec t F).left (secF_left t) z v hv hvp _
        ((stalkF v).map (fixR i N) (pl (Gm ◁ i).left v w hvw _ y)) =
      pl i.left z x hz N (sp (projection Gm X) (sec t X).left (secX_left t) x w hw hp N y) := by
  have hring : ∀ r, lmap (sec t F).left z v hv (lmap (Gm ◁ i).left v w hvw r) =
      lmap i.left z x hz (lmap (sec t X).left x w hw r) := by
    intro r
    have h0 : (sec t F).left ≫ (Gm ◁ i).left = i.left ≫ (sec t X).left :=
      (congrArg Over.Hom.left (comp_sec t i)).symm
    have h1 : ((sec t F).left ≫ (Gm ◁ i).left) z = w := by
      change (Gm ◁ i).left ((sec t F).left z) = w; rw [hv, hvw]
    have h2 : (i.left ≫ (sec t X).left) z = w := by
      change (sec t X).left (i.left z) = w; rw [hz, hw]
    rw [lmap_comp _ _ z v w hv hvw h1, lmap_comp _ _ z x w hz hw h2, lmap_congr h0 z w h1 h2]
  refine (pl_isExt (projection Gm X) w x hp N).eq
    ((lmap i.left z x hz).comp (lmap (sec t X).left x w hw))
    ((sp (snd Gm F).left (sec t F).left (secF_left t) z v hv hvp _).comp
      (((stalkF v).map (fixR i N)).hom.toAddMonoidHom.comp
        (pl (Gm ◁ i).left v w hvw _).toAddMonoidHom))
    ((pl i.left z x hz N).toAddMonoidHom.comp
      (sp (projection Gm X) (sec t X).left (secX_left t) x w hw hp N))
    (fun r y => ?_) (fun r y => ?_) (fun m => ?_) y
  · change sp _ _ _ z v hv hvp _ (((stalkF v).map (fixR i N)).hom
      (pl (Gm ◁ i).left v w hvw _ (r • y))) = _ • sp _ _ _ z v hv hvp _
        (((stalkF v).map (fixR i N)).hom (pl (Gm ◁ i).left v w hvw _ y))
    rw [(pl (Gm ◁ i).left v w hvw _).map_smulₛₗ, map_smul, sp_smul, hring]
    rfl
  · change pl i.left z x hz N (sp _ _ _ x w hw hp N (r • y)) = _ • pl i.left z x hz N
      (sp _ _ _ x w hw hp N y)
    rw [sp_smul, (pl i.left z x hz N).map_smulₛₗ]
    rfl
  · refine (congrArg (sp _ _ _ z v hv hvp _) (fixR_pl i z x w v hz hp hvp hvw N m)).trans ?_
    rw [sp_pl]
    exact congrArg (pl i.left z x hz N) (sp_pl _ _ _ x w hw hp N m).symm

include hvw in
/-- The point operator is computed by the fixed comparison. -/
private theorem opT_fixed {N : X.left.Modules} (A : Linearization Gm X N)
    (n : (stalkF z).obj ((Scheme.Modules.pullback i.left).obj N)) :
    opT (action Gm X) (projection Gm X) (sec t X).left (secX_left t) i.left z x w hz hw hp ha
        (fix_left t i hi) A.comparison.hom n =
      sp (snd Gm F).left (sec t F).left (secF_left t) z v hv hvp _
        ((stalkF v).map (fixedComparison A i hi).hom (pl (snd Gm F).left v z hvp _ n)) := by
  refine (pl_isExt i.left z x hz N).eq (RingHom.id _)
    (opT (action Gm X) (projection Gm X) (sec t X).left (secX_left t) i.left z x w hz hw hp ha
        (fix_left t i hi) A.comparison.hom).toAddMonoidHom
    ((sp (snd Gm F).left (sec t F).left (secF_left t) z v hv hvp _).comp
      (((stalkF v).map (fixedComparison A i hi).hom).hom.toAddMonoidHom.comp
        (pl (snd Gm F).left v z hvp _).toAddMonoidHom))
    (fun r y => map_smul (opT (action Gm X) (projection Gm X) (sec t X).left (secX_left t) i.left
      z x w hz hw hp ha (fix_left t i hi) A.comparison.hom) r y) (fun r y => ?_) (fun m => ?_) n
  · change sp _ _ _ z v hv hvp _ (((stalkF v).map (fixedComparison A i hi).hom).hom
      (pl (snd Gm F).left v z hvp _ (r • y))) = r • sp _ _ _ z v hv hvp _
        (((stalkF v).map (fixedComparison A i hi).hom).hom (pl (snd Gm F).left v z hvp _ y))
    rw [(pl (snd Gm F).left v z hvp _).map_smulₛₗ, map_smul, sp_smul,
      lmap_section _ _ (secF_left t) z v hv hvp]
  · change opT _ _ _ _ _ z x w hz hw hp ha _ A.comparison.hom (pl i.left z x hz N m) =
      sp _ _ _ z v hv hvp _ ((stalkF v).map (fixedComparison A i hi).hom
        (pl (snd Gm F).left v z hvp _ (pl i.left z x hz N m)))
    rw [opT_pl, ← sp_fixR t i z x w v hz hw hv hp hvp hvw]
    congr 1
    have h1 : ((snd Gm F).left ≫ i.left) v = x := by
      change i.left ((snd Gm F).left v) = x; rw [hvp, hz]
    have h2 : ((Gm ◁ i).left ≫ action Gm X) v = x := by
      change (action Gm X) ((Gm ◁ i).left v) = x; rw [hvw, ha]
    have hF : (fixedComparison A i hi).hom =
        (Scheme.Modules.pullbackComp (snd Gm F).left i.left).hom.app N ≫
        (Scheme.Modules.pullbackCongr (congrArg Over.Hom.left hi).symm).hom.app N ≫
        (Scheme.Modules.pullbackComp (Gm ◁ i).left (action Gm X)).inv.app N ≫
        (Scheme.Modules.pullback (Gm ◁ i).left).map A.comparison.hom ≫ fixR i N := rfl
    rw [hF, stalk_comp_apply, stalk_comp_apply, stalk_comp_apply, stalk_comp_apply]
    congr 1
    refine Eq.trans (pl_naturality (Gm ◁ i).left v w hvw A.comparison.hom _) ?_
    congr 1
    refine Eq.symm ?_
    refine (congrArg _ (congrArg _ (pl_comp (snd Gm F).left i.left v z x hvp hz h1 N m))).trans ?_
    refine (congrArg _ (pl_congr (congrArg Over.Hom.left hi).symm v x h1 h2 N m)).trans ?_
    exact pl_comp_inv (Gm ◁ i).left (action Gm X) v w x hvw ha h2 N m

end

/-! ### Equivariance in terms of naive cotangent complexes -/

section

variable {A O : Type} [CommRing A] [CommRing O] {α π : A →+* O} {σ : O →+* A}
  {P1 P0 N1 N0 M1 M0 : Type} [AddCommGroup P1] [AddCommGroup P0] [AddCommGroup N1]
  [AddCommGroup N0] [AddCommGroup M1] [AddCommGroup M0] [Module A P1] [Module A P0]
  [Module O N1] [Module O N0] [Module O M1] [Module O M0]
  {ia1 : P1 →+ N1} {ia0 : P0 →+ N0} (hia1 : IsExt α ia1) (hia0 : IsExt α ia0)
  {ip1 : P1 →+ M1} {ip0 : P0 →+ M0} (hip1 : IsExt π ip1) (hip0 : IsExt π ip0)
  {dP : P1 →ₗ[A] P0} {dN : N1 →ₗ[O] N0} {dM : M1 →ₗ[O] M0}
  (hdN : ∀ e, dN (ia1 e) = ia0 (dP e)) (hdM : ∀ e, dM (ip1 e) = ip0 (dP e))
  {Sm1 : N1 →ₗ[O] M1} {Sm0 : N0 →ₗ[O] M0} (hSm : ∀ n, dM (Sm1 n) = Sm0 (dN n))
  {K2 K1 K0 L2 L1 L0 : Type} [AddCommGroup K2] [AddCommGroup K1] [AddCommGroup K0]
  [AddCommGroup L2] [AddCommGroup L1] [AddCommGroup L0] [Module A K2] [Module A K1] [Module A K0]
  [Module A L2] [Module A L1] [Module A L0]
  {d1 : K1 →ₗ[A] K0} {e2 : L2 →ₗ[A] L1} {e1 : L1 →ₗ[A] L0}
  {u1 : K1 →ₗ[A] L1} {u0 : K0 →ₗ[A] L0}
  {K2' K1' K0' L2' L1' L0' : Type} [AddCommGroup K2'] [AddCommGroup K1'] [AddCommGroup K0']
  [AddCommGroup L2'] [AddCommGroup L1'] [AddCommGroup L0'] [Module O K2'] [Module O K1']
  [Module O K0'] [Module O L2'] [Module O L1'] [Module O L0']
  {d2' : K2' →ₗ[O] K1'} {d1' : K1' →ₗ[O] K0'} {e2' : L2' →ₗ[O] L1'} {e1' : L1' →ₗ[O] L0'}
  {u1' : K1' →ₗ[O] L1'} {u0' : K0' →ₗ[O] L0'} (hu' : GoodMap d2' d1' e2' e1' u1' u0')
  {κa2 κp2 : L2 →+ L2'} {κa1 κp1 : L1 →+ L1'} {κa0 κp0 : L0 →+ L0'}
  {sa1 sp1 : K1 →+ K1'} {sa0 sp0 : K0 →+ K0'}
  (hsa : SqMaps α d1 e2 e1 u1 u0 d1' e2' e1' u1' u0' κa2 κa1 κa0 sa1 sa0)
  (hsp : SqMaps π d1 e2 e1 u1 u0 d1' e2' e1' u1' u0' κp2 κp1 κp0 sp1 sp0)
  {ψ1 : P1 →ₗ[A] L1} {ψ0 : P0 →ₗ[A] L0} {b1 : P1 →ₗ[A] K1} {b0 : P0 →ₗ[A] K0}
  {h0 : P0 →ₗ[A] L1} {h1 : P1 →ₗ[A] L2} (hb : ∀ p, d1 (b1 p) = b0 (dP p))
  (hb0 : ∀ p, ψ0 p = u0 (b0 p) + e1 (h0 p))
  (hb1 : ∀ p, ψ1 p = u1 (b1 p) + h0 (dP p) + e2 (h1 p))
  {a1 : N1 →ₗ[O] L1'} {a0 : N0 →ₗ[O] L0'} (ha1 : ∀ e, a1 (ia1 e) = κa1 (ψ1 e))
  (ha0 : ∀ e, a0 (ia0 e) = κa0 (ψ0 e))
  {p1 : M1 →ₗ[O] L1'} {p0 : M0 →ₗ[O] L0'} (hp1 : ∀ e, p1 (ip1 e) = κp1 (ψ1 e))
  (hp0 : ∀ e, p0 (ip0 e) = κp0 (ψ0 e))
  {g0 : N0 →ₗ[O] L1'} {g1 : N1 →ₗ[O] L2'}
  (hg0 : ∀ n, a0 n = p0 (Sm0 n) + e1' (g0 n))
  (hg1 : ∀ n, a1 n = p1 (Sm1 n) + g0 (dN n) + e2' (g1 n))
  [Module.Projective O N1] [Module.Projective O N0]

include hia1 hia0 hip1 hip0 hdN hdM hSm hu' hsa hsp hb hb0 hb1 ha1 ha0 hp1 hp0 hg0 hg1 in
/-- The equivariance homotopy, transported to the resolutions. -/
private theorem eqv_null : ∃ (ca1 : N1 →ₗ[O] K1') (ca0 : N0 →ₗ[O] K0') (cp1 : M1 →ₗ[O] K1')
    (cp0 : M0 →ₗ[O] K0') (G0 : N0 →ₗ[O] K1') (G1 : N1 →ₗ[O] K2'),
    (∀ e, ca1 (ia1 e) = sa1 (b1 e)) ∧ (∀ e, ca0 (ia0 e) = sa0 (b0 e)) ∧
    (∀ e, cp1 (ip1 e) = sp1 (b1 e)) ∧ (∀ e, cp0 (ip0 e) = sp0 (b0 e)) ∧
    (∀ n, ca0 n = cp0 (Sm0 n) + d1' (G0 n)) ∧
      ∀ n, ca1 n = cp1 (Sm1 n) + G0 (dN n) + d2' (G1 n) := by
  obtain ⟨ca1, ca0, ga0, ga1, h1a, h0a, hda, hga0, hga1⟩ :=
    ext_lift hia1 hia0 hdN hsa hb hb0 hb1 ha1 ha0
  obtain ⟨cp1, cp0, gp0, gp1, h1p, h0p, hdp, hgp0, hgp1⟩ :=
    ext_lift hip1 hip0 hdM hsp hb hb0 hb1 hp1 hp0
  obtain ⟨G0, G1, hG0, hG1⟩ := hu'.null dN (ca1 - cp1.comp Sm1) (ca0 - cp0.comp Sm0) (fun n => by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        map_sub, hda, hdp, hSm])
    (g0 + gp0.comp Sm0 - ga0) (g1 + gp1.comp Sm1 - ga1) (fun n => by
      have h1 := hg0 n
      rw [hga0, hgp0] at h1
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add]
      rw [← sub_eq_zero] at h1 ⊢
      rw [← h1]; abel) (fun n => by
      have h1 := hg1 n
      rw [hga1, hgp1, hSm] at h1
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add]
      rw [← sub_eq_zero] at h1 ⊢
      rw [← h1]; abel)
  refine ⟨ca1, ca0, cp1, cp0, G0, G1, h1a, h0a, h1p, h0p, fun n => ?_, fun n => ?_⟩
  · rw [← hG0]; simp
  · rw [add_assoc, ← hG1]; simp

variable {V1 V0 : Type} [AddCommGroup V1] [AddCommGroup V0] [Module A V1] [Module A V0]
  {cot : V1 →ₗ[A] V0} {v1' : K1' →+ V1} {v0' : K0' →+ V0}
  (sv1 : ∀ (t : O) (k : K1'), v1' (t • k) = σ t • v1' k)
  (sv0 : ∀ (t : O) (k : K0'), v0' (t • k) = σ t • v0' k)
  (hv' : ∀ k, cot (v1' k) = v0' (d1' k)) (hv2 : ∀ k, v1' (d2' k) = 0)
  {vX1 : K1 →ₗ[A] V1} {vX0 : K0 →ₗ[A] V0} {Tw1 : V1 →+ V1} {Tw0 : V0 →+ V0}
  {Ka Kp : K0 →+ V1} (sKa : ∀ (a : A) (k : K0), Ka (a • k) = σ (α a) • Ka k)
  (sKp : ∀ (a : A) (k : K0), Kp (a • k) = a • Kp k)
  (hKa1 : ∀ k, v1' (sa1 k) = Tw1 (vX1 k) + Ka (d1 k))
  (hKa0 : ∀ k, v0' (sa0 k) = Tw0 (vX0 k) + cot (Ka k))
  (hKp1 : ∀ k, v1' (sp1 k) = vX1 k + Kp (d1 k))
  (hKp0 : ∀ k, v0' (sp0 k) = vX0 k + cot (Kp k))
  {q1 : M1 →+ P1} {q0 : M0 →+ P0} (sq1 : ∀ (t : O) (m : M1), q1 (t • m) = σ t • q1 m)
  (sq0 : ∀ (t : O) (m : M0), q0 (t • m) = σ t • q0 m) (hq1 : ∀ e, q1 (ip1 e) = e)
  (hq0 : ∀ e, q0 (ip0 e) = e)

include hia1 hia0 hip1 hip0 hdN hdM hSm hu' hsa hsp hb hb0 hb1 ha1 ha0 hp1 hp0 hg0 hg1
  sv1 sv0 hv' hv2 sKa sKp hKa1 hKa0 hKp1 hKp0 sq1 sq0 hq1 hq0 in
/-- The equivariance relation at the level of naive complexes. -/
private theorem eqv_core : ∃ H' : P0 →+ V1, (∀ a p, H' (a • p) = σ (α a) • H' p) ∧
    (∀ e, Tw1 (vX1 (b1 e)) = vX1 (b1 (q1 (Sm1 (ia1 e)))) + H' (dP e)) ∧
    ∀ p, Tw0 (vX0 (b0 p)) = vX0 (b0 (q0 (Sm0 (ia0 p)))) + cot (H' p) := by
  obtain ⟨ca1, ca0, cp1, cp0, G0, G1, h1a, h0a, h1p, h0p, hG0, hG1⟩ := eqv_null hia1 hia0 hip1 hip0
    hdN hdM hSm hu' hsa hsp hb hb0 hb1 ha1 ha0 hp1 hp0 hg0 hg1
  have hqd : ∀ m, dP (q1 m) = q0 (dM m) := by
    refine hip1.eq σ (dP.toAddMonoidHom.comp q1) (q0.comp dM.toAddMonoidHom) (fun t n => ?_)
      (fun t n => ?_) (fun e => ?_)
    · change dP (q1 (t • n)) = σ t • dP (q1 n); rw [sq1, map_smul]
    · change q0 (dM (t • n)) = σ t • q0 (dM n); rw [map_smul, sq0]
    · change dP (q1 (ip1 e)) = q0 (dM (ip1 e)); rw [hq1, hdM, hq0]
  have hc1 : ∀ m, v1' (cp1 m) = vX1 (b1 (q1 m)) + Kp (d1 (b1 (q1 m))) := by
    refine hip1.eq σ (v1'.comp cp1.toAddMonoidHom)
      ((vX1.toAddMonoidHom + Kp.comp d1.toAddMonoidHom).comp (b1.toAddMonoidHom.comp q1))
      (fun t n => ?_) (fun t n => ?_) (fun e => ?_)
    · change v1' (cp1 (t • n)) = σ t • v1' (cp1 n); rw [map_smul, sv1]
    · change vX1 (b1 (q1 (t • n))) + Kp (d1 (b1 (q1 (t • n)))) =
        σ t • (vX1 (b1 (q1 n)) + Kp (d1 (b1 (q1 n))))
      rw [sq1, map_smul, map_smul, map_smul, sKp, smul_add]
    · change v1' (cp1 (ip1 e)) = vX1 (b1 (q1 (ip1 e))) + Kp (d1 (b1 (q1 (ip1 e))))
      rw [hq1, h1p, hKp1]
  have hc0 : ∀ m, v0' (cp0 m) = vX0 (b0 (q0 m)) + cot (Kp (b0 (q0 m))) := by
    refine hip0.eq σ (v0'.comp cp0.toAddMonoidHom)
      ((vX0.toAddMonoidHom + cot.toAddMonoidHom.comp Kp).comp (b0.toAddMonoidHom.comp q0))
      (fun t n => ?_) (fun t n => ?_) (fun e => ?_)
    · change v0' (cp0 (t • n)) = σ t • v0' (cp0 n); rw [map_smul, sv0]
    · change vX0 (b0 (q0 (t • n))) + cot (Kp (b0 (q0 (t • n)))) =
        σ t • (vX0 (b0 (q0 n)) + cot (Kp (b0 (q0 n))))
      rw [sq0, map_smul, map_smul, sKp, map_smul, smul_add]
    · change v0' (cp0 (ip0 e)) = vX0 (b0 (q0 (ip0 e))) + cot (Kp (b0 (q0 (ip0 e))))
      rw [hq0, h0p, hKp0]
  let H' : P0 →+ V1 := v1'.comp (G0.toAddMonoidHom.comp ia0) - Ka.comp b0.toAddMonoidHom +
    Kp.comp (b0.toAddMonoidHom.comp (q0.comp (Sm0.toAddMonoidHom.comp ia0)))
  have hH' : ∀ p, H' p = v1' (G0 (ia0 p)) - Ka (b0 p) + Kp (b0 (q0 (Sm0 (ia0 p)))) := fun p => rfl
  refine ⟨H', fun a p => ?_, fun e => ?_, fun p => ?_⟩
  · rw [hH', hH', hia0.semi, map_smul, sv1, map_smul, sKa, map_smul, sq0, map_smul, sKp, smul_add,
      smul_sub]
  · have h1 := congrArg v1' (hG1 (ia1 e))
    rw [h1a, hKa1, map_add, map_add, hc1, hv2, hb, hb, hdN, hqd, hSm, hdN] at h1
    rw [hH']
    rw [← sub_eq_zero] at h1 ⊢
    rw [← h1]; abel
  · have h1 := congrArg v0' (hG0 (ia0 p))
    rw [h0a, hKa0, map_add, hc0, ← hv'] at h1
    rw [hH', map_add, map_sub]
    rw [← sub_eq_zero] at h1 ⊢
    rw [← h1]; abel

end

/-! ### Fixed parts in terms of naive cotangent complexes -/

section

variable {A O : Type} [CommRing A] [CommRing O] {ρ : A →+* O}
  {P1 P0 N1 N0 : Type} [AddCommGroup P1] [AddCommGroup P0] [AddCommGroup N1]
  [AddCommGroup N0] [Module A P1] [Module A P0] [Module O N1] [Module O N0]
  {ι1 : P1 →+ N1} {ι0 : P0 →+ N0} (hι1 : IsExt ρ ι1) (hι0 : IsExt ρ ι0)
  {dP : P1 →ₗ[A] P0} {dN : N1 →ₗ[O] N0} (hd : ∀ e, dN (ι1 e) = ι0 (dP e))
  {K1 K0 L2 L1 L0 : Type} [AddCommGroup K1] [AddCommGroup K0]
  [AddCommGroup L2] [AddCommGroup L1] [AddCommGroup L0] [Module A K1] [Module A K0]
  [Module A L2] [Module A L1] [Module A L0]
  {d1 : K1 →ₗ[A] K0} {e2 : L2 →ₗ[A] L1} {e1 : L1 →ₗ[A] L0}
  {u1 : K1 →ₗ[A] L1} {u0 : K0 →ₗ[A] L0}
  {K2' K1' K0' L2' L1' L0' : Type} [AddCommGroup K2'] [AddCommGroup K1'] [AddCommGroup K0']
  [AddCommGroup L2'] [AddCommGroup L1'] [AddCommGroup L0'] [Module O K2'] [Module O K1']
  [Module O K0'] [Module O L2'] [Module O L1'] [Module O L0']
  {d2' : K2' →ₗ[O] K1'} {d1' : K1' →ₗ[O] K0'} {e2' : L2' →ₗ[O] L1'} {e1' : L1' →ₗ[O] L0'}
  {u1' : K1' →ₗ[O] L1'} {u0' : K0' →ₗ[O] L0'} (hu' : GoodMap d2' d1' e2' e1' u1' u0')
  {κ2 : L2 →+ L2'} {κ1 : L1 →+ L1'} {κ0 : L0 →+ L0'} {s1 : K1 →+ K1'} {s0 : K0 →+ K0'}
  (hs : SqMaps ρ d1 e2 e1 u1 u0 d1' e2' e1' u1' u0' κ2 κ1 κ0 s1 s0)
  {ψ1 : P1 →ₗ[A] L1} {ψ0 : P0 →ₗ[A] L0} {b1 : P1 →ₗ[A] K1} {b0 : P0 →ₗ[A] K0}
  {h0 : P0 →ₗ[A] L1} {h1 : P1 →ₗ[A] L2} (hb : ∀ p, d1 (b1 p) = b0 (dP p))
  (hb0 : ∀ p, ψ0 p = u0 (b0 p) + e1 (h0 p))
  (hb1 : ∀ p, ψ1 p = u1 (b1 p) + h0 (dP p) + e2 (h1 p))
  {a1 : N1 →ₗ[O] L1'} {a0 : N0 →ₗ[O] L0'} (ha1 : ∀ e, a1 (ι1 e) = κ1 (ψ1 e))
  (ha0 : ∀ e, a0 (ι0 e) = κ0 (ψ0 e))
  {V1 V0 : Type} [AddCommGroup V1] [AddCommGroup V0] [Module O V1] [Module O V0]
  {c1 : V1 →ₗ[O] V0} {v1 : K1' →ₗ[O] V1} {v0 : K0' →ₗ[O] V0}
  (hv : GoodMap d2' d1' (0 : PUnit.{1} →ₗ[O] V1) c1 v1 v0)
  {t1 : N1 →ₗ[O] V1} {t0 : N0 →ₗ[O] V0} {jv1 : K1 →+ V1} {jv0 : K0 →+ V0}
  (ht1 : ∀ e, t1 (ι1 e) = jv1 (b1 e)) (ht0 : ∀ e, t0 (ι0 e) = jv0 (b0 e))
  {KF : K0 →+ V1} (sKF : ∀ (a : A) (k : K0), KF (a • k) = ρ a • KF k)
  (hKF1 : ∀ k, v1 (s1 k) = jv1 k + KF (d1 k)) (hKF0 : ∀ k, v0 (s0 k) = jv0 k + c1 (KF k))
  {F1 : N1 → Prop} {F0 : N0 → Prop}
  (Fa : ∀ m, c1 m = 0 → ∃ q, F1 q ∧ dN q = 0 ∧ t1 q = m)
  (Fb : ∀ q, F0 q → (∃ m, t0 q = c1 m) → ∃ e, F1 e ∧ dN e = q)
  (Fc : ∀ y, ∃ q, F0 q ∧ ∃ m, y - t0 q = c1 m)

include hι1 hι0 hd hu' hs hb hb0 hb1 ha1 ha0 hv ht1 ht0 sKF hKF1 hKF0 Fa Fb Fc in
/-- The three weight-zero statements, transported to the cotangent complex. -/
private theorem fix_core : (∀ c, e1' c = 0 → ∃ q, F1 q ∧ dN q = 0 ∧ ∃ l, c = a1 q + e2' l) ∧
    (∀ q, F0 q → ∀ l, a0 q = e1' l → ∃ e, F1 e ∧ dN e = q) ∧
      ∀ c, ∃ q, F0 q ∧ ∃ l, c = a0 q + e1' l := by
  obtain ⟨cb1, cb0, g0, g1, h1, h0, hcb, hg0, hg1⟩ := ext_lift hι1 hι0 hd hs hb hb0 hb1 ha1 ha0
  obtain ⟨H, hH⟩ := hι0.lift _ (KF.comp b0.toAddMonoidHom) (fun a p => by
    change KF (b0 (a • p)) = ρ a • KF (b0 p); rw [map_smul, sKF])
  change ∀ p, H (ι0 p) = KF (b0 p) at hH
  have e1 : ∀ q, v1 (cb1 q) = t1 q + H (dN q) := by
    refine hι1.eqL (v1.comp cb1) (t1 + H.comp dN) fun p => ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, h1, hKF1, ht1, hd, hH, hb]
  have e0 : ∀ q, v0 (cb0 q) = t0 q + c1 (H q) := by
    refine hι0.eqL (v0.comp cb0) (t0 + c1.comp H) fun p => ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, h0, hKF0, ht0, hH]
  exact ⟨zig_final1 hu' hv hcb hg1 e1 Fa, fun q hq l h => zig_final0 hu' hv hg0 e0 Fb q hq l h,
    zig_final0' hu' hv hg0 e0 Fc⟩

end

/-! ### Stalks of vector bundles -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurveVectorBundles

variable {X : Scheme.{0}}

/-- The structure module. -/
private def unitM (X : Scheme.{0}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- The stalk of the structure module. -/
private def stalkUnitLin (x : X) : ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x) ⟶
    (stalkF x).obj (unitM X) :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton (X.presheaf.stalk x) _
    (germ x (unitM X) ⊤ trivial (1 : Γ(X, ⊤))))

private theorem stalkUnitLin_germ (x : X) (U : X.Opens) (hU : x ∈ U) (r : Γ(X, U)) :
    stalkUnitLin x (X.presheaf.germ U x hU r) =
      germ x (unitM X) U hU r := by
  let M : X.Modules := unitM X
  change X.presheaf.germ U x hU r • germ x M ⊤ trivial (1 : Γ(X, ⊤)) = _
  have h : germ x M ⊤ trivial (1 : Γ(X, ⊤)) = germ x M U hU (1 : Γ(X, U)) := by
    have := TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE le_top : U ⟶ ⊤) x hU (1 : Γ(X, ⊤))
    refine this.symm.trans ?_
    congr 1
    exact map_one (X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom
  rw [h]
  refine (Scheme.Modules.germ_smul M x U hU r (1 : Γ(X, U))).symm.trans ?_
  congr 1
  exact mul_one r

private theorem stalkUnitLin_bijective (x : X) : Function.Bijective (stalkUnitLin x) := by
  let M : X.Modules := unitM X
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨U, hU, r, rfl⟩ := X.presheaf.exists_germ_eq a
    rw [stalkUnitLin_germ] at ha
    have ha' : TopCat.Presheaf.germ M.presheaf U x hU r =
        TopCat.Presheaf.germ M.presheaf U x hU (0 : Γ(M, U)) := ha.trans (map_zero _).symm
    obtain ⟨V, hV, i, j, h⟩ := M.presheaf.germ_eq x hU hU _ _ ha'
    have h' : X.presheaf.map i.op r = 0 := h.trans (map_zero (M.presheaf.map j.op).hom)
    have := X.presheaf.germ_res_apply i x hV r
    rw [← this, h', map_zero]
  · intro m
    obtain ⟨U, hU, r, rfl⟩ := M.presheaf.exists_germ_eq m
    exact ⟨X.presheaf.germ U x hU r, stalkUnitLin_germ x U hU r⟩

private theorem stalk_trivialBundle (x : X) (r : ℕ) :
    Module.Free (X.presheaf.stalk x) ((stalkF x).obj (trivialBundle X r)) := by
  have : IsIso (stalkUnitLin x) := (ConcreteCategory.isIso_iff_bijective _).2
    (stalkUnitLin_bijective x)
  let e : (stalkF x).obj (trivialBundle X r) ≅
      ModuleCat.of (X.presheaf.stalk x) (Fin r → X.presheaf.stalk x) :=
    PreservesCoproduct.iso (stalkF x) (fun _ : Fin r => (unitM X))
      ≪≫ Sigma.mapIso (fun _ => (asIso (stalkUnitLin x)).symm) ≪≫
      (biproduct.isoCoproduct _).symm ≪≫ ModuleCat.biproductIsoPi _
  exact Module.Free.of_equiv e.toLinearEquiv.symm

private theorem pullLin_bijective {W : Scheme.{0}} (f : W ⟶ X) (w : W)
    (h : Function.Bijective (locMap f w)) (M : X.Modules) :
    Function.Bijective (pullLin f w M) := by
  let e : X.presheaf.stalk (f w) ≃+* W.presheaf.stalk w := RingEquiv.ofBijective _ h
  have he : ∀ a, locMap f w (e.symm a) = a := fun a => e.apply_symm_apply a
  let N : ModuleCat.{0} (W.presheaf.stalk w) :=
    (ModuleCat.restrictScalars e.symm.toRingHom).obj ((stalkF (f w)).obj M)
  let g : (stalkF (f w)).obj M ⟶ (ModuleCat.restrictScalars (locMap f w)).obj N :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (locMap f w)).obj N)
      { toFun := fun m => m
        map_add' := fun _ _ => rfl
        map_smul' := fun a m => by
          change a • m = e.symm (e a) • m
          rw [e.symm_apply_apply] }
  obtain ⟨l, hl⟩ := exists_stalk_pullback_hom f w M g
  have hl' : ∀ m, (l (pullLin f w M m) : (stalkF (f w)).obj M) = m := hl
  let k : (stalkF w).obj ((Scheme.Modules.pullback f).obj M) ⟶
      (stalkF w).obj ((Scheme.Modules.pullback f).obj M) :=
    ModuleCat.ofHom
      { toFun := fun y => pullLin f w M (l y : (stalkF (f w)).obj M)
        map_add' := fun a b => (congrArg (pullLin f w M) (map_add l.hom a b)).trans
          (map_add (pullLin f w M).hom _ _)
        map_smul' := fun a y => (congrArg (pullLin f w M) (map_smul l.hom a y)).trans
          (((pullLin f w M).hom.map_smul (e.symm a) (l y : (stalkF (f w)).obj M)).trans (by
            change locMap f w (e.symm a) • pullLin f w M (l y : (stalkF (f w)).obj M) = _
            rw [he]
            rfl)) }
  have hk : k = 𝟙 _ := stalk_pullback_hom_ext f w M _ _ fun m => by
    change pullLin f w M (l (pullLin f w M m) : (stalkF (f w)).obj M) = pullLin f w M m
    rw [hl']
  refine ⟨fun a b hab => ?_, fun y => ⟨(l y : (stalkF (f w)).obj M), ?_⟩⟩
  · rw [← hl' a, ← hl' b, hab]
  · exact congr($hk y)

private theorem locMap_ι_bijective (U : X.Opens) (u : U.toScheme) :
    Function.Bijective (locMap U.ι u) :=
  (ConcreteCategory.isIso_iff_bijective (U.ι.stalkMap u)).1
    (inferInstanceAs (IsIso (U.ι.stalkMap u)))

/-- The stalks of a locally free module of finite rank are free. -/
private theorem stalk_bundle {M : X.Modules} {r : ℕ} (hM : IsVectorBundle M r) (x : X) :
    Module.Free (X.presheaf.stalk x) ((stalkF x).obj M) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := hM x
  let u : U.toScheme := ⟨x, hx⟩
  have h1 := stalk_trivialBundle (X := U) u r
  let e' := ((stalkF u).mapIso e).toLinearEquiv
  have h3 : Module.Free (U.toScheme.presheaf.stalk u)
      ((stalkF u).obj ((Scheme.Modules.pullback U.ι).obj M)) := Module.Free.of_equiv e'.symm
  have hb := locMap_ι_bijective U u
  have hp := pullLin_bijective U.ι u hb M
  let r1 : X.presheaf.stalk x ≃+* U.toScheme.presheaf.stalk u := RingEquiv.ofBijective _ hb
  let σ : X.presheaf.stalk x →+* U.toScheme.presheaf.stalk u := r1
  let σ' : U.toScheme.presheaf.stalk u →+* X.presheaf.stalk x := r1.symm
  have i1 : RingHomInvPair σ σ' :=
    ⟨RingHom.ext fun a => r1.symm_apply_apply a, RingHom.ext fun a => r1.apply_symm_apply a⟩
  have i2 : RingHomInvPair σ' σ := ⟨i1.2, i1.1⟩
  let s1 : (stalkF x).obj M ≃ₛₗ[σ] (stalkF u).obj ((Scheme.Modules.pullback U.ι).obj M) :=
    LinearEquiv.ofBijective
      ({ toFun := pullLin U.ι u M
         map_add' := map_add (pullLin U.ι u M).hom
         map_smul' := fun a m => (pullLin U.ι u M).hom.map_smul a m } :
        (stalkF x).obj M →ₛₗ[σ] (stalkF u).obj ((Scheme.Modules.pullback U.ι).obj M)) hp
  exact Module.Free.of_equiv s1.symm

end

/-! ### Homotopies in low degrees and stalk maps of pulled back maps -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.SchemeDerivedCotangentPullbacks

attribute [local instance] HasDerivedCategory.standard

section elem
variable {T : Type} [CommRing T] {P L : CochainComplex (ModuleCat.{0} T) ℤ}

/-- The elements form of a homotopy between maps out of a two-term complex. -/
private theorem homotopy_elem {a b : P ⟶ L} (h : Homotopy a b) (hP : IsZero (P.X 1)) :
    ∃ (g0 : P.X (-((0 : ℕ) : ℤ)) →ₗ[T] L.X (-((1 : ℕ) : ℤ)))
      (g1 : P.X (-((1 : ℕ) : ℤ)) →ₗ[T] L.X (-((2 : ℕ) : ℤ))),
      (∀ p, a.f (-((0 : ℕ) : ℤ)) p = b.f (-((0 : ℕ) : ℤ)) p +
        L.d (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) (g0 p)) ∧
      ∀ e, a.f (-((1 : ℕ) : ℤ)) e = b.f (-((1 : ℕ) : ℤ)) e +
        g0 (P.d (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) e) +
          L.d (-((2 : ℕ) : ℤ)) (-((1 : ℕ) : ℤ)) (g1 e) := by
  refine ⟨(h.hom (-((0 : ℕ) : ℤ)) (-((1 : ℕ) : ℤ))).hom,
    (h.hom (-((1 : ℕ) : ℤ)) (-((2 : ℕ) : ℤ))).hom, fun p => ?_, fun e => ?_⟩
  · have h1 := h.comm (-((0 : ℕ) : ℤ))
    rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel (-((0 : ℕ) : ℤ)) 1 by simp),
      prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) by simp),
      hP.eq_zero_of_tgt (P.d _ 1), zero_comp, zero_add] at h1
    refine (congr($h1 p)).trans ?_
    rw [add_comm]
    rfl
  · have h1 := h.comm (-((1 : ℕ) : ℤ))
    rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) by simp),
      prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (-((2 : ℕ) : ℤ)) (-((1 : ℕ) : ℤ)) by simp)] at h1
    refine (congr($h1 e)).trans ?_
    have h2 : ∀ x y z : L.X (-((1 : ℕ) : ℤ)), x + y + z = z + x + y := fun x y z => by abel
    exact h2 _ _ _

end elem

variable {W X : Scheme.{0}} (f : W ⟶ X) (w : W)

private theorem pullCmp_tmul (M : X.Modules) (m : (stalkF (f w)).obj M) :
    (ModuleCat.extendRestrictScalarsAdj (locMap f w)).homEquiv _ _ (pullCmp f w M) m =
      pullLin f w M m := by
  rw [pullCmp, Equiv.apply_symm_apply]

private theorem pullMap_pl {E L : Complex X} (ψ : (SC (f w)).obj E ⟶ (SC (f w)).obj L) (n : ℤ)
    (m : (stalkF (f w)).obj (E.X n)) :
    (pullMap f w ψ).f n (pullLin f w (E.X n) m) = pullLin f w (L.X n) (ψ.f n m) := by
  let adj := ModuleCat.extendRestrictScalarsAdj (locMap f w)
  have h1 : pullCmp f w (E.X n) ≫ (pullMap f w ψ).f n =
      (ModuleCat.extendScalars (locMap f w)).map (ψ.f n) ≫ pullCmp f w (L.X n) := by
    change pullCmp f w (E.X n) ≫ inv (pullCmp f w (E.X n)) ≫
      (ModuleCat.extendScalars (locMap f w)).map (ψ.f n) ≫ pullCmp f w (L.X n) = _
    rw [IsIso.hom_inv_id_assoc]
  have h2 := congrArg (adj.homEquiv _ _) h1
  rw [homEquiv_pullCmp, Adjunction.homEquiv_naturality_left] at h2
  exact (congr($h2 m)).trans (pullCmp_tmul f w (L.X n) (ψ.f n m))

private theorem pullMap_pl' (x : X) (h : f w = x) {E L : Complex X}
    (ψ : ∀ x, (SC x).obj E ⟶ (SC x).obj L) (n : ℤ) (m : (stalkF x).obj (E.X n)) :
    (pullMap f w (ψ (f w))).f n (pl f w x h (E.X n) m) = pl f w x h (L.X n) ((ψ x).f n m) := by
  subst h
  exact pullMap_pl f w (ψ (f w)) n m

end

/-! ### Stalk models of an equivariant obstruction theory -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPOTVirtualClass
open MathlibExt.AlgebraicGeometry.SchemeDerivedCotangentPullbacks
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.EquivariantPerfectObstructionTheoryModels
open MathlibExt.AlgebraicGeometry.EquivariantDerivedObstructionModels
open MathlibExt.AlgebraicGeometry.FixedDerivedObstructionMaps
open MathlibExt.AlgebraicGeometry.DerivedTwoTermObstructionModels
open MathlibExt.AlgebraicGeometry.TorusFixedSchemeModels

attribute [local instance] HasDerivedCategory.standard

section model
variable {X : Scheme.{0}} (M : TwoTermModel X)

private instance instSourceComplexLE : (sourceComplex M).IsStrictlyLE 0 :=
  inferInstanceAs ((coneC M.differential).IsStrictlyLE 0)

private instance instSourceComplexGE : (sourceComplex M).IsStrictlyGE (-1) :=
  inferInstanceAs ((coneC M.differential).IsStrictlyGE (-1))

/-- The degree-zero term. -/
private def e0 : M.degreeZero ≅ (sourceComplex M).X 0 :=
  @asIso _ _ _ _ (incl0 M.differential) (isIso_incl0 M.differential)

/-- The degree minus one term. -/
private def e1 : M.negative ≅ (sourceComplex M).X (-1) :=
  @asIso _ _ _ _ (incl1 M.differential) (isIso_incl1 M.differential)

private theorem projective_stalk_bundle {N : X.Modules} {r : ℕ}
    (hN : MathlibExt.AlgebraicGeometry.AlgebraicBundleGeometry.IsBundle N r) (x : X) :
    Projective ((stalkF x).obj N) := by
  have h1 := stalk_bundle hN x
  have h2 : Module.Projective (X.presheaf.stalk x) ((stalkF x).obj N) :=
    Module.Projective.of_free
  exact (IsProjective.iff_projective ((stalkF x).obj N)).1 h2

private instance projective_stalk_model (x : X) (n : ℤ) :
    Projective (((SC x).obj (sourceComplex M)).X n) := by
  by_cases h0 : n = 0
  · subst h0
    exact (projective_stalk_bundle M.zero_bundle x).of_iso ((stalkF x).mapIso (e0 M))
  by_cases h1 : n = -1
  · subst h1
    exact (projective_stalk_bundle M.negative_bundle x).of_iso ((stalkF x).mapIso (e1 M))
  · have hz : IsZero ((sourceComplex M).X n) := by
      rcases lt_or_gt_of_ne h0 with h | h
      · exact CochainComplex.isZero_of_isStrictlyGE _ (-1) n (by lia)
      · exact CochainComplex.isZero_of_isStrictlyLE _ 0 n h
    exact ((stalkF x).map_isZero hz).projective

end model

variable {X : Over base} [ModObj Gm X] (E : EquivariantPOT X)

/-- The source complex of the obstruction theory. -/
private abbrev Ec : Complex X.left := sourceComplex E.terms.obstruction.model

/-- The cotangent complex of the obstruction theory. -/
private abbrev Lc : Complex X.left := E.terms.obstruction.cotangent.complex

private theorem acA :
    IsIso ((derivedPullbackCounit (actionMap X) E.cotangent.actionPullback).app (Ec E)) :=
  E.source.actionAcyclic

private theorem acP : IsIso ((derivedPullbackCounit (projectionMap X)
    E.cotangent.projectionPullback).app (Ec E)) := E.source.projectionAcyclic

private theorem cancel_linearization {C : Type*} [Category C] {A A' B B' L L' K : C} (ca : A' ≅ A)
    (cp : B' ≅ B) (s : A ⟶ B) (φa : A' ⟶ L) (φp : B' ⟶ L') (da : L ⟶ K) (dp : L' ⟶ K)
    (hdp : IsIso dp) (h : φa ≫ da ≫ (@asIso _ _ _ _ dp hdp).inv = (ca.hom ≫ s ≫ cp.inv) ≫ φp) :
    ca.inv ≫ φa ≫ da = s ≫ cp.inv ≫ φp ≫ dp := by
  have h1 : φa ≫ da = (ca.hom ≫ s ≫ cp.inv) ≫ φp ≫ dp := by
    have := congrArg (· ≫ dp) h
    simpa using this
  rw [h1]
  simp

/-- Equivariance as an equality of derived maps between pulled back complexes. -/
private theorem derived_equivariance :
    derivedMap (actionMap X) E.terms.obstruction.map E.cotangent.actionPullback
        (acA E) E.cotangent.action.cochain =
      DerivedCategory.Q.map E.source.map ≫
        derivedMap (projectionMap X) E.terms.obstruction.map E.cotangent.projectionPullback
          (acP E) E.cotangent.projection.cochain :=
  cancel_linearization
    (sourceComparison (actionMap X) E.cotangent.actionPullback E.terms.obstruction.model
      E.source.actionAcyclic)
    (sourceComparison (projectionMap X) E.cotangent.projectionPullback E.terms.obstruction.model
      E.source.projectionAcyclic) (DerivedCategory.Q.map E.source.map)
    ((derivedPullback (actionMap X) E.cotangent.actionPullback).map E.terms.obstruction.map)
    ((derivedPullback (projectionMap X) E.cotangent.projectionPullback).map E.terms.obstruction.map)
    (E.cotangent.action.derived E.cotangent.actionPullback)
    (E.cotangent.projection.derived E.cotangent.projectionPullback) E.cotangent.projectionIso
    E.equivariant

section fixed
variable {F : Over base} (i : F ⟶ X) (hi : FixedPoint Gm X i)
    (W : FixedTerms E.terms i hi) (B : FixedBundleData E.terms i hi W)
    (P : FixedObstructionData E.terms i hi W B)

private theorem acF : IsIso ((derivedPullbackCounit i.left P.pullback).app (Ec E)) := P.acyclic

/-- The fixed map as a derived map. -/
private theorem fixed_map_eq :
    P.map = DerivedCategory.Q.map P.source.map ≫
      derivedMap i.left E.terms.obstruction.map P.pullback (acF E i hi W B P)
        P.differential.cochain := rfl

end fixed

/-- The obstruction map at stalks, with its equivariance and its restriction to a fixed map. -/
private theorem exists_stalk_data : ∃ ψ : ∀ x : X.left, (SC x).obj (Ec E) ⟶ (SC x).obj (Lc E),
    (∀ x, stalkQ x E.terms.obstruction.map = DerivedCategory.Q.map (ψ x)) ∧
    (∀ w : (Gm ⊗ X).left, Nonempty (Homotopy
      (pullMap (actionMap X) w (ψ (actionMap X w)) ≫ (SC w).map E.cotangent.action.cochain)
      ((SC w).map E.source.map ≫ pullMap (projectionMap X) w (ψ (projectionMap X w)) ≫
        (SC w).map E.cotangent.projection.cochain))) ∧
    ∀ (F : Over base) (i : F ⟶ X) (hi : FixedPoint Gm X i) (W : FixedTerms E.terms i hi)
      (B : FixedBundleData E.terms i hi W) (P : FixedObstructionData E.terms i hi W B) (z : F.left),
      stalkQ z P.map = DerivedCategory.Q.map ((SC z).map P.source.map ≫
        pullMap i.left z (ψ (i.left z)) ≫ (SC z).map P.differential.cochain) := by
  obtain ⟨ψ, h0, h1⟩ := exists_stalk_lift (Ec E) (Lc E) E.terms.obstruction.map
  refine ⟨ψ, h0, fun w => ?_, fun F i hi W B P z => ?_⟩
  · have : ∀ n, Projective (((SC w).obj ((PC (actionMap X)).obj (Ec E))).X n) := fun n => by
      have h2 : Projective ((stalkF (actionMap X w)).obj ((Ec E).X n)) :=
        projective_stalk_model E.terms.obstruction.model (actionMap X w) n
      have h3 : Projective ((ModuleCat.extendScalars (locMap (actionMap X) w)).obj
        ((stalkF (actionMap X w)).obj ((Ec E).X n))) := inferInstance
      exact Projective.of_iso ((pullNat (actionMap X) w).app ((Ec E).X n)).symm h3
    have : ((SC w).obj ((PC (actionMap X)).obj (Ec E))).IsKProjective :=
      CochainComplex.isKProjective_of_projective _ 0
    refine homotopy_of_Q_map_eq _ _ ?_
    have h2 := h1 _ (actionMap X) E.cotangent.actionPullback (acA E) _
      E.cotangent.action.cochain w
    have h3 := h1 _ (projectionMap X) E.cotangent.projectionPullback (acP E) _
      E.cotangent.projection.cochain w
    rw [← h2, derived_equivariance, stalkQ_comp, stalkQ_map, h3, ← Functor.map_comp]
  · rw [fixed_map_eq, stalkQ_comp, stalkQ_map]
    refine (congrArg (DerivedCategory.Q.map ((SC z).map P.source.map) ≫ ·)
      (h1 _ i.left P.pullback (acF E i hi W B P) _ P.differential.cochain z)).trans ?_
    exact (DerivedCategory.Q.map_comp _ _).symm

end

/-! ### Exactness of weight-zero parts -/

section

/-- Exactness of `M ⟶ W` relative to `E1 ⟶ E0` passes from `M` to `MB` on the images of the
projectors `q1` and `q0` onto the fixed elements of `S1` and `S0`. -/
private theorem weightZeroCore {E1 E0 M MB W : Type*}
    [AddCommGroup E1] [AddCommGroup E0] [AddCommGroup M] [AddCommGroup MB] [AddCommGroup W]
    (d : E1 →+ E0) (th0 : E0 →+ W) (th1 : E1 →+ M) (dM : M →+ W) (j : M →+ MB) (dB : MB →+ W)
    (hj : ∀ m, dB (j m) = dM m)
    (exact : ∀ x m, th0 x = dM m → ∃ e, d e = x ∧ th1 e = m)
    (surj : ∀ w, ∃ x m, w = th0 x + dM m)
    (D : W →+ MB) (key : ∀ c, D (dB c) ∈ j.range → c ∈ j.range)
    (S1 r1 q1 : E1 →+ E1) (S0 r0 q0 : E0 →+ E0) (H : E0 →+ M)
    (h1 : ∀ e, j (th1 (e - S1 e)) = j (H (d e)) - D (th0 (d e)))
    (h0 : ∀ f, th0 (f - S0 f) = dB (j (H f) - D (th0 f)))
    (hq : ∀ e, d (q1 e) = q0 (d e)) (hr : ∀ e, d (r1 e) = r0 (d e))
    (q1q : ∀ e, q1 (q1 e) = q1 e) (q0q : ∀ e, q0 (q0 e) = q0 e)
    (Sq0 : ∀ f, S0 (q0 f) = q0 f)
    (mv1 : ∀ e, e - q1 e = r1 e - S1 (r1 e)) (mv0 : ∀ f, f - q0 f = r0 f - S0 (r0 f)) :
    (∀ c, dB c = 0 → ∃ e, q1 e = e ∧ d e = 0 ∧ j (th1 e) = c) ∧
    (∀ f, q0 f = f → th0 f ∈ dB.range → ∃ e, q1 e = e ∧ d e = f) ∧
    (∀ w, ∃ f, q0 f = f ∧ w - th0 f ∈ dB.range) := by
  refine ⟨fun c hc => ?_, fun f hf hfB => ?_, fun w => ?_⟩
  · obtain ⟨m, rfl⟩ := key c (by rw [hc, map_zero]; exact zero_mem _)
    obtain ⟨e, he, hm⟩ := exact 0 m (by rw [map_zero, ← hj, hc])
    refine ⟨q1 e, q1q e, by rw [hq, he, map_zero], ?_⟩
    have : j (th1 (e - q1 e)) = 0 := by rw [mv1, h1, hr, he]; simp
    rw [map_sub, map_sub, sub_eq_zero] at this
    rw [← this, hm]
  · obtain ⟨v, hv⟩ := hfB
    have h2 := h0 f
    have hS : S0 f = f := by rw [← hf]; exact Sq0 f
    rw [hS, sub_self, map_zero] at h2
    obtain ⟨m', hm'⟩ := key (j (H f) - D (th0 f)) (by rw [← h2, map_zero]; exact zero_mem _)
    obtain ⟨m, rfl⟩ := key v ⟨H f - m', by rw [hv, map_sub, hm']; abel⟩
    obtain ⟨e, he, -⟩ := exact f m (by rw [← hv, hj])
    exact ⟨q1 e, q1q e, by rw [hq, he, hf]⟩
  · obtain ⟨x, m, rfl⟩ := surj w
    refine ⟨q0 x, q0q x, j m + (j (H (r0 x)) - D (th0 (r0 x))), ?_⟩
    have : th0 (x - q0 x) = dB (j (H (r0 x)) - D (th0 (r0 x))) := by rw [mv0, h0]
    rw [map_sub] at this
    rw [map_add, ← this, hj]; abel

end

/-! ### Maps out of the cotangent space of an extension -/

noncomputable section

open _root_.Algebra
open scoped TensorProduct

variable {k T : Type} [CommRing k] [CommRing T] [Algebra k T] (E : Extension.{0} k T)

private theorem cot_span (y : E.CotangentSpace) : y ∈ Submodule.span T
    (Set.range fun p : E.Ring => (1 ⊗ₜ KaehlerDifferential.D k E.Ring p : E.CotangentSpace)) := by
  refine TensorProduct.inductionOn (motive := fun y : E.CotangentSpace => y ∈ Submodule.span T
    (Set.range fun p : E.Ring => (1 ⊗ₜ KaehlerDifferential.D k E.Ring p : E.CotangentSpace)))
    y (fun t ω => ?_) (fun a b ha hb => add_mem ha hb)
  have hω : ω ∈ Submodule.span E.Ring (Set.range (KaehlerDifferential.D k E.Ring)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  have h1 : (t ⊗ₜ[E.Ring] ω : E.CotangentSpace) = t • (1 ⊗ₜ ω) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1]
  refine Submodule.smul_mem _ _ ?_
  refine Submodule.span_induction (p := fun ω _ => (1 ⊗ₜ[E.Ring] ω : E.CotangentSpace) ∈
    Submodule.span T (Set.range fun p : E.Ring =>
      (1 ⊗ₜ KaehlerDifferential.D k E.Ring p : E.CotangentSpace))) ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨p, rfl⟩; exact Submodule.subset_span ⟨p, rfl⟩
  · rw [TensorProduct.tmul_zero]; exact zero_mem _
  · intro a b _ _ ha hb; rw [TensorProduct.tmul_add]; exact add_mem ha hb
  · intro p ω _ h
    rw [one_tmul_smul]
    exact Submodule.smul_mem _ _ h

private theorem cot_ext {T' : Type} [CommRing T'] (e : T →+* T') {N : Type} [AddCommGroup N]
    [Module T' N]
    (f g : E.CotangentSpace →ₛₗ[e] N)
    (h : ∀ p : E.Ring, f (1 ⊗ₜ KaehlerDifferential.D k E.Ring p) =
      g (1 ⊗ₜ KaehlerDifferential.D k E.Ring p)) (y) : f y = g y := by
  refine Submodule.span_induction (p := fun y _ => f y = g y) ?_ ?_ ?_ ?_ (cot_span E y)
  · rintro _ ⟨p, rfl⟩; exact h p
  · rw [map_zero, map_zero]
  · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb]
  · intro t a _ ha; rw [f.map_smulₛₗ, g.map_smulₛₗ, ha]

private theorem exists_cot_lift {N : Type} [AddCommGroup N] [Module T N] (D : E.Ring →+ N)
    (hmul : ∀ p q, D (p * q) = algebraMap E.Ring T p • D q + algebraMap E.Ring T q • D p)
    (halg : ∀ a, D (algebraMap k E.Ring a) = 0) :
    ∃ f : E.CotangentSpace →ₗ[T] N, ∀ p, f (1 ⊗ₜ KaehlerDifferential.D k E.Ring p) = D p := by
  let mP : Module E.Ring N := Module.compHom N (algebraMap E.Ring T)
  let mk' : Module k N := Module.compHom N (algebraMap k E.Ring)
  have h1 : IsScalarTower k E.Ring N := ⟨fun r p x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  have h2 : IsScalarTower E.Ring T N := ⟨fun p t x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let D' : Derivation k E.Ring N :=
    { toFun := D
      map_add' := map_add D
      map_smul' := fun r p => by
        rw [Algebra.smul_def, hmul, halg, smul_zero, add_zero]
        rfl
      map_one_eq_zero' := by
        have := halg 1
        rwa [map_one] at this
      leibniz' := hmul }
  refine ⟨D'.liftKaehlerDifferential.liftBaseChange T, fun p => ?_⟩
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  exact D'.liftKaehlerDifferential_comp_D p

end

/-! ### The naive cotangent complex of a quotient -/

noncomputable section

open _root_.Algebra
open scoped TensorProduct

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] (hπ : Function.Surjective (algebraMap A B))
  (EA : Extension.{0} k A)

/-- The presentation of the quotient with the same ring. -/
private def extQ : Extension.{0} k B :=
  Extension.ofSurjective (P := EA.Ring) ((IsScalarTower.toAlgHom k A B).comp
    (IsScalarTower.toAlgHom k EA.Ring A)) (hπ.comp EA.algebraMap_surjective)

/-- The identity as a map of presentations. -/
private def quotHom : EA.Hom (extQ hπ EA) where
  toRingHom := RingHom.id EA.Ring
  toRingHom_algebraMap _ := rfl
  algebraMap_toRingHom _ := rfl

/-- The map on conormal modules. -/
private abbrev j1 : EA.Cotangent →ₗ[A] (extQ hπ EA).Cotangent :=
  Extension.Cotangent.map (quotHom hπ EA)

/-- The map on differentials. -/
private abbrev j0 : EA.CotangentSpace →ₗ[A] (extQ hπ EA).CotangentSpace :=
  Extension.CotangentSpace.map (quotHom hπ EA)

private theorem j_comm (m : EA.Cotangent) :
    (extQ hπ EA).cotangentComplex (j1 hπ EA m) = j0 hπ EA (EA.cotangentComplex m) :=
  (Extension.CotangentSpace.map_cotangentComplex (quotHom hπ EA) m).symm

private theorem j0_D (p : EA.Ring) : j0 hπ EA (1 ⊗ₜ KaehlerDifferential.D k EA.Ring p) =
    1 ⊗ₜ KaehlerDifferential.D k (extQ hπ EA).Ring (show (extQ hπ EA).Ring from p) := by
  refine (Extension.CotangentSpace.map_tmul (quotHom hπ EA) 1 p).trans ?_
  rw [map_one]
  rfl

include hπ in
/-- The quotient of a module by the kernel of a surjection is a module over the target. -/
private theorem exists_quot_module (M : Type) [AddCommGroup M] [Module A M] :
    ∃ m : Module B (M ⧸ (RingHom.ker (algebraMap A B)) • (⊤ : Submodule A M)),
      ∀ (a : A) (x : M ⧸ (RingHom.ker (algebraMap A B)) • (⊤ : Submodule A M)),
        m.toSMul.smul (algebraMap A B a) x = a • x := by
  let e := RingHom.quotientKerEquivOfSurjective hπ
  refine ⟨Module.compHom _ (e.symm : B →+* A ⧸ RingHom.ker (algebraMap A B)), fun a x => ?_⟩
  have h : e.symm (algebraMap A B a) = Ideal.Quotient.mk _ a := by
    rw [RingEquiv.symm_apply_eq]
    exact (RingHom.quotientKerEquivOfSurjective_apply_mk hπ a).symm
  change (e.symm (algebraMap A B a)) • x = a • x
  rw [h]
  rfl

private theorem j0_ker (y : EA.CotangentSpace) (h : j0 hπ EA y = 0) :
    y ∈ (RingHom.ker (algebraMap A B)) • (⊤ : Submodule A EA.CotangentSpace) := by
  let S : Submodule A EA.CotangentSpace := (RingHom.ker (algebraMap A B)) • ⊤
  obtain ⟨mB, hmB⟩ := exists_quot_module hπ EA.CotangentSpace
  have hmB' : ∀ (a : A) (x : EA.CotangentSpace ⧸ S), algebraMap A B a • x = a • x := hmB
  let D0 : EA.Ring →+ EA.CotangentSpace ⧸ S :=
    { toFun := fun p : EA.Ring => S.mkQ (1 ⊗ₜ KaehlerDifferential.D k EA.Ring p)
      map_zero' := by rw [map_zero, TensorProduct.tmul_zero, map_zero]
      map_add' := fun p q => by rw [map_add, TensorProduct.tmul_add, map_add] }
  obtain ⟨f, hf⟩ := exists_cot_lift (extQ hπ EA) (N := EA.CotangentSpace ⧸ S)
    (show (extQ hπ EA).Ring →+ EA.CotangentSpace ⧸ S from D0) (by
      intro (p : EA.Ring) (q : EA.Ring)
      change S.mkQ (1 ⊗ₜ KaehlerDifferential.D k EA.Ring (p * q)) =
        algebraMap A B (algebraMap EA.Ring A p) • S.mkQ (1 ⊗ₜ KaehlerDifferential.D k EA.Ring q) +
        algebraMap A B (algebraMap EA.Ring A q) • S.mkQ (1 ⊗ₜ KaehlerDifferential.D k EA.Ring p)
      rw [hmB', hmB', Derivation.leibniz, TensorProduct.tmul_add, one_tmul_smul, one_tmul_smul,
        map_add, map_smul, map_smul]) (by
      intro r
      change S.mkQ (1 ⊗ₜ KaehlerDifferential.D k EA.Ring (algebraMap k EA.Ring r)) = 0
      rw [Derivation.map_algebraMap, TensorProduct.tmul_zero, map_zero])
  let g : EA.CotangentSpace →ₗ[A] EA.CotangentSpace ⧸ S :=
    { toFun := fun y => f (j0 hπ EA y)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun a y => by
        rw [map_smul, ← algebraMap_smul B a (j0 hπ EA y), map_smul, hmB', RingHom.id_apply] }
  have key : g y = S.mkQ y := cot_ext EA (RingHom.id A) g S.mkQ (fun p => by
    change f (j0 hπ EA _) = _
    rw [j0_D]
    exact hf p) y
  change f (j0 hπ EA y) = _ at key
  rw [h, map_zero] at key
  exact (Submodule.Quotient.mk_eq_zero S).1 key.symm

private theorem j1_mk (u : EA.ker) (h : (show (extQ hπ EA).Ring from u.1) ∈ (extQ hπ EA).ker) :
    j1 hπ EA (Extension.Cotangent.mk u) = Extension.Cotangent.mk ⟨_, h⟩ := by
  refine (Extension.Cotangent.map_mk (quotHom hπ EA) u).trans ?_
  exact mk_eq rfl

/-- Elements of the kernel whose image lies in the square of the ideal come from the conormal
module of the presentation of `A`. -/
private theorem mem_range_j1 (v : EA.Ring) (hv : (show (extQ hπ EA).Ring from v) ∈ (extQ hπ EA).ker)
    (h : algebraMap EA.Ring A v ∈ (RingHom.ker (algebraMap A B)) ^ 2) :
    ∃ m, j1 hπ EA m = Extension.Cotangent.mk ⟨_, hv⟩ := by
  let I' : Ideal EA.Ring := RingHom.ker ((algebraMap A B).comp (algebraMap EA.Ring A))
  have hI : I'.map (algebraMap EA.Ring A) = RingHom.ker (algebraMap A B) := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun p hp => hp) fun a ha => ?_
    obtain ⟨p, rfl⟩ := EA.algebraMap_surjective a
    exact Ideal.mem_map_of_mem _ (show p ∈ I' from ha)
  rw [← hI, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ EA.algebraMap_surjective] at h
  obtain ⟨w, hw, hwv⟩ := h
  have hu : v - w ∈ EA.ker := by
    change algebraMap EA.Ring A (v - w) = 0
    rw [map_sub, hwv, sub_self]
  have hu' : (show (extQ hπ EA).Ring from v - w) ∈ (extQ hπ EA).ker := by
    change algebraMap A B (algebraMap EA.Ring A (v - w)) = 0
    rw [show algebraMap EA.Ring A (v - w) = 0 from hu, map_zero]
  refine ⟨Extension.Cotangent.mk ⟨v - w, hu⟩, ?_⟩
  rw [j1_mk hπ EA _ hu', Extension.Cotangent.mk_eq_mk_iff_sub_mem]
  change v - w - v ∈ I' ^ 2
  rw [sub_sub_cancel_left]
  exact neg_mem hw

end

/-! ### Endomorphisms of an extension over a quotient -/

noncomputable section

open _root_.Algebra
open scoped TensorProduct

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] (hπ : Function.Surjective (algebraMap A B))
  (EA : Extension.{0} k A)

/-- The derivation measuring the difference between a lift of an endomorphism and the identity. -/
private theorem exists_D (τ : A →+* A) (hτ : ∀ a, algebraMap A B (τ a) = algebraMap A B a)
    (τP : EA.Ring →+* EA.Ring) (h1 : ∀ p, algebraMap EA.Ring A (τP p) = τ (algebraMap EA.Ring A p))
    (h2 : ∀ r, τP (algebraMap k EA.Ring r) = algebraMap k EA.Ring r) :
    ∃ D : (extQ hπ EA).CotangentSpace →ₗ[B] (extQ hπ EA).Cotangent,
      ∀ (p : EA.Ring) (hp : (show (extQ hπ EA).Ring from τP p - p) ∈ (extQ hπ EA).ker),
        D (1 ⊗ₜ KaehlerDifferential.D k (extQ hπ EA).Ring (show (extQ hπ EA).Ring from p)) =
          Extension.Cotangent.mk ⟨_, hp⟩ := by
  have hm : ∀ p : EA.Ring, (show (extQ hπ EA).Ring from τP p - p) ∈ (extQ hπ EA).ker := fun p => by
    change algebraMap A B (algebraMap EA.Ring A (τP p - p)) = 0
    rw [map_sub, h1, map_sub, hτ, sub_self]
  let D0 : EA.Ring →+ (extQ hπ EA).Cotangent :=
    { toFun := fun p => Extension.Cotangent.mk ⟨_, hm p⟩
      map_zero' := by
        refine Eq.trans ?_ (map_zero (Extension.Cotangent.mk (P := extQ hπ EA)))
        refine mk_eq ?_
        change τP 0 - 0 = (0 : EA.Ring)
        rw [map_zero, sub_zero]
      map_add' := fun p q => by
        refine Eq.trans ?_ (map_add (Extension.Cotangent.mk (P := extQ hπ EA)) _ _)
        refine mk_eq ?_
        change τP (p + q) - (p + q) = (τP p - p) + (τP q - q)
        rw [map_add]; ring }
  obtain ⟨D, hD⟩ := exists_cot_lift (extQ hπ EA) (N := (extQ hπ EA).Cotangent)
    (show (extQ hπ EA).Ring →+ (extQ hπ EA).Cotangent from D0) (by
      intro (p : EA.Ring) (q : EA.Ring)
      have m1 := (extQ hπ EA).ker.mul_mem_left (show (extQ hπ EA).Ring from τP p) (hm q)
      have m2 := (extQ hπ EA).ker.mul_mem_left (show (extQ hπ EA).Ring from q) (hm p)
      have := congrArg₂ (· + ·)
        (mk_mul (E := extQ hπ EA) (show (extQ hπ EA).Ring from τP p) ⟨_, hm q⟩ m1)
        (mk_mul (E := extQ hπ EA) (show (extQ hπ EA).Ring from q) ⟨_, hm p⟩ m2)
      have e1 : algebraMap (extQ hπ EA).Ring B (show (extQ hπ EA).Ring from τP p) =
          algebraMap (extQ hπ EA).Ring B (show (extQ hπ EA).Ring from p) := by
        change algebraMap A B (algebraMap EA.Ring A (τP p)) =
          algebraMap A B (algebraMap EA.Ring A p)
        rw [h1, hτ]
      rw [e1] at this
      refine Eq.trans ?_ this
      dsimp only
      rw [← map_add (Extension.Cotangent.mk (P := extQ hπ EA))]
      refine mk_eq ?_
      change τP (p * q) - p * q = τP p * (τP q - q) + q * (τP p - p)
      rw [map_mul]; ring) (by
      intro r
      refine Eq.trans ?_ (map_zero (Extension.Cotangent.mk (P := extQ hπ EA)))
      refine mk_eq ?_
      change τP (algebraMap k EA.Ring r) - algebraMap k EA.Ring r = (0 : EA.Ring)
      rw [h2, sub_self])
  exact ⟨D, fun p hp => hD p⟩

variable {P1 P0 Q1 Q0 : Type} [AddCommGroup P1] [AddCommGroup P0] [AddCommGroup Q1]
  [AddCommGroup Q0] [Module A P1] [Module A P0] [Module B Q1] [Module B Q0]
  (dP : P1 →ₗ[A] P0) (dQ : Q1 →ₗ[B] Q0) (pu1 : P1 →ₛₗ[algebraMap A B] Q1)
  (pu0 : P0 →ₛₗ[algebraMap A B] Q0) (hs1 : Function.Surjective pu1)
  (hs0 : Function.Surjective pu0)
  (hd : ∀ e, dQ (pu1 e) = pu0 (dP e))
  (θ1 : P1 →ₗ[A] EA.Cotangent) (θ0 : P0 →ₗ[A] EA.CotangentSpace)
  (t1 : Q1 →ₗ[B] (extQ hπ EA).Cotangent) (t0 : Q0 →ₗ[B] (extQ hπ EA).CotangentSpace)
  (ht1 : ∀ e, t1 (pu1 e) = j1 hπ EA (θ1 e)) (ht0 : ∀ p, t0 (pu0 p) = j0 hπ EA (θ0 p))
  (exA : ∀ p m, θ0 p = EA.cotangentComplex m → ∃ e, dP e = p ∧ θ1 e = m)
  (suA : ∀ y, ∃ p m, y = θ0 p + EA.cotangentComplex m)
include hs1 hs0 hd ht1 ht0 exA suA

omit hs1 in
/-- The exactness of the comparison after base change to the quotient. -/
private theorem exact_quot (q : Q0) (m : EA.Cotangent) (h : t0 q = (extQ hπ EA).cotangentComplex
    (j1 hπ EA m)) : ∃ e, dQ e = q ∧ t1 e = j1 hπ EA m := by
  obtain ⟨p, rfl⟩ := hs0 q
  have h1 : θ0 p - EA.cotangentComplex m ∈
      (RingHom.ker (algebraMap A B)) • (⊤ : Submodule A EA.CotangentSpace) := by
    refine j0_ker hπ EA _ ?_
    rw [map_sub, ← ht0, h, j_comm, sub_self]
  have key : ∀ y ∈ (RingHom.ker (algebraMap A B)) • (⊤ : Submodule A EA.CotangentSpace),
      ∃ p m, y = θ0 p + EA.cotangentComplex m ∧ pu0 p = 0 ∧ j1 hπ EA m = 0 := by
    intro y hy
    refine Submodule.smul_induction_on (p := fun y => ∃ p m, y = θ0 p + EA.cotangentComplex m ∧
      pu0 p = 0 ∧ j1 hπ EA m = 0) hy (fun a ha y _ => ?_) ?_
    · obtain ⟨p, m, rfl⟩ := suA y
      refine ⟨a • p, a • m, by rw [map_smul, map_smul, smul_add], ?_, ?_⟩
      · rw [pu0.map_smulₛₗ, (RingHom.mem_ker).1 ha, zero_smul]
      · rw [map_smul, ← algebraMap_smul B a, (RingHom.mem_ker).1 ha, zero_smul]
    · rintro _ _ ⟨p, m, rfl, hp, hm⟩ ⟨p', m', rfl, hp', hm'⟩
      exact ⟨p + p', m + m', by rw [map_add, map_add]; abel, by rw [map_add, hp, hp', add_zero],
        by rw [map_add, hm, hm', add_zero]⟩
  obtain ⟨p', m', he, hp', hm'⟩ := key _ h1
  obtain ⟨e, he1, he2⟩ := exA (p - p') (m + m') (by
    rw [map_sub, map_add, sub_eq_iff_eq_add]
    rw [sub_eq_iff_eq_add] at he
    rw [he]; abel)
  refine ⟨pu1 e, by rw [hd, he1, map_sub, hp', sub_zero], ?_⟩
  rw [ht1, he2, map_add, hm', add_zero]

omit hs1 hs0 hd ht1 ht0 exA suA in
/-- Elements of the range of the conormal map have image in the square of the ideal. -/
private theorem of_mem_range_j1 (v : EA.Ring)
    (hv : (show (extQ hπ EA).Ring from v) ∈ (extQ hπ EA).ker)
    (h : ∃ m, j1 hπ EA m = Extension.Cotangent.mk ⟨_, hv⟩) :
    algebraMap EA.Ring A v ∈ (RingHom.ker (algebraMap A B)) ^ 2 := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨u, rfl⟩ := Extension.Cotangent.mk_surjective m
  have hu' : (show (extQ hπ EA).Ring from u.1) ∈ (extQ hπ EA).ker := by
    change algebraMap A B (algebraMap EA.Ring A u.1) = 0
    rw [show algebraMap EA.Ring A u.1 = 0 from u.2, map_zero]
  rw [j1_mk hπ EA _ hu', Extension.Cotangent.mk_eq_mk_iff_sub_mem] at hm
  let I' : Ideal EA.Ring := RingHom.ker ((algebraMap A B).comp (algebraMap EA.Ring A))
  have hm' : u.1 - v ∈ I' ^ 2 := hm
  have hI : I'.map (algebraMap EA.Ring A) ≤ RingHom.ker (algebraMap A B) :=
    Ideal.map_le_iff_le_comap.2 fun p hp => hp
  have h2 := Ideal.mem_map_of_mem (algebraMap EA.Ring A) hm'
  rw [Ideal.map_pow] at h2
  have h3 := Ideal.pow_right_mono hI 2 h2
  rw [map_sub, show algebraMap EA.Ring A u.1 = 0 from u.2, zero_sub] at h3
  exact neg_mem_iff.1 h3

private theorem al_quot (τ : A →+* A) (hτ : ∀ a, algebraMap A B (τ a) = algebraMap A B a)
    (τP : EA.Ring →+* EA.Ring) (h1 : ∀ p, algebraMap EA.Ring A (τP p) = τ (algebraMap EA.Ring A p))
    (KB : ∀ u, algebraMap A B u = 0 → τ u - u ∈ (RingHom.ker (algebraMap A B)) ^ 2 →
      u ∈ (RingHom.ker (algebraMap A B)) ^ 2)
    (D : (extQ hπ EA).CotangentSpace →ₗ[B] (extQ hπ EA).Cotangent)
    (hD : ∀ (p : EA.Ring) (hp : (show (extQ hπ EA).Ring from τP p - p) ∈ (extQ hπ EA).ker),
        D (1 ⊗ₜ KaehlerDifferential.D k (extQ hπ EA).Ring (show (extQ hπ EA).Ring from p)) =
          Extension.Cotangent.mk ⟨_, hp⟩)
    (S1' : P1 → P1) (S0' : P0 → P0) (S1 r1 q1 : Q1 →+ Q1) (S0 r0 q0 : Q0 →+ Q0)
    (hS1 : ∀ e, S1 (pu1 e) = pu1 (S1' e)) (hS0 : ∀ p, S0 (pu0 p) = pu0 (S0' p))
    (h'' : P0 → EA.Cotangent) (Hq : Q0 →+ (extQ hπ EA).Cotangent)
    (hHq : ∀ p, Hq (pu0 p) = j1 hπ EA (h'' p))
    (EQ1 : ∀ e, j1 hπ EA (θ1 e) + D (j0 hπ EA (θ0 (dP e))) =
      j1 hπ EA (θ1 (S1' e)) + j1 hπ EA (h'' (dP e)))
    (EQ0 : ∀ p, j0 hπ EA (θ0 p) + (extQ hπ EA).cotangentComplex (D (j0 hπ EA (θ0 p))) =
      j0 hπ EA (θ0 (S0' p)) + (extQ hπ EA).cotangentComplex (j1 hπ EA (h'' p)))
    (hq : ∀ e, dQ (q1 e) = q0 (dQ e)) (hr : ∀ e, dQ (r1 e) = r0 (dQ e))
    (q1q : ∀ e, q1 (q1 e) = q1 e) (q0q : ∀ e, q0 (q0 e) = q0 e)
    (Sq0 : ∀ f, S0 (q0 f) = q0 f)
    (mv1 : ∀ e, e - q1 e = r1 e - S1 (r1 e)) (mv0 : ∀ f, f - q0 f = r0 f - S0 (r0 f)) :
    (∀ m, (extQ hπ EA).cotangentComplex m = 0 → ∃ q, q1 q = q ∧ dQ q = 0 ∧ t1 q = m) ∧
    (∀ q, q0 q = q → (∃ m, t0 q = (extQ hπ EA).cotangentComplex m) → ∃ e, q1 e = e ∧ dQ e = q) ∧
    (∀ y, ∃ q, q0 q = q ∧ ∃ m, y - t0 q = (extQ hπ EA).cotangentComplex m) := by
  let G : AddSubgroup (extQ hπ EA).Cotangent := (j1 hπ EA).toAddMonoidHom.range
  have kk : ∀ (v : EA.Ring) (hv : (show (extQ hπ EA).Ring from v) ∈ (extQ hπ EA).ker)
      (m : EA.Cotangent), j1 hπ EA m =
        D ((extQ hπ EA).cotangentComplex (Extension.Cotangent.mk ⟨_, hv⟩)) →
      ∃ m', j1 hπ EA m' = Extension.Cotangent.mk ⟨_, hv⟩ := by
    intro v hv m hm'
    rw [Extension.cotangentComplex_mk] at hm'
    have hp : (show (extQ hπ EA).Ring from τP v - v) ∈ (extQ hπ EA).ker := by
      change algebraMap A B (algebraMap EA.Ring A (τP v - v)) = 0
      rw [map_sub, h1, map_sub, hτ, sub_self]
    have h3 := of_mem_range_j1 hπ EA (τP v - v) hp ⟨m, hm'.trans (hD v hp)⟩
    rw [map_sub, h1] at h3
    exact mem_range_j1 hπ EA v hv (KB _ hv h3)
  let th1 : Q1 →+ G := t1.toAddMonoidHom.codRestrict G (fun q => by
    obtain ⟨e, rfl⟩ := hs1 q
    exact ⟨θ1 e, (ht1 e).symm⟩)
  let H : Q0 →+ G := Hq.codRestrict G (fun q => by
    obtain ⟨p, rfl⟩ := hs0 q
    exact ⟨h'' p, (hHq p).symm⟩)
  have hth1 : ∀ q, (th1 q : (extQ hπ EA).Cotangent) = t1 q := fun q => rfl
  have hH : ∀ q, (H q : (extQ hπ EA).Cotangent) = Hq q := fun q => rfl
  have core := weightZeroCore (E1 := Q1) (E0 := Q0) (M := G) (MB := (extQ hπ EA).Cotangent)
    (W := (extQ hπ EA).CotangentSpace) dQ.toAddMonoidHom t0.toAddMonoidHom th1
    ((extQ hπ EA).cotangentComplex.toAddMonoidHom.comp G.subtype) G.subtype
    (extQ hπ EA).cotangentComplex.toAddMonoidHom (fun m => rfl)
    (by
      rintro q ⟨_, m, rfl⟩ h
      obtain ⟨e, he, he'⟩ := exact_quot hπ EA dP dQ pu1 pu0 hs0 hd θ1 θ0 t1 t0 ht1 ht0 exA suA q m h
      exact ⟨e, he, Subtype.ext he'⟩)
    (by
      intro w
      have hw : w ∈ Submodule.span B (Set.range fun p : (extQ hπ EA).Ring =>
        (1 ⊗ₜ KaehlerDifferential.D k (extQ hπ EA).Ring p : (extQ hπ EA).CotangentSpace)) :=
        cot_span _ w
      have hsurj : ∃ y, j0 hπ EA y = w := by
        refine Submodule.span_induction (p := fun w _ => ∃ y, j0 hπ EA y = w) ?_ ⟨0, map_zero _⟩
          ?_ ?_ hw
        · rintro _ ⟨p, rfl⟩; exact ⟨_, j0_D hπ EA p⟩
        · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
        · rintro b _ _ ⟨y, rfl⟩
          obtain ⟨a, rfl⟩ := hπ b
          exact ⟨a • y, by rw [map_smul, algebraMap_smul]⟩
      obtain ⟨y, rfl⟩ := hsurj
      obtain ⟨p, m, rfl⟩ := suA y
      refine ⟨pu0 p, ⟨_, m, rfl⟩, ?_⟩
      change j0 hπ EA _ = t0 (pu0 p) + (extQ hπ EA).cotangentComplex (j1 hπ EA m)
      rw [map_add, ht0, j_comm])
    D.toAddMonoidHom
    (by
      rintro c ⟨⟨_, m, rfl⟩, hm⟩
      obtain ⟨⟨v, hv⟩, rfl⟩ := Extension.Cotangent.mk_surjective c
      obtain ⟨m', hm''⟩ := kk v hv m hm
      exact ⟨⟨_, m', rfl⟩, hm''⟩)
    S1 r1 q1 S0 r0 q0 H
    (by
      intro q
      obtain ⟨e, rfl⟩ := hs1 q
      change t1 (pu1 e - S1 (pu1 e)) = Hq (dQ (pu1 e)) - D (t0 (dQ (pu1 e)))
      rw [map_sub, hS1, ht1, ht1, hd, hHq, ht0]
      have := EQ1 e
      rw [sub_eq_sub_iff_add_eq_add, this]; abel)
    (by
      intro q
      obtain ⟨p, rfl⟩ := hs0 q
      change t0 (pu0 p - S0 (pu0 p)) =
        (extQ hπ EA).cotangentComplex (Hq (pu0 p) - D (t0 (pu0 p)))
      rw [map_sub, hS0, ht0, ht0, hHq, map_sub]
      have := EQ0 p
      rw [sub_eq_sub_iff_add_eq_add, this]; abel)
    hq hr q1q q0q Sq0 mv1 mv0
  obtain ⟨ca, cb, cc⟩ := core
  refine ⟨fun m hm => ca m hm, fun q hq' ⟨m, hm⟩ => cb q hq' ⟨m, hm.symm⟩, fun y => ?_⟩
  obtain ⟨q, hq', m, hm⟩ := cc y
  exact ⟨q, hq', m, hm.symm⟩

end

/-! ### Semilinear maps of naive cotangent complexes -/

noncomputable section

open _root_.Algebra CategoryTheory Opposite Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open scoped TensorProduct

variable {k T : Type} [CommRing k] [CommRing T] [Algebra k T] (E : Extension.{0} k T)
  {k' T' : Type} [CommRing k'] [CommRing T'] [Algebra k' T'] (E' : Extension.{0} k' T')
  (σ : T →+* T') (g : E.Ring →+* E'.Ring)
  (hg : ∀ p, algebraMap E'.Ring T' (g p) = σ (algebraMap E.Ring T p))

private theorem exists_cot_lift_semi {N : Type} [AddCommGroup N] [Module T' N] (D : E.Ring →+ N)
    (hmul : ∀ p q, D (p * q) = σ (algebraMap E.Ring T p) • D q + σ (algebraMap E.Ring T q) • D p)
    (halg : ∀ a, D (algebraMap k E.Ring a) = 0) :
    ∃ f : E.CotangentSpace →+ N, (∀ t y, f (t • y) = σ t • f y) ∧
      ∀ p, f (1 ⊗ₜ KaehlerDifferential.D k E.Ring p) = D p := by
  let _ : Module T N := Module.compHom N σ
  obtain ⟨f, hf⟩ := exists_cot_lift E D hmul halg
  exact ⟨f.toAddMonoidHom, fun t y => map_smul f t y, hf⟩

private theorem cot_ext_semi {N : Type} [AddCommGroup N] [Module T' N]
    (f f' : E.CotangentSpace →+ N)
    (hf : ∀ t y, f (t • y) = σ t • f y) (hf' : ∀ t y, f' (t • y) = σ t • f' y)
    (h : ∀ p : E.Ring, f (1 ⊗ₜ KaehlerDifferential.D k E.Ring p) =
      f' (1 ⊗ₜ KaehlerDifferential.D k E.Ring p)) (y) : f y = f' y :=
  cot_ext E σ { toFun := f, map_add' := map_add f, map_smul' := hf }
    { toFun := f', map_add' := map_add f', map_smul' := hf' } h y

include hg in
private theorem ker_map (u : E.ker) : g u ∈ E'.ker := by
  change algebraMap E'.Ring T' (g u) = 0
  rw [hg, show algebraMap E.Ring T u = 0 from u.2, map_zero]

private theorem exists_conormal_map : ∃ f1 : E.Cotangent →+ E'.Cotangent,
    (∀ t m, f1 (t • m) = σ t • f1 m) ∧
      ∀ u : E.ker, f1 (Extension.Cotangent.mk u) =
        Extension.Cotangent.mk ⟨g u, ker_map E E' σ g hg u⟩ := by
  let G : E.ker →+ E'.Cotangent :=
    { toFun := fun u => Extension.Cotangent.mk ⟨g u, ker_map E E' σ g hg u⟩
      map_zero' := by
        refine Eq.trans ?_ (map_zero (Extension.Cotangent.mk (P := E')))
        exact mk_eq (map_zero g)
      map_add' := fun u v => by
        refine Eq.trans ?_ (map_add (Extension.Cotangent.mk (P := E')) _ _)
        exact mk_eq (map_add g _ _) }
  have hG : ∀ u v : E.ker, Extension.Cotangent.mk u = Extension.Cotangent.mk v → G u = G v := by
    intro u v h
    rw [Extension.Cotangent.mk_eq_mk_iff_sub_mem] at h
    change Extension.Cotangent.mk _ = Extension.Cotangent.mk _
    rw [Extension.Cotangent.mk_eq_mk_iff_sub_mem]
    change g u - g v ∈ _
    rw [← map_sub]
    have h2 := Ideal.mem_map_of_mem g h
    rw [Ideal.map_pow] at h2
    have hle : E.ker.map g ≤ E'.ker := by
      refine Ideal.map_le_iff_le_comap.2 fun p hp => ?_
      exact Ideal.mem_comap.2 (ker_map E E' σ g hg ⟨p, hp⟩)
    exact Ideal.pow_right_mono hle 2 h2
  have hs := Extension.Cotangent.mk_surjective (P := E)
  have hr : ∀ m, Extension.Cotangent.mk (Function.surjInv hs m) = m := Function.surjInv_eq hs
  have key : ∀ u, G (Function.surjInv hs (Extension.Cotangent.mk u)) = G u := fun u =>
    hG _ _ (hr _)
  let f1 : E.Cotangent →+ E'.Cotangent :=
    { toFun := fun m => G (Function.surjInv hs m)
      map_zero' := by
        have := key 0
        rwa [map_zero, map_zero] at this
      map_add' := fun m m' => by
        rw [← map_add]
        refine hG _ _ ?_
        rw [hr, map_add, hr, hr] }
  refine ⟨f1, fun t m => ?_, fun u => key u⟩
  obtain ⟨u, rfl⟩ := hs m
  obtain ⟨p, rfl⟩ := E.algebraMap_surjective t
  have h1 : algebraMap E.Ring T p • Extension.Cotangent.mk u = Extension.Cotangent.mk (p • u) := by
    rw [map_smul, algebraMap_smul]
  rw [h1]
  refine (key _).trans ?_
  refine Eq.trans ?_ (congrArg (σ (algebraMap E.Ring T p) • ·) (key u)).symm
  change Extension.Cotangent.mk _ = σ (algebraMap E.Ring T p) • Extension.Cotangent.mk _
  rw [← hg, ← mk_mul (E := E') (g p) ⟨g u, _⟩ (E'.ker.mul_mem_left _ (ker_map E E' σ g hg u))]
  exact mk_eq (map_mul g _ _)

variable (β : k →+* k') (hβ : ∀ r, g (algebraMap k E.Ring r) = algebraMap k' E'.Ring (β r))
include hg hβ

private theorem exists_differential_map : ∃ f0 : E.CotangentSpace →+ E'.CotangentSpace,
    (∀ t m, f0 (t • m) = σ t • f0 m) ∧
      ∀ p, f0 (1 ⊗ₜ KaehlerDifferential.D k E.Ring p) =
        1 ⊗ₜ KaehlerDifferential.D k' E'.Ring (g p) := by
  refine exists_cot_lift_semi E σ (N := E'.CotangentSpace)
    { toFun := fun p => 1 ⊗ₜ KaehlerDifferential.D k' E'.Ring (g p)
      map_zero' := by rw [map_zero, map_zero, TensorProduct.tmul_zero]
      map_add' := fun p q => by rw [map_add, map_add, TensorProduct.tmul_add] }
    (fun p q => ?_) (fun r => ?_)
  · change (1 : T') ⊗ₜ KaehlerDifferential.D k' E'.Ring (g (p * q)) = _
    rw [map_mul, Derivation.leibniz, TensorProduct.tmul_add, one_tmul_smul, one_tmul_smul, hg, hg]
    rfl
  · change (1 : T') ⊗ₜ KaehlerDifferential.D k' E'.Ring (g (algebraMap k E.Ring r)) = _
    rw [hβ, Derivation.map_algebraMap, TensorProduct.tmul_zero]

/-- A pair of maps induced by a map of presentations. -/
private theorem exists_naive_map : ∃ (f1 : E.Cotangent →+ E'.Cotangent)
    (f0 : E.CotangentSpace →+ E'.CotangentSpace),
    (∀ t m, f1 (t • m) = σ t • f1 m) ∧ (∀ t m, f0 (t • m) = σ t • f0 m) ∧
    (∀ (u : E.ker) (h : g u ∈ E'.ker), f1 (Extension.Cotangent.mk u) =
        Extension.Cotangent.mk ⟨g u, h⟩) ∧
    (∀ p, f0 (1 ⊗ₜ KaehlerDifferential.D k E.Ring p) =
        1 ⊗ₜ KaehlerDifferential.D k' E'.Ring (g p)) ∧
    ∀ m, E'.cotangentComplex (f1 m) = f0 (E.cotangentComplex m) := by
  obtain ⟨f1, s1, h1⟩ := exists_conormal_map E E' σ g hg
  obtain ⟨f0, s0, h0⟩ := exists_differential_map E E' σ g hg β hβ
  refine ⟨f1, f0, s1, s0, fun u _ => h1 u, h0, fun m => ?_⟩
  obtain ⟨u, rfl⟩ := Extension.Cotangent.mk_surjective m
  rw [h1, Extension.cotangentComplex_mk, Extension.cotangentComplex_mk, h0]

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {R : PolynomialResolution A B}
  {b : A →+* k} {e : B →+* T} {E}

/-- Push a lift along a map of presentations. -/
private def pushLift (l : Lift R E b e) (b' : A →+* k') (e' : B →+* T') (hb : ∀ a, b' a = β (b a))
    (he : ∀ r, e' r = σ (e r)) : Lift R E' b' e' where
  hom := g.comp l.hom
  aug r := by rw [RingHom.comp_apply, hg, l.aug, he]
  base r := by rw [RingHom.comp_apply, l.base, hβ, hb]

private theorem nl_push (l : Lift R E b e) (b' : A →+* k') (e' : B →+* T')
    (hb : ∀ a, b' a = β (b a))
    (he : ∀ r, e' r = σ (e r)) {f1 : E.Cotangent →+ E'.Cotangent}
    {f0 : E.CotangentSpace →+ E'.CotangentSpace}
    (s1 : ∀ t m, f1 (t • m) = σ t • f1 m) (s0 : ∀ t m, f0 (t • m) = σ t • f0 m)
    (h1 : ∀ (u : E.ker) (h : g u ∈ E'.ker), f1 (Extension.Cotangent.mk u) =
        Extension.Cotangent.mk ⟨g u, h⟩)
    (h0 : ∀ p, f0 (1 ⊗ₜ KaehlerDifferential.D k E.Ring p) =
        1 ⊗ₜ KaehlerDifferential.D k' E'.Ring (g p)) :
    (∀ ω, nl1 (pushLift E' σ g hg β hβ l b' e' hb he) ω = f1 (nl1 l ω)) ∧
      ∀ ω, nl0 (pushLift E' σ g hg β hβ l b' e' hb he) ω = f0 (nl0 l ω) := by
  refine ⟨fun ω => ?_, fun ω => ?_⟩
  · refine lift_unique R 1 e' _
      { toFun := fun ω => f1 (nl1 l ω)
        map_add' := fun a b => by rw [map_add, map_add]
        map_smul' := fun r ω => by rw [(nl1 l).map_smulₛₗ, s1, he] } (fun q => ?_) ω
    change _ = f1 (nl1 l (del R 1 q))
    rw [nl1_del, nl1_del, h1 _ (by
      change g (l.hom _ - l.hom _) ∈ _
      rw [map_sub]
      exact face_mem (pushLift E' σ g hg β hβ l b' e' hb he) q)]
    exact mk_eq (map_sub g _ _).symm
  · refine lift_unique R 0 e' _
      { toFun := fun ω => f0 (nl0 l ω)
        map_add' := fun a b => by rw [map_add, map_add]
        map_smul' := fun r ω => by rw [(nl0 l).map_smulₛₗ, s0, he] } (fun r => ?_) ω
    change _ = f0 (nl0 l (del R 0 r))
    rw [nl0_del, nl0_del, h0]
    rfl

end

/-! ### Commuting squares on stalks -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.CotangentSquareResolutionMaps
open MathlibExt.AlgebraicGeometry.GlobalCotangentSquareMaps

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {S : SchemeSquare f f'}
  {C : CotangentNormalization f} {C' : CotangentNormalization f'} (M : SquareMap S C C')
  (a : AffineSquare S) (w : X') (hw : w ∈ a.changed.source) (x : X) (hx : x ∈ a.original.source)
  (h : S.top w = x)

private theorem exists_sqB (n : ℕ) :
    ∃ s : BT (eg a.original x hx) (Lam (C.resolution a.original) n) →+
      BT (eg a.changed w hw) (Lam (C'.resolution a.changed) n),
    (∀ t k, s (t • k) = lmap S.top w x h t • s k) ∧
      ∀ ω, s (inc _ ω) = inc _ (sqL M a n ω) := by
  refine (inc_isExt _ _).lift_semi (lmap S.top w x h)
    ((inc (eg a.changed w hw)).toAddMonoidHom.comp (sqL M a n)) fun r ω => ?_
  change inc _ (sqL M a n (r • ω)) = lmap S.top w x h (eg a.original x hx r) • inc _ (sqL M a n ω)
  rw [sqL_smul, (inc _).map_smulₛₗ, lmap_eg a w hw x hx h]

/-- The base-changed square map on resolutions. -/
private def sqB (n : ℕ) : BT (eg a.original x hx) (Lam (C.resolution a.original) n) →+
    BT (eg a.changed w hw) (Lam (C'.resolution a.changed) n) :=
  (exists_sqB M a w hw x hx h n).choose

private theorem sqB_smul (n : ℕ) (t k) : sqB M a w hw x hx h n (t • k) =
    lmap S.top w x h t • sqB M a w hw x hx h n k := (exists_sqB M a w hw x hx h n).choose_spec.1 t k

private theorem sqB_inc (n : ℕ) (ω) : sqB M a w hw x hx h n (inc _ ω) = inc _ (sqL M a n ω) :=
  (exists_sqB M a w hw x hx h n).choose_spec.2 ω

/-- The square map on cocycles of degree zero. -/
private def kapZ : LZ C.complex x →+ LZ C'.complex w where
  toFun l := ⟨kap M w x h 0 l.1, by
    refine (kap_d M w x h 0 1 l.1).trans ?_
    refine (congrArg (fun y => ((SC w).map M.cochain).f 1 (pl S.top w x h (C.complex.X 1) y))
      (show ((SC x).obj C.complex).d (-((0 : ℕ) : ℤ)) 1 l.1 = 0 from l.2)).trans ?_
    rw [map_zero]
    exact map_zero _⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' l l' := Subtype.ext (map_add _ _ _)

private theorem sqMaps_stalk : SqMaps (lmap S.top w x h)
    (bd1 (C.resolution a.original) (eg a.original x hx)) (dL C.complex x 1) (dLZ C.complex x)
    (ux1 C a.original x hx) (ux0 C a.original x hx)
    (bd1 (C'.resolution a.changed) (eg a.changed w hw)) (dL C'.complex w 1) (dLZ C'.complex w)
    (ux1 C' a.changed w hw) (ux0 C' a.changed w hw)
    (kap M w x h 2) (kap M w x h 1) (kapZ M w x h) (sqB M a w hw x hx h 1)
    (sqB M a w hw x hx h 0) where
  sκ2 := kap_smul M w x h 2
  sκ1 := kap_smul M w x h 1
  ss1 := sqB_smul M a w hw x hx h 1
  ss0 := sqB_smul M a w hw x hx h 0
  κe2 l := (kap_d M w x h 2 (-((1 : ℕ) : ℤ)) l).symm
  κe1 l := Subtype.ext (kap_d M w x h 1 (-((0 : ℕ) : ℤ)) l).symm
  sd := by
    refine (inc_isExt _ _).eq (lmap S.top w x h)
      ((bd1 (C'.resolution a.changed) (eg a.changed w hw)).toAddMonoidHom.comp
        (sqB M a w hw x hx h 1))
      ((sqB M a w hw x hx h 0).comp
        (bd1 (C.resolution a.original) (eg a.original x hx)).toAddMonoidHom)
      (fun t k => ?_) (fun t k => ?_) (fun ω => ?_)
    · change bd1 _ _ (sqB M a w hw x hx h 1 (t • k)) = _ • bd1 _ _ (sqB M a w hw x hx h 1 k)
      rw [sqB_smul, map_smul]
    · change sqB M a w hw x hx h 0 (bd1 _ _ (t • k)) = _ • sqB M a w hw x hx h 0 (bd1 _ _ k)
      rw [map_smul, sqB_smul]
    · change bd1 _ _ (sqB M a w hw x hx h 1 (inc _ ω)) = sqB M a w hw x hx h 0 (bd1 _ _ (inc _ ω))
      rw [sqB_inc, btMap_inc, btMap_inc, sqB_inc]
      exact congrArg _ (sqL_d M a 1 0 ω)
  κu1 := by
    refine (inc_isExt _ _).eq (lmap S.top w x h)
      ((kap M w x h 1).comp (ux1 C a.original x hx).toAddMonoidHom)
      ((ux1 C' a.changed w hw).toAddMonoidHom.comp (sqB M a w hw x hx h 1))
      (fun t k => ?_) (fun t k => ?_) (fun ω => ?_)
    · change kap M w x h 1 (ux1 C a.original x hx (t • k)) = _ • kap M w x h 1 (ux1 _ _ _ _ k)
      rw [map_smul, kap_smul]
    · change ux1 C' a.changed w hw (sqB M a w hw x hx h 1 (t • k)) =
        _ • ux1 C' a.changed w hw (sqB M a w hw x hx h 1 k)
      rw [sqB_smul, map_smul]
    · change kap M w x h 1 (ux1 C a.original x hx (inc _ ω)) =
        ux1 C' a.changed w hw (sqB M a w hw x hx h 1 (inc _ ω))
      rw [sqB_inc, btLift_inc, btLift_inc]
      exact kap_gm M a w hw x hx h 1 ω
  κu0 := by
    refine (inc_isExt _ _).eq (lmap S.top w x h)
      ((kapZ M w x h).comp (ux0 C a.original x hx).toAddMonoidHom)
      ((ux0 C' a.changed w hw).toAddMonoidHom.comp (sqB M a w hw x hx h 0))
      (fun t k => ?_) (fun t k => ?_) (fun ω => ?_)
    · change kapZ M w x h (ux0 C a.original x hx (t • k)) = _ • kapZ M w x h (ux0 _ _ _ _ k)
      rw [map_smul]
      exact Subtype.ext (kap_smul M w x h 0 t _)
    · change ux0 C' a.changed w hw (sqB M a w hw x hx h 0 (t • k)) =
        _ • ux0 C' a.changed w hw (sqB M a w hw x hx h 0 k)
      rw [sqB_smul, map_smul]
    · change kapZ M w x h (ux0 C a.original x hx (inc _ ω)) =
        ux0 C' a.changed w hw (sqB M a w hw x hx h 0 (inc _ ω))
      rw [sqB_inc, btLift_inc, btLift_inc]
      exact Subtype.ext (kap_gm M a w hw x hx h 0 ω)

end

/-! ### Lifts of resolutions and homotopies between them -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.CotangentSquareResolutionMaps
open MathlibExt.AlgebraicGeometry.GlobalCotangentSquareMaps

private theorem bt_homotopy {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {R : PolynomialResolution A B} {T k' T' : Type} [CommRing T] [CommRing k'] [CommRing T']
    [Algebra k' T'] {E' : Algebra.Extension.{0} k' T'} (eT : B →+* T) (ρ : T →+* T')
    {b' : A →+* k'} {e' : B →+* T'} (he : ∀ r, e' r = ρ (eT r)) (l l' : Lift R E' b' e')
    (F1 G1 : BT eT (Lam R 1) →+ E'.Cotangent) (F0 G0 : BT eT (Lam R 0) →+ E'.CotangentSpace)
    (sF1 : ∀ t k, F1 (t • k) = ρ t • F1 k) (sG1 : ∀ t k, G1 (t • k) = ρ t • G1 k)
    (sF0 : ∀ t k, F0 (t • k) = ρ t • F0 k) (sG0 : ∀ t k, G0 (t • k) = ρ t • G0 k)
    (hF1 : ∀ ω, F1 (inc _ ω) = nl1 l' ω) (hG1 : ∀ ω, G1 (inc _ ω) = nl1 l ω)
    (hF0 : ∀ ω, F0 (inc _ ω) = nl0 l' ω) (hG0 : ∀ ω, G0 (inc _ ω) = nl0 l ω) :
    ∃ K : BT eT (Lam R 0) →+ E'.Cotangent, (∀ t k, K (t • k) = ρ t • K k) ∧
      (∀ k, F1 k = G1 k + K (bd1 R eT k)) ∧ ∀ k, F0 k = G0 k + E'.cotangentComplex (K k) := by
  obtain ⟨H, h0, h1⟩ := exists_homotopy l l'
  obtain ⟨K, sK, hK⟩ := (inc_isExt eT (Lam R 0)).lift_semi ρ H.toAddMonoidHom (fun a p => by
    change H (a • p) = _
    rw [H.map_smulₛₗ, he]
    rfl)
  change ∀ ω, K (inc _ ω) = H ω at hK
  refine ⟨K, sK, ?_, ?_⟩
  · refine (inc_isExt eT (Lam R 1)).eq ρ F1 (G1 + K.comp (bd1 R eT).toAddMonoidHom) sF1
      (fun t k => ?_) (fun ω => ?_)
    · change G1 (t • k) + K (bd1 R eT (t • k)) = ρ t • (G1 k + K (bd1 R eT k))
      rw [sG1, map_smul, sK, smul_add]
    · change F1 (inc _ ω) = G1 (inc _ ω) + K (bd1 R eT (inc _ ω))
      rw [hF1, hG1, btMap_inc, hK]
      exact h1 ω
  · refine (inc_isExt eT (Lam R 0)).eq ρ F0 (G0 + E'.cotangentComplex.toAddMonoidHom.comp K) sF0
      (fun t k => ?_) (fun ω => ?_)
    · change G0 (t • k) + E'.cotangentComplex (K (t • k)) =
        ρ t • (G0 k + E'.cotangentComplex (K k))
      rw [sG0, sK, map_smul, smul_add]
    · change F0 (inc _ ω) = G0 (inc _ ω) + E'.cotangentComplex (K (inc _ ω))
      rw [hF0, hG0, hK]
      exact h0 ω

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {S : SchemeSquare f f'}
  {C : CotangentNormalization f} {C' : CotangentNormalization f'} (M : SquareMap S C C')
  (a : AffineSquare S) {k T : Type} [CommRing k] [CommRing T] [Algebra k T]
  {E : Algebra.Extension.{0} k T} {b' : a.changed.base →+* k} {e' : a.changed.ring →+* T}

/-- Restrict a lift along a square. -/
private def pullSq (l : Lift (C'.resolution a.changed) E b' e') (b : a.original.base →+* k)
    (e : a.original.ring →+* T) (hb : ∀ r, b r = b' (baseRingMap S a r))
    (he : ∀ r, e r = e' (sourceRingMap S a r)) : Lift (C.resolution a.original) E b e where
  hom := l.hom.comp ((M.resolution a).polynomialMap _)
  aug r := by
    rw [RingHom.comp_apply, l.aug, he]
    exact congrArg e' ((M.resolution a).augmentation (op ⦋0⦌) r)
  base r := by
    rw [RingHom.comp_apply, (M.resolution a).scalar, l.base, hb]

private theorem nl_pullSq (l : Lift (C'.resolution a.changed) E b' e') (b : a.original.base →+* k)
    (e : a.original.ring →+* T) (hb : ∀ r, b r = b' (baseRingMap S a r))
    (he : ∀ r, e r = e' (sourceRingMap S a r)) :
    (∀ ω, nl1 l (sqL M a 1 ω) = nl1 (pullSq M a l b e hb he) ω) ∧
      ∀ ω, nl0 l (sqL M a 0 ω) = nl0 (pullSq M a l b e hb he) ω := by
  refine ⟨fun ω => ?_, fun ω => ?_⟩
  · refine lift_unique _ 1 e
      { toFun := fun ω => nl1 l (sqL M a 1 ω)
        map_add' := fun a b => by rw [map_add, map_add]
        map_smul' := fun r ω => by rw [sqL_smul, (nl1 l).map_smulₛₗ, he] } _ (fun q => ?_) ω
    change nl1 l (sqL M a 1 (del _ 1 q)) = _
    rw [sqL_del, nl1_del, nl1_del]
    refine mk_eq ?_
    change _ = l.hom ((M.resolution a).polynomialMap _ (face _ 0 0 q)) -
      l.hom ((M.resolution a).polynomialMap _ (face _ 0 1 q))
    have hs : ∀ i, (M.resolution a).polynomialMap _ (face (C.resolution a.original) 0 i q) =
        face (C'.resolution a.changed) 0 i ((M.resolution a).polynomialMap _ q) :=
      fun i => (M.resolution a).simplicial _ q
    rw [hs, hs]
  · refine lift_unique _ 0 e
      { toFun := fun ω => nl0 l (sqL M a 0 ω)
        map_add' := fun a b => by rw [map_add, map_add]
        map_smul' := fun r ω => by rw [sqL_smul, (nl0 l).map_smulₛₗ, he] } _ (fun r => ?_) ω
    change nl0 l (sqL M a 0 (del _ 0 r)) = _
    rw [sqL_del, nl0_del, nl0_del]
    rfl

/-- Extend the naive comparison to the base change. -/
private theorem exists_bt_nl {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {R : PolynomialResolution A B} {O : Type} [CommRing O] (eO : B →+* O) (σ : O →+* T)
    {b : A →+* k} {e : B →+* T} (he : ∀ r, e r = σ (eO r)) (l : Lift R E b e) :
    ∃ (v1 : BT eO (Lam R 1) →+ E.Cotangent) (v0 : BT eO (Lam R 0) →+ E.CotangentSpace),
      (∀ t k, v1 (t • k) = σ t • v1 k) ∧ (∀ t k, v0 (t • k) = σ t • v0 k) ∧
      (∀ ω, v1 (inc _ ω) = nl1 l ω) ∧ (∀ ω, v0 (inc _ ω) = nl0 l ω) ∧
      (∀ k, E.cotangentComplex (v1 k) = v0 (bd1 R eO k)) ∧ ∀ k, v1 (bd2 R eO k) = 0 := by
  obtain ⟨v1, s1, h1⟩ := (inc_isExt eO (Lam R 1)).lift_semi σ (nl1 l).toAddMonoidHom (fun a p => by
    change nl1 l (a • p) = _
    rw [(nl1 l).map_smulₛₗ, he]; rfl)
  obtain ⟨v0, s0, h0⟩ := (inc_isExt eO (Lam R 0)).lift_semi σ (nl0 l).toAddMonoidHom (fun a p => by
    change nl0 l (a • p) = _
    rw [(nl0 l).map_smulₛₗ, he]; rfl)
  change ∀ ω, v1 (inc _ ω) = nl1 l ω at h1
  change ∀ ω, v0 (inc _ ω) = nl0 l ω at h0
  refine ⟨v1, v0, s1, s0, h1, h0, ?_, ?_⟩
  · refine (inc_isExt eO (Lam R 1)).eq σ (E.cotangentComplex.toAddMonoidHom.comp v1)
      (v0.comp (bd1 R eO).toAddMonoidHom) (fun t k => ?_) (fun t k => ?_) (fun ω => ?_)
    · change E.cotangentComplex (v1 (t • k)) = σ t • E.cotangentComplex (v1 k)
      rw [s1, map_smul]
    · change v0 (bd1 R eO (t • k)) = σ t • v0 (bd1 R eO k)
      rw [map_smul, s0]
    · change E.cotangentComplex (v1 (inc _ ω)) = v0 (bd1 R eO (inc _ ω))
      rw [h1, btMap_inc, h0]
      exact nl_comm l ω
  · refine (inc_isExt eO (Lam R 2)).eq σ (v1.comp (bd2 R eO).toAddMonoidHom) 0
      (fun t k => ?_) (fun t k => ?_) (fun ω => ?_)
    · change v1 (bd2 R eO (t • k)) = σ t • v1 (bd2 R eO k)
      rw [map_smul, s1]
    · simp
    · change v1 (bd2 R eO (inc _ ω)) = 0
      rw [btMap_inc, h1]
      exact nl1_dA2 R l ω

end

/-! ### Square maps and naive cotangent complexes -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry Simplicial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.CotangentSquareResolutionMaps
open MathlibExt.AlgebraicGeometry.GlobalCotangentSquareMaps

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {S : SchemeSquare f f'}
  {C : CotangentNormalization f} {C' : CotangentNormalization f'} (M : SquareMap S C C')
  (a : AffineSquare S) (w : X') (hw : w ∈ a.changed.source) (x : X) (hx : x ∈ a.original.source)
  (h : S.top w = x)

/-- Comparison of a square with a map of presentations, over a map from the target stalk. -/
private theorem square_homotopy {k k' T : Type} [CommRing k] [CommRing k'] [CommRing T]
    [Algebra k (X.presheaf.stalk x)] [Algebra k' T]
    {E : Algebra.Extension.{0} k (X.presheaf.stalk x)}
    {E' : Algebra.Extension.{0} k' T} (g : E.Ring →+* E'.Ring) (ρ : X.presheaf.stalk x →+* T)
    (hg : ∀ p, algebraMap E'.Ring T (g p) = ρ (algebraMap E.Ring _ p)) (β : k →+* k')
    (hβ : ∀ r, g (algebraMap k E.Ring r) = algebraMap k' E'.Ring (β r))
    {f1 : E.Cotangent →+ E'.Cotangent} {f0 : E.CotangentSpace →+ E'.CotangentSpace}
    (s1 : ∀ t m, f1 (t • m) = ρ t • f1 m) (s0 : ∀ t m, f0 (t • m) = ρ t • f0 m)
    (h1 : ∀ (u : E.ker) (h : g u ∈ E'.ker), f1 (Algebra.Extension.Cotangent.mk u) =
        Algebra.Extension.Cotangent.mk ⟨g u, h⟩)
    (h0 : ∀ p, f0 (1 ⊗ₜ KaehlerDifferential.D k E.Ring p) =
        1 ⊗ₜ KaehlerDifferential.D k' E'.Ring (g p))
    {b : a.original.base →+* k} (l : Lift (C.resolution a.original) E b (eg a.original x hx))
    (σ : X'.presheaf.stalk w →+* T) (hσ : ∀ r, σ (lmap S.top w x h r) = ρ r)
    {b' : a.changed.base →+* k'} {e' : a.changed.ring →+* T}
    (he' : ∀ r, e' r = σ (eg a.changed w hw r)) (l' : Lift (C'.resolution a.changed) E' b' e')
    (hb : ∀ r, β (b r) = b' (baseRingMap S a r))
    {v1 : BT (eg a.changed w hw) (Lam (C'.resolution a.changed) 1) →+ E'.Cotangent}
    {v0 : BT (eg a.changed w hw) (Lam (C'.resolution a.changed) 0) →+ E'.CotangentSpace}
    (sv1 : ∀ t k, v1 (t • k) = σ t • v1 k) (sv0 : ∀ t k, v0 (t • k) = σ t • v0 k)
    (hv1 : ∀ ω, v1 (inc _ ω) = nl1 l' ω) (hv0 : ∀ ω, v0 (inc _ ω) = nl0 l' ω) :
    ∃ K : BT (eg a.original x hx) (Lam (C.resolution a.original) 0) →+ E'.Cotangent,
      (∀ t k, K (t • k) = ρ t • K k) ∧
      (∀ k, v1 (sqB M a w hw x hx h 1 k) = f1 (btLift _ (nl1 l) k) + K (bd1 _ _ k)) ∧
      ∀ k, v0 (sqB M a w hw x hx h 0 k) = f0 (btLift _ (nl0 l) k) + E'.cotangentComplex (K k) := by
  have he0 : ∀ r, ρ (eg a.original x hx r) = e' (sourceRingMap S a r) := fun r => by
    rw [he', ← lmap_eg a w hw x hx h, hσ]
  let e0 : a.original.ring →+* T := ρ.comp (eg a.original x hx)
  let l1 := pushLift E' ρ g hg β hβ l (β.comp b) e0 (fun _ => rfl) (fun _ => rfl)
  let l2 := pullSq M a l' (β.comp b) e0 hb he0
  obtain ⟨p1, p0⟩ := nl_push E' ρ g hg β hβ l (β.comp b) e0 (fun _ => rfl) (fun _ => rfl)
    s1 s0 h1 h0
  obtain ⟨u1, u0⟩ := nl_pullSq M a l' (β.comp b) e0 hb he0
  refine bt_homotopy (eg a.original x hx) ρ (fun _ => rfl) l1 l2
    (v1.comp (sqB M a w hw x hx h 1)) (f1.comp (btLift _ (nl1 l)).toAddMonoidHom)
    (v0.comp (sqB M a w hw x hx h 0)) (f0.comp (btLift _ (nl0 l)).toAddMonoidHom)
    (fun t k => ?_) (fun t k => ?_) (fun t k => ?_) (fun t k => ?_)
    (fun ω => ?_) (fun ω => ?_) (fun ω => ?_) (fun ω => ?_)
  · change v1 (sqB M a w hw x hx h 1 (t • k)) = _ • v1 (sqB M a w hw x hx h 1 k)
    rw [sqB_smul, sv1, hσ]
  · change f1 (btLift _ (nl1 l) (t • k)) = _ • f1 (btLift _ (nl1 l) k)
    rw [map_smul, s1]
  · change v0 (sqB M a w hw x hx h 0 (t • k)) = _ • v0 (sqB M a w hw x hx h 0 k)
    rw [sqB_smul, sv0, hσ]
  · change f0 (btLift _ (nl0 l) (t • k)) = _ • f0 (btLift _ (nl0 l) k)
    rw [map_smul, s0]
  · change v1 (sqB M a w hw x hx h 1 (inc _ ω)) = _
    rw [sqB_inc, hv1]; exact u1 ω
  · change f1 (btLift _ (nl1 l) (inc _ ω)) = _
    rw [btLift_inc]; exact (p1 ω).symm
  · change v0 (sqB M a w hw x hx h 0 (inc _ ω)) = _
    rw [sqB_inc, hv0]; exact u0 ω
  · change f0 (btLift _ (nl0 l) (inc _ ω)) = _
    rw [btLift_inc]; exact (p0 ω).symm

end

/-! ### Homology of stalk complexes -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{0}} (x : X) (n : ℤ)

/-- Homology commutes with stalks. -/
private def stalkHom (E : Complex X) :
    ((SC x).obj E).homology n ≅ (stalkF x).obj (E.homology n) :=
  (E.sc n).mapHomologyIso (stalkF x)

private theorem stalkHom_nat {E L : Complex X} (g : E ⟶ L) :
    HomologicalComplex.homologyMap ((SC x).map g) n ≫ (stalkHom x n L).hom =
      (stalkHom x n E).hom ≫ (stalkF x).map (HomologicalComplex.homologyMap g n) :=
  ShortComplex.mapHomologyIso_hom_naturality (F := stalkF x) (S₁ := E.sc n) (S₂ := L.sc n)
    (φ := (HomologicalComplex.shortComplexFunctor X.Modules (.up ℤ) n).map g)

/-- The derived homology functor commutes with stalks. -/
private def stalkHQ (E : Complex X) :
    (stalkF x).obj ((DerivedCategory.homologyFunctor X.Modules n).obj (DerivedCategory.Q.obj E)) ≅
      ((SC x).obj E).homology n :=
  (stalkF x).mapIso ((DerivedCategory.homologyFunctorFactors X.Modules n).app E) ≪≫
    (stalkHom x n E).symm

private theorem stalkHQ_nat {E L : Complex X} (g : E ⟶ L) :
    (stalkF x).map ((DerivedCategory.homologyFunctor X.Modules n).map (DerivedCategory.Q.map g)) ≫
      (stalkHQ x n L).hom =
        (stalkHQ x n E).hom ≫ HomologicalComplex.homologyMap ((SC x).map g) n := by
  have h1 := stalkHom_nat x n g
  have h2 : (stalkF x).map (HomologicalComplex.homologyMap g n) ≫ (stalkHom x n L).inv =
      (stalkHom x n E).inv ≫ HomologicalComplex.homologyMap ((SC x).map g) n := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h3 := congrArg (stalkF x).map
    (DerivedCategory.homologyFunctorFactors_hom_naturality g n)
  rw [Functor.map_comp, Functor.map_comp] at h3
  simp only [stalkHQ, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
    Category.assoc]
  rw [← h2, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem stalkHQ_map {E L : Complex X}
    (φ : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj L)
    (ψ : (SC x).obj E ⟶ (SC x).obj L) (h : stalkQ x φ = DerivedCategory.Q.map ψ) :
    (stalkF x).map ((DerivedCategory.homologyFunctor X.Modules n).map φ) ≫ (stalkHQ x n L).hom =
      (stalkHQ x n E).hom ≫ HomologicalComplex.homologyMap ψ n := by
  obtain ⟨E', s, hs, g, rfl⟩ := DerivedCategory.right_fac φ
  have h1 : DerivedCategory.Q.map ((SC x).map s ≫ ψ) = DerivedCategory.Q.map ((SC x).map g) := by
    rw [Functor.map_comp, ← h, ← stalkQ_map, ← stalkQ_comp, IsIso.hom_inv_id_assoc, stalkQ_map]
  have h2 : HomologicalComplex.homologyMap ((SC x).map s) n ≫ HomologicalComplex.homologyMap ψ n =
      HomologicalComplex.homologyMap ((SC x).map g) n := by
    rw [← HomologicalComplex.homologyMap_comp]
    have h3 := congrArg (DerivedCategory.homologyFunctor _ n).map h1
    have h4 := DerivedCategory.homologyFunctorFactors_hom_naturality ((SC x).map s ≫ ψ) n
    have h5 := DerivedCategory.homologyFunctorFactors_hom_naturality ((SC x).map g) n
    rw [h3, h5] at h4
    exact ((cancel_epi _).1 h4).symm
  have h6 := stalkHQ_nat x n s
  have h7 := stalkHQ_nat x n g
  have hi : IsIso ((stalkF x).map
    ((DerivedCategory.homologyFunctor X.Modules n).map (DerivedCategory.Q.map s))) := inferInstance
  rw [← cancel_epi ((stalkF x).map
    ((DerivedCategory.homologyFunctor X.Modules n).map (DerivedCategory.Q.map s))),
    ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, IsIso.hom_inv_id_assoc, h7,
    ← Category.assoc, h6, Category.assoc, h2]

private theorem mono_stalk_iff {E L : Complex X}
    (φ : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj L)
    (ψ : (SC x).obj E ⟶ (SC x).obj L) (h : stalkQ x φ = DerivedCategory.Q.map ψ) :
    Mono ((stalkF x).map ((DerivedCategory.homologyFunctor X.Modules n).map φ)) ↔
      Mono (HomologicalComplex.homologyMap ψ n) := by
  have h1 := stalkHQ_map x n φ ψ h
  constructor
  · intro hm
    have : HomologicalComplex.homologyMap ψ n = (stalkHQ x n E).inv ≫
      (stalkF x).map ((DerivedCategory.homologyFunctor X.Modules n).map φ) ≫
        (stalkHQ x n L).hom := by rw [h1, Iso.inv_hom_id_assoc]
    rw [this]
    infer_instance
  · intro hm
    have : (stalkF x).map ((DerivedCategory.homologyFunctor X.Modules n).map φ) =
      (stalkHQ x n E).hom ≫ HomologicalComplex.homologyMap ψ n ≫ (stalkHQ x n L).inv := by
      rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance

private theorem epi_stalk_iff {E L : Complex X}
    (φ : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj L)
    (ψ : (SC x).obj E ⟶ (SC x).obj L) (h : stalkQ x φ = DerivedCategory.Q.map ψ) :
    Epi ((stalkF x).map ((DerivedCategory.homologyFunctor X.Modules n).map φ)) ↔
      Epi (HomologicalComplex.homologyMap ψ n) := by
  have h1 := stalkHQ_map x n φ ψ h
  constructor
  · intro hm
    have : HomologicalComplex.homologyMap ψ n = (stalkHQ x n E).inv ≫
      (stalkF x).map ((DerivedCategory.homologyFunctor X.Modules n).map φ) ≫
        (stalkHQ x n L).hom := by rw [h1, Iso.inv_hom_id_assoc]
    rw [this]
    infer_instance
  · intro hm
    have : (stalkF x).map ((DerivedCategory.homologyFunctor X.Modules n).map φ) =
      (stalkHQ x n E).hom ≫ HomologicalComplex.homologyMap ψ n ≫ (stalkHQ x n L).inv := by
      rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance

end

/-! ### Homology conditions in terms of elements -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms

variable {X : Scheme.{0}} {x : X} {L : Complex X}
  {K : CochainComplex (ModuleCat.{0} (X.presheaf.stalk x)) ℤ} (hK : IsZero (K.X 1))
  (G : K ⟶ (SC x).obj L)

/-- Terms of a complex in nonpositive degrees. -/
private abbrev Kn (K : CochainComplex (ModuleCat.{0} (X.presheaf.stalk x)) ℤ) (n : ℕ) : Type :=
  K.X (-(n : ℤ))

/-- The differential of a complex in degree `-1`. -/
private abbrev dK (K : CochainComplex (ModuleCat.{0} (X.presheaf.stalk x)) ℤ) :
    Kn K 1 →ₗ[X.presheaf.stalk x] Kn K 0 := (K.d (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ))).hom

/-- The degree minus one part of a map to a stalk complex. -/
private abbrev k1 : Kn K 1 →ₗ[X.presheaf.stalk x] Lx L x 1 := (G.f (-((1 : ℕ) : ℤ))).hom

include hK in
private theorem dK_zero (p : Kn K 0) : K.d (-((0 : ℕ) : ℤ)) 1 p = 0 := by
  rw [hK.eq_zero_of_tgt (K.d (-((0 : ℕ) : ℤ)) 1)]; rfl

/-- The degree zero part of a map to a stalk complex, with values in cocycles. -/
private def k0 : Kn K 0 →ₗ[X.presheaf.stalk x] LZ L x :=
  (G.f (-((0 : ℕ) : ℤ))).hom.codRestrict _ (fun p => by
    refine (congr($(G.comm (-((0 : ℕ) : ℤ)) 1) p)).trans ?_
    refine (congrArg (G.f 1) (dK_zero hK p)).trans ?_
    exact map_zero _)

private theorem k_comm (e : Kn K 1) : dLZ L x (k1 G e) = k0 hK G (dK K e) :=
  Subtype.ext (congr($(G.comm (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ))) e))

private theorem inj0_of (h : Mono (HomologicalComplex.homologyMap G 0)) (p : Kn K 0) (l : Lx L x 1)
    (hl : k0 hK G p = dLZ L x l) : ∃ e, dK K e = p :=
  cx_lift_boundary G (j := 0) (i := -((1 : ℕ) : ℤ)) (k := 1) (by simp) (by simp) p
    (dK_zero hK p) l (congrArg Subtype.val hl).symm

private theorem sur0_of (h : Epi (HomologicalComplex.homologyMap G 0)) (l : LZ L x) :
    ∃ e l', l = k0 hK G e + dLZ L x l' := by
  obtain ⟨e, -, l', hl'⟩ := cx_lift_cycle G (j := 0) (i := -((1 : ℕ) : ℤ)) (k := 1) (by simp)
    (by simp) l.1 l.2
  refine ⟨e, l', Subtype.ext ?_⟩
  refine (sub_eq_iff_eq_add'.1 hl'.symm).trans ?_
  rfl

private theorem sur1_of (h : Epi (HomologicalComplex.homologyMap G (-1))) (l : Lx L x 1)
    (hl : dLZ L x l = 0) : ∃ e, dK K e = 0 ∧ ∃ l', l = k1 G e + dL L x 1 l' := by
  obtain ⟨e, he, l', hl'⟩ := cx_lift_cycle G (j := -1) (i := -((2 : ℕ) : ℤ)) (k := -((0 : ℕ) : ℤ))
    (by simp) (by simp) l (congrArg Subtype.val hl)
  exact ⟨e, he, l', sub_eq_iff_eq_add'.1 hl'.symm⟩

private theorem mono0_of (h : ∀ p l, k0 hK G p = dLZ L x l → ∃ e, dK K e = p) :
    Mono (HomologicalComplex.homologyMap G 0) :=
  cx_mono G (j := 0) (i := -((1 : ℕ) : ℤ)) (k := 1) (by simp) (by simp)
    (fun p _ l hl => h p l (Subtype.ext hl.symm))

private theorem epi0_of (h : ∀ l, ∃ e l', l = k0 hK G e + dLZ L x l') :
    Epi (HomologicalComplex.homologyMap G 0) :=
  cx_epi G (j := 0) (i := -((1 : ℕ) : ℤ)) (k := 1) (by simp) (by simp) (fun l hl => by
    obtain ⟨e, l', he⟩ := h ⟨l, hl⟩
    exact ⟨e, dK_zero hK e, l', eq_sub_iff_add_eq'.2 (congrArg Subtype.val he).symm⟩)

private theorem epi1_of
    (h : ∀ l, dLZ L x l = 0 → ∃ e, dK K e = 0 ∧ ∃ l', l = k1 G e + dL L x 1 l') :
    Epi (HomologicalComplex.homologyMap G (-1)) :=
  cx_epi G (j := -1) (i := -((2 : ℕ) : ℤ)) (k := -((0 : ℕ) : ℤ)) (by simp) (by simp)
    (fun l hl => by
      obtain ⟨e, he, l', hl'⟩ := h l (Subtype.ext hl)
      exact ⟨e, he, l', eq_sub_iff_add_eq'.2 hl'.symm⟩)

end

/-! ### Charts of the action, the projection and the fixed component -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.GlobalPOTVirtualClass
open MathlibExt.AlgebraicGeometry.SchemeDerivedCotangentPullbacks
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.EquivariantPerfectObstructionTheoryModels
open MathlibExt.AlgebraicGeometry.EquivariantDerivedObstructionModels
open MathlibExt.AlgebraicGeometry.FixedDerivedObstructionMaps
open MathlibExt.AlgebraicGeometry.DerivedTwoTermObstructionModels
open MathlibExt.AlgebraicGeometry.TorusFixedSchemeModels
open MathlibExt.AlgebraicGeometry.CotangentSquareResolutionMaps
open MathlibExt.AlgebraicGeometry.GlobalCotangentSquareMaps

attribute [local instance] HasDerivedCategory.standard

private instance instIsAffineGm : IsAffine Gm.left :=
  inferInstanceAs (IsAffine (Spec (.of (LaurentPolynomial ℂ))))

/-- A chart over the point. -/
private def cX {X : Over base} (U : X.left.Opens) (hU : IsAffineOpen U) : AffineChart X.hom :=
  ⟨U, ⊤, hU, isAffineOpen_top base, fun _ _ => trivial⟩

variable {X : Over base} [ModObj Gm X] (E : EquivariantPOT X) (t : ℂˣ)

/-- A chart over the torus. -/
private def cW (V : (Gm ⊗ X).left.Opens) (hV : IsAffineOpen V) : AffineChart (torusProjection X) :=
  ⟨V, ⊤, hV, isAffineOpen_top Gm.left, fun _ _ => trivial⟩

variable {U : X.left.Opens} (hU : IsAffineOpen U) {V : (Gm ⊗ X).left.Opens} (hV : IsAffineOpen V)
  (hVa : V ≤ actionMap X ⁻¹ᵁ U) (hVp : V ≤ projectionMap X ⁻¹ᵁ U)

/-- The action square on charts. -/
private def sqA : AffineSquare (actionSquare X) := ⟨cX U hU, cW V hV, hVa, fun _ _ => trivial⟩

/-- The projection square on charts. -/
private def sqP : AffineSquare (projectionSquare X) := ⟨cX U hU, cW V hV, hVp, fun _ _ => trivial⟩

variable (x : X.left) (w : (Gm ⊗ X).left) (hx : x ∈ U) (hwV : w ∈ V)
  (hw : (sec t X).left x = w) (hp : projectionMap X w = x) (ha : actionMap X w = x)

section homotopy
variable (ψ : ∀ x : X.left, (SC x).obj (Ec E) ⟶ (SC x).obj (Lc E))

private theorem isZero_one (x : X.left) : IsZero (((SC x).obj (Ec E)).X 1) :=
  (stalkF x).map_isZero (CochainComplex.isZero_of_isStrictlyLE _ 0 1 one_pos)

private theorem isZero_pull {Y : Scheme.{0}} (f : Y ⟶ X.left) (y : Y) :
    IsZero (((SC y).obj ((PC f).obj (Ec E))).X 1) :=
  (stalkF y).map_isZero ((Scheme.Modules.pullback f).map_isZero
    (CochainComplex.isZero_of_isStrictlyLE _ 0 1 one_pos))

private theorem projective_pull {Y : Scheme.{0}} (f : Y ⟶ X.left) (y : Y) (n : ℕ) :
    Module.Projective (Y.presheaf.stalk y) (Kn ((SC y).obj ((PC f).obj (Ec E))) n) := by
  have h2 : Projective ((stalkF (f y)).obj ((Ec E).X (-(n : ℤ)))) :=
    projective_stalk_model E.terms.obstruction.model (f y) _
  have h3 : Projective ((ModuleCat.extendScalars (locMap f y)).obj
    ((stalkF (f y)).obj ((Ec E).X (-(n : ℤ))))) := inferInstance
  have h4 : Projective (((SC y).obj ((PC f).obj (Ec E))).X (-(n : ℤ))) :=
    Projective.of_iso ((pullNat f y).app ((Ec E).X (-(n : ℤ)))).symm h3
  exact (IsProjective.iff_projective _).2 h4

private theorem projective_x (n : ℕ) :
    Module.Projective (X.left.presheaf.stalk x) (Kn ((SC x).obj (Ec E)) n) :=
  (IsProjective.iff_projective _).2 (projective_stalk_model E.terms.obstruction.model x _)

/-- The square map composed with the obstruction map, evaluated on pulled back elements. -/
private theorem sq_eval {Y Y' : Scheme.{0}} {f' : Y ⟶ Y'} {S : SchemeSquare X.hom f'}
    {C' : CotangentNormalization f'} (M : SquareMap S E.terms.obstruction.cotangent C') (y : Y)
    (h : S.top y = x) (n : ℕ) (m : Kn ((SC x).obj (Ec E)) n) :
    (pullMap S.top y (ψ (S.top y)) ≫ (SC y).map M.cochain).f (-(n : ℤ))
        (pl S.top y x h ((Ec E).X (-(n : ℤ))) m) =
      kap M y x h n ((ψ x).f (-(n : ℤ)) m) :=
  congrArg (((SC y).map M.cochain).f (-(n : ℤ))) (pullMap_pl' S.top y x h ψ (-(n : ℤ)) m)

end homotopy

end

/-! ### The action and the projection on naive cotangent complexes -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.EquivariantPerfectObstructionTheoryModels
open MathlibExt.AlgebraicGeometry.EquivariantDerivedObstructionModels
open MathlibExt.AlgebraicGeometry.CotangentSquareResolutionMaps
open MathlibExt.AlgebraicGeometry.GlobalCotangentSquareMaps

attribute [local instance] HasDerivedCategory.standard

/-- Evaluation of functions on the torus at a point. -/
private def bT (t : ℂˣ) : Γ(Gm.left, ⊤) →+* Γ(base, ⊤) := (tp t).left.appTop.hom

private theorem bT_hom (t : ℂˣ) (r : Γ(base, ⊤)) : bT t (Gm.hom.appTop r) = r := by
  have h1 : (tp t).left ≫ Gm.hom = 𝟙 base := Over.w (tp t)
  have h2 := congr($(congrArg Scheme.Hom.appTop h1) r)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h2
  exact h2

variable {X : Over base} (t : ℂˣ)

private theorem sec_torus (r : Γ(Gm.left, ⊤)) :
    (sec t X).left.appTop ((torusProjection X).appTop r) = X.hom.appTop (bT t r) := by
  have h1 : (sec t X).left ≫ torusProjection X = X.hom ≫ (tp t).left :=
    congrArg Over.Hom.left (sec_fst t X)
  have h3 := congr($(congrArg Scheme.Hom.appTop h1) r)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h3
  exact h3

variable {U : X.left.Opens} (hU : IsAffineOpen U) {V : (Gm ⊗ X).left.Opens} (hV : IsAffineOpen V)
  (x : X.left) (w : (Gm ⊗ X).left) (hx : x ∈ U) (hwV : w ∈ V) (hw : (sec t X).left x = w)

private theorem eg_base (r : Γ(base, ⊤)) :
    eg (cX U hU) x hx (algebraMap (cX U hU).base (cX U hU).ring r) =
    X.left.presheaf.germ ⊤ x trivial (X.hom.appTop r) :=
  X.left.presheaf.germ_res_apply (homOfLE le_top) x hx (X.hom.appTop r)

private theorem eg_torus (r : Γ(Gm.left, ⊤)) :
    lmap (sec t X).left x w hw (eg (cW V hV) w hwV
      (algebraMap (cW V hV).base (cW V hV).ring r)) =
        X.left.presheaf.germ ⊤ x trivial (X.hom.appTop (bT t r)) := by
  have h1 : eg (cW V hV) w hwV (algebraMap (cW V hV).base (cW V hV).ring r) =
      (Gm ⊗ X).left.presheaf.germ ⊤ w trivial ((torusProjection X).appTop r) :=
    (Gm ⊗ X).left.presheaf.germ_res_apply (homOfLE le_top) w hwV ((torusProjection X).appTop r)
  rw [h1, ← sec_torus]
  exact lmap_germ (sec t X).left x w hw ⊤ trivial trivial _

variable [ModObj Gm X] (E : EquivariantPOT X)
  (hVa : V ≤ actionMap X ⁻¹ᵁ U) (hVp : V ≤ projectionMap X ⁻¹ᵁ U)
  (hp : projectionMap X w = x) (ha : actionMap X w = x)

section naive
variable [Algebra Γ(base, ⊤) (X.left.presheaf.stalk x)]
  (hkA : ∀ r, algebraMap Γ(base, ⊤) (X.left.presheaf.stalk x) r =
    X.left.presheaf.germ ⊤ x trivial (X.hom.appTop r))
  {EA : Algebra.Extension.{0} Γ(base, ⊤) (X.left.presheaf.stalk x)}
  (lX : Lift (E.terms.obstruction.cotangent.resolution (cX U hU)) EA (RingHom.id _)
    (eg (cX U hU) x hx))
  (τP : EA.Ring →+* EA.Ring)
  (hτ1 : ∀ p, algebraMap EA.Ring _ (τP p) = ((lmap (sec t X).left x w hw).comp
    (lmap (actionMap X) w x ha)) (algebraMap EA.Ring _ p))
  (hτ2 : ∀ r : Γ(base, ⊤), τP (algebraMap _ EA.Ring r) = algebraMap _ EA.Ring r)
  {Tw1 : EA.Cotangent →+ EA.Cotangent} {Tw0 : EA.CotangentSpace →+ EA.CotangentSpace}
  (sT1 : ∀ r m, Tw1 (r • m) = ((lmap (sec t X).left x w hw).comp
    (lmap (actionMap X) w x ha)) r • Tw1 m)
  (sT0 : ∀ r m, Tw0 (r • m) = ((lmap (sec t X).left x w hw).comp
    (lmap (actionMap X) w x ha)) r • Tw0 m)
  (hT1 : ∀ (u : EA.ker) (h : τP u ∈ EA.ker), Tw1 (Algebra.Extension.Cotangent.mk u) =
    Algebra.Extension.Cotangent.mk ⟨τP u, h⟩)
  (hT0 : ∀ p, Tw0 (1 ⊗ₜ KaehlerDifferential.D Γ(base, ⊤) EA.Ring p) =
    1 ⊗ₜ KaehlerDifferential.D Γ(base, ⊤) EA.Ring (τP p))

include hkA hτ1 hτ2 sT1 sT0 hT1 hT0 hVa hVp hp in
/-- The naive comparison on the product with the torus. -/
private theorem naive_W : ∃ (v1 : BT (eg (cW V hV) w hwV)
      (Lam (E.cotangent.relative.resolution (cW V hV)) 1) →+ EA.Cotangent)
    (v0 : BT (eg (cW V hV) w hwV)
      (Lam (E.cotangent.relative.resolution (cW V hV)) 0) →+ EA.CotangentSpace)
    (Ka Kp : BT (eg (cX U hU) x hx)
      (Lam (E.terms.obstruction.cotangent.resolution (cX U hU)) 0) →+ EA.Cotangent),
    (∀ r k, v1 (r • k) = lmap (sec t X).left x w hw r • v1 k) ∧
    (∀ r k, v0 (r • k) = lmap (sec t X).left x w hw r • v0 k) ∧
    (∀ k, EA.cotangentComplex (v1 k) = v0 (bd1 _ _ k)) ∧ (∀ k, v1 (bd2 _ _ k) = 0) ∧
    (∀ r k, Ka (r • k) = lmap (sec t X).left x w hw (lmap (actionMap X) w x ha r) • Ka k) ∧
    (∀ (r : X.left.presheaf.stalk x) k, Kp (r • k) = r • Kp k) ∧
    (∀ k, v1 (sqB E.cotangent.action (sqA hU hV hVa) w hwV x hx ha 1 k) =
      Tw1 (btLift _ (nl1 lX) k) + Ka (bd1 _ _ k)) ∧
    (∀ k, v0 (sqB E.cotangent.action (sqA hU hV hVa) w hwV x hx ha 0 k) =
      Tw0 (btLift _ (nl0 lX) k) + EA.cotangentComplex (Ka k)) ∧
    (∀ k, v1 (sqB E.cotangent.projection (sqP hU hV hVp) w hwV x hx hp 1 k) =
      btLift _ (nl1 lX) k + Kp (bd1 _ _ k)) ∧
    ∀ k, v0 (sqB E.cotangent.projection (sqP hU hV hVp) w hwV x hx hp 0 k) =
      btLift _ (nl0 lX) k + EA.cotangentComplex (Kp k) := by
  let σ := lmap (sec t X).left x w hw
  let eW : (cW V hV).ring →+* X.left.presheaf.stalk x := σ.comp (eg (cW V hV) w hwV)
  obtain ⟨lW⟩ := exists_Lift (E.cotangent.relative.resolution (cW V hV)) EA (bT t) eW (fun r => by
    rw [hkA]
    exact (eg_torus t hV x w hwV hw r).symm)
  obtain ⟨v1, v0, sv1, sv0, hv1, hv0, hv, hv2⟩ := exists_bt_nl (eg (cW V hV) w hwV) σ
    (fun _ => rfl) lW
  obtain ⟨Ka, sKa, hKa1, hKa0⟩ := square_homotopy E.cotangent.action (sqA hU hV hVa) w hwV x hx ha
    τP (σ.comp (lmap (actionMap X) w x ha)) hτ1 (RingHom.id _) hτ2 sT1 sT0 hT1 hT0 lX σ
    (fun _ => rfl) (fun _ => rfl) lW (fun r => (bT_hom t r).symm) sv1 sv0 hv1 hv0
  obtain ⟨Kp, sKp, hKp1, hKp0⟩ := square_homotopy E.cotangent.projection (sqP hU hV hVp) w hwV x hx
    hp (E' := EA) (RingHom.id EA.Ring) (RingHom.id _) (fun _ => rfl) (RingHom.id _) (fun _ => rfl)
    (f1 := AddMonoidHom.id _) (f0 := AddMonoidHom.id _) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) lX σ
    (fun r => lmap_section _ _ (secX_left t) x w hw hp r) (fun _ => rfl) lW
    (fun r => (bT_hom t r).symm) sv1 sv0 hv1 hv0
  exact ⟨v1, v0, Ka, Kp, sv1, sv0, hv, hv2, sKa, sKp, hKa1, hKa0, hKp1, hKp0⟩

end naive

end

/-! ### Equivariance at a fixed point -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.EquivariantPerfectObstructionTheoryModels
open MathlibExt.AlgebraicGeometry.EquivariantDerivedObstructionModels
open MathlibExt.AlgebraicGeometry.CotangentSquareResolutionMaps
open MathlibExt.AlgebraicGeometry.GlobalCotangentSquareMaps

attribute [local instance] HasDerivedCategory.standard

variable {X : Over base} [ModObj Gm X] (E : EquivariantPOT X) (t : ℂˣ)
  {U : X.left.Opens} (hU : IsAffineOpen U) {V : (Gm ⊗ X).left.Opens} (hV : IsAffineOpen V)
  (x : X.left) (w : (Gm ⊗ X).left) (hx : x ∈ U) (hwV : w ∈ V) (hw : (sec t X).left x = w)
  (hVa : V ≤ actionMap X ⁻¹ᵁ U) (hVp : V ≤ projectionMap X ⁻¹ᵁ U)
  (hp : projectionMap X w = x) (ha : actionMap X w = x)
  (ψ : ∀ x : X.left, (SC x).obj (Ec E) ⟶ (SC x).obj (Lc E))

/-- Stalk complexes of the source of the obstruction theory. -/
private abbrev Kx (x : X.left) := (SC x).obj (Ec E)

/-- The action of a point of the torus on elements of the stalks of the source complex. -/
private def Sx (n : ℕ) : Kn (Kx E x) n →+ Kn (Kx E x) n :=
  (sp (projectionMap X) (sec t X).left (secX_left t) x w hw hp ((Ec E).X (-(n : ℤ)))).comp
    ((((SC w).map E.source.map).f (-(n : ℤ))).hom.toAddMonoidHom.comp
      (pl (actionMap X) w x ha ((Ec E).X (-(n : ℤ)))).toAddMonoidHom)

/-- The left side of the equivariance relation at a stalk. -/
private abbrev GA :=
  pullMap (actionMap X) w (ψ (actionMap X w)) ≫ (SC w).map E.cotangent.action.cochain

/-- The right side of the equivariance relation at a stalk. -/
private abbrev GP := pullMap (projectionMap X) w (ψ (projectionMap X w)) ≫
  (SC w).map E.cotangent.projection.cochain

private theorem eqv_at (hom : Homotopy (GA E w ψ) ((SC w).map E.source.map ≫ GP E w ψ))
    {V1 V0 : Type} [AddCommGroup V1] [AddCommGroup V0] [Module (X.left.presheaf.stalk x) V1]
    [Module (X.left.presheaf.stalk x) V0] {cot : V1 →ₗ[X.left.presheaf.stalk x] V0}
    {v1 : BT (eg (cW V hV) w hwV)
      (Lam (E.cotangent.relative.resolution (cW V hV)) 1) →+ V1}
    {v0 : BT (eg (cW V hV) w hwV)
      (Lam (E.cotangent.relative.resolution (cW V hV)) 0) →+ V0}
    {Ka Kp : BT (eg (cX U hU) x hx)
      (Lam (E.terms.obstruction.cotangent.resolution (cX U hU)) 0) →+ V1}
    (sv1 : ∀ r k, v1 (r • k) = lmap (sec t X).left x w hw r • v1 k)
    (sv0 : ∀ r k, v0 (r • k) = lmap (sec t X).left x w hw r • v0 k)
    (hv : ∀ k, cot (v1 k) = v0 (bd1 _ _ k)) (hv2 : ∀ k, v1 (bd2 _ _ k) = 0)
    {vX1 : BT (eg (cX U hU) x hx) (Lam (E.terms.obstruction.cotangent.resolution (cX U hU)) 1)
      →ₗ[X.left.presheaf.stalk x] V1}
    {vX0 : BT (eg (cX U hU) x hx) (Lam (E.terms.obstruction.cotangent.resolution (cX U hU)) 0)
      →ₗ[X.left.presheaf.stalk x] V0}
    {Tw1 : V1 →+ V1} {Tw0 : V0 →+ V0}
    (sKa : ∀ r k, Ka (r • k) = lmap (sec t X).left x w hw (lmap (actionMap X) w x ha r) • Ka k)
    (sKp : ∀ (r : X.left.presheaf.stalk x) k, Kp (r • k) = r • Kp k)
    (hKa1 : ∀ k, v1 (sqB E.cotangent.action (sqA hU hV hVa) w hwV x hx ha 1 k) =
      Tw1 (vX1 k) + Ka (bd1 _ _ k))
    (hKa0 : ∀ k, v0 (sqB E.cotangent.action (sqA hU hV hVa) w hwV x hx ha 0 k) =
      Tw0 (vX0 k) + cot (Ka k))
    (hKp1 : ∀ k, v1 (sqB E.cotangent.projection (sqP hU hV hVp) w hwV x hx hp 1 k) =
      vX1 k + Kp (bd1 _ _ k))
    (hKp0 : ∀ k, v0 (sqB E.cotangent.projection (sqP hU hV hVp) w hwV x hx hp 0 k) =
      vX0 k + cot (Kp k))
    {b1 : Kn (Kx E x) 1 →ₗ[X.left.presheaf.stalk x] BT (eg (cX U hU) x hx)
      (Lam (E.terms.obstruction.cotangent.resolution (cX U hU)) 1)}
    {b0 : Kn (Kx E x) 0 →ₗ[X.left.presheaf.stalk x] BT (eg (cX U hU) x hx)
      (Lam (E.terms.obstruction.cotangent.resolution (cX U hU)) 0)}
    {h0 : Kn (Kx E x) 0 →ₗ[X.left.presheaf.stalk x] Lx (Lc E) x 1}
    {h1 : Kn (Kx E x) 1 →ₗ[X.left.presheaf.stalk x] Lx (Lc E) x 2}
    (hb : ∀ p, bd1 _ _ (b1 p) = b0 (dK (Kx E x) p))
    (hb0 : ∀ p, k0 (isZero_one E x) (ψ x) p =
      ux0 E.terms.obstruction.cotangent (cX U hU) x hx (b0 p) + dLZ (Lc E) x (h0 p))
    (hb1 : ∀ p, k1 (ψ x) p = ux1 E.terms.obstruction.cotangent (cX U hU) x hx (b1 p) +
      h0 (dK (Kx E x) p) + dL (Lc E) x 1 (h1 p)) :
    ∃ H' : Kn (Kx E x) 0 →+ V1,
      (∀ (r : X.left.presheaf.stalk x) p, H' (r • p) =
        lmap (sec t X).left x w hw (lmap (actionMap X) w x ha r) • H' p) ∧
      (∀ e, Tw1 (vX1 (b1 e)) = vX1 (b1 (Sx E t x w hw hp ha 1 e)) + H' (dK (Kx E x) e)) ∧
      ∀ p, Tw0 (vX0 (b0 p)) = vX0 (b0 (Sx E t x w hw hp ha 0 p)) + cot (H' p) := by
  have hNz := isZero_pull E (actionMap X) w
  have hMz := isZero_pull E (projectionMap X) w
  obtain ⟨g0, g1, hg0, hg1⟩ := homotopy_elem hom hNz
  have hP1 : Module.Projective ((Gm ⊗ X).left.presheaf.stalk w) ((stalkF w).obj
    ((Scheme.Modules.pullback (actionMap X)).obj ((Ec E).X (-((1 : ℕ) : ℤ))))) :=
    projective_pull E (actionMap X) w 1
  have hP0 : Module.Projective ((Gm ⊗ X).left.presheaf.stalk w) ((stalkF w).obj
    ((Scheme.Modules.pullback (actionMap X)).obj ((Ec E).X (-((0 : ℕ) : ℤ))))) :=
    projective_pull E (actionMap X) w 0
  exact eqv_core (α := lmap (actionMap X) w x ha) (π := lmap (projectionMap X) w x hp)
    (σ := lmap (sec t X).left x w hw)
    (pl_isExt (actionMap X) w x ha ((Ec E).X (-((1 : ℕ) : ℤ))))
    (pl_isExt (actionMap X) w x ha ((Ec E).X (-((0 : ℕ) : ℤ))))
    (pl_isExt (projectionMap X) w x hp ((Ec E).X (-((1 : ℕ) : ℤ))))
    (pl_isExt (projectionMap X) w x hp ((Ec E).X (-((0 : ℕ) : ℤ))))
    (dP := dK (Kx E x)) (dN := dK ((SC w).obj ((PC (actionMap X)).obj (Ec E))))
    (dM := dK ((SC w).obj ((PC (projectionMap X)).obj (Ec E))))
    (fun e => (pl_naturality (actionMap X) w x ha ((Ec E).d _ _) e).symm)
    (fun e => (pl_naturality (projectionMap X) w x hp ((Ec E).d _ _) e).symm)
    (Sm1 := (((SC w).map E.source.map).f (-((1 : ℕ) : ℤ))).hom)
    (Sm0 := (((SC w).map E.source.map).f (-((0 : ℕ) : ℤ))).hom)
    (fun n => congr($(((SC w).map E.source.map).comm (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ))) n))
    (goodStalk E.cotangent.relative (cW V hV) w hwV)
    (sqMaps_stalk E.cotangent.action (sqA hU hV hVa) w hwV x hx ha)
    (sqMaps_stalk E.cotangent.projection (sqP hU hV hVp) w hwV x hx hp)
    (ψ1 := k1 (ψ x)) (ψ0 := k0 (isZero_one E x) (ψ x)) hb hb0 hb1
    (a1 := k1 (GA E w ψ)) (a0 := k0 hNz (GA E w ψ))
    (fun e => sq_eval E x ψ E.cotangent.action w ha 1 e)
    (fun e => Subtype.ext (sq_eval E x ψ E.cotangent.action w ha 0 e))
    (p1 := k1 (GP E w ψ)) (p0 := k0 hMz (GP E w ψ))
    (fun e => sq_eval E x ψ E.cotangent.projection w hp 1 e)
    (fun e => Subtype.ext (sq_eval E x ψ E.cotangent.projection w hp 0 e))
    (g0 := g0) (g1 := g1) (fun n => Subtype.ext (hg0 n)) hg1 sv1 sv0 hv hv2 sKa sKp hKa1 hKa0
    hKp1 hKp0
    (q1 := sp (projectionMap X) (sec t X).left (secX_left t) x w hw hp _)
    (q0 := sp (projectionMap X) (sec t X).left (secX_left t) x w hw hp _)
    (fun r m => sp_smul _ _ (secX_left t) x w hw hp _ r m)
    (fun r m => sp_smul _ _ (secX_left t) x w hw hp _ r m)
    (fun e => sp_pl _ _ (secX_left t) x w hw hp _ e)
    (fun e => sp_pl _ _ (secX_left t) x w hw hp _ e)

end

/-! ### Endomorphisms of the standard presentation -/

noncomputable section

open _root_.Algebra
open scoped TensorProduct

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] (hπ : Function.Surjective (algebraMap A B))

private theorem self_algebraMap_C (r : k) : algebraMap (Generators.self k A).toExtension.Ring A
    (show MvPolynomial A k from MvPolynomial.C r) = algebraMap k A r := by
  refine ((Generators.self k A).algebraMap_apply _).trans ?_
  exact MvPolynomial.aeval_C _ r

private theorem self_algebraMap_X (a : A) : algebraMap (Generators.self k A).toExtension.Ring A
    (show MvPolynomial A k from MvPolynomial.X a) = a := by
  refine ((Generators.self k A).algebraMap_apply _).trans ?_
  exact MvPolynomial.aeval_X _ a

private theorem exists_tauP (τ : A →+* A) (hτ : ∀ r : k, τ (algebraMap k A r) = algebraMap k A r) :
    ∃ τP : (Generators.self k A).toExtension.Ring →+* (Generators.self k A).toExtension.Ring,
      (∀ p, algebraMap _ A (τP p) = τ (algebraMap _ A p)) ∧
        ∀ r : k, τP (algebraMap k _ r) = algebraMap k _ r := by
  let τP : MvPolynomial A k →ₐ[k] MvPolynomial A k := MvPolynomial.rename τ
  refine ⟨τP.toRingHom, ?_, τP.commutes⟩
  have h : (algebraMap (Generators.self k A).toExtension.Ring A).comp
      (show (Generators.self k A).toExtension.Ring →+* (Generators.self k A).toExtension.Ring
        from τP.toRingHom) =
      τ.comp (algebraMap (Generators.self k A).toExtension.Ring A) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun a => ?_)
    · change algebraMap (Generators.self k A).toExtension.Ring A (τP (MvPolynomial.C r)) =
        τ (algebraMap (Generators.self k A).toExtension.Ring A
          (show MvPolynomial A k from MvPolynomial.C r))
      rw [self_algebraMap_C, hτ]
      refine Eq.trans ?_ (self_algebraMap_C r)
      congr 1
      exact τP.commutes r
    · change algebraMap (Generators.self k A).toExtension.Ring A (τP (MvPolynomial.X a)) =
        τ (algebraMap (Generators.self k A).toExtension.Ring A
          (show MvPolynomial A k from MvPolynomial.X a))
      rw [self_algebraMap_X]
      refine Eq.trans ?_ (self_algebraMap_X (k := k) (τ a))
      congr 1
      exact MvPolynomial.rename_X _ _
  exact fun p => congr($h p)

private theorem exists_homQ : Nonempty ((extQ hπ (Generators.self k A).toExtension).Hom
    (Generators.self k B).toExtension) := by
  let g : MvPolynomial A k →ₐ[k] MvPolynomial B k := MvPolynomial.rename (algebraMap A B)
  refine ⟨⟨g.toRingHom, g.commutes, ?_⟩⟩
  have h : (algebraMap (Generators.self k B).toExtension.Ring B).comp
      (show (Generators.self k A).toExtension.Ring →+* (Generators.self k B).toExtension.Ring
        from g.toRingHom) =
      (algebraMap A B).comp (algebraMap (Generators.self k A).toExtension.Ring A) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun a => ?_)
    · change algebraMap (Generators.self k B).toExtension.Ring B (g (MvPolynomial.C r)) =
        algebraMap A B (algebraMap (Generators.self k A).toExtension.Ring A
          (show MvPolynomial A k from MvPolynomial.C r))
      rw [self_algebraMap_C, ← IsScalarTower.algebraMap_apply]
      refine Eq.trans ?_ (self_algebraMap_C r)
      congr 1
      exact g.commutes r
    · change algebraMap (Generators.self k B).toExtension.Ring B (g (MvPolynomial.X a)) =
        algebraMap A B (algebraMap (Generators.self k A).toExtension.Ring A
          (show MvPolynomial A k from MvPolynomial.X a))
      rw [self_algebraMap_X]
      refine Eq.trans ?_ (self_algebraMap_X (k := k) (algebraMap A B a))
      congr 1
      exact MvPolynomial.rename_X _ _
  exact fun p => congr($h p)

end

/-! ### The action of an endomorphism on the naive cotangent complex -/

noncomputable section

open _root_.Algebra
open scoped TensorProduct

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] (hπ : Function.Surjective (algebraMap A B))
  (EA : Extension.{0} k A) (τ : A →+* A) (hτ : ∀ a, algebraMap A B (τ a) = algebraMap A B a)
  (τP : EA.Ring →+* EA.Ring) (h1 : ∀ p, algebraMap EA.Ring A (τP p) = τ (algebraMap EA.Ring A p))
  (D : (extQ hπ EA).CotangentSpace →ₗ[B] (extQ hπ EA).Cotangent)
  (hD : ∀ (p : EA.Ring) (hp : (show (extQ hπ EA).Ring from τP p - p) ∈ (extQ hπ EA).ker),
        D (1 ⊗ₜ KaehlerDifferential.D k (extQ hπ EA).Ring (show (extQ hπ EA).Ring from p)) =
          Extension.Cotangent.mk ⟨_, hp⟩)
  {Tw1 : EA.Cotangent →+ EA.Cotangent} {Tw0 : EA.CotangentSpace →+ EA.CotangentSpace}
include hτ h1 hD

omit hD in
private theorem tw_ker (p : EA.Ring) :
    (show (extQ hπ EA).Ring from τP p - p) ∈ (extQ hπ EA).ker := by
  change algebraMap A B (algebraMap EA.Ring A (τP p - p)) = 0
  rw [map_sub, h1, map_sub, hτ, sub_self]

private theorem tw_one (hT1 : ∀ (u : EA.ker) (h : τP u ∈ EA.ker), Tw1 (Extension.Cotangent.mk u) =
    Extension.Cotangent.mk ⟨τP u, h⟩) (m : EA.Cotangent) :
    j1 hπ EA (Tw1 m) = j1 hπ EA m + D ((extQ hπ EA).cotangentComplex (j1 hπ EA m)) := by
  obtain ⟨u, rfl⟩ := Extension.Cotangent.mk_surjective m
  have hu : τP u ∈ EA.ker := ker_map EA EA τ τP h1 u
  have hu1 : (show (extQ hπ EA).Ring from u.1) ∈ (extQ hπ EA).ker := by
    change algebraMap A B (algebraMap EA.Ring A u.1) = 0
    rw [show algebraMap EA.Ring A u.1 = 0 from u.2, map_zero]
  have hu2 : (show (extQ hπ EA).Ring from τP u.1) ∈ (extQ hπ EA).ker := by
    change algebraMap A B (algebraMap EA.Ring A (τP u.1)) = 0
    rw [show algebraMap EA.Ring A (τP u.1) = 0 from hu, map_zero]
  rw [hT1 u hu, j1_mk hπ EA u hu1, j1_mk hπ EA ⟨τP u, hu⟩ hu2, Extension.cotangentComplex_mk]
  refine Eq.trans ?_ (congrArg (Extension.Cotangent.mk ⟨_, hu1⟩ + ·)
    (hD u.1 (tw_ker hπ EA τ hτ τP h1 u.1))).symm
  rw [← map_add]
  refine mk_eq ?_
  change τP u.1 = u.1 + (τP u.1 - u.1)
  ring

private theorem tw_zero (sT0 : ∀ r m, Tw0 (r • m) = τ r • Tw0 m)
    (hT0 : ∀ p, Tw0 (1 ⊗ₜ KaehlerDifferential.D k EA.Ring p) =
      1 ⊗ₜ KaehlerDifferential.D k EA.Ring (τP p)) (y : EA.CotangentSpace) :
    j0 hπ EA (Tw0 y) = j0 hπ EA y + (extQ hπ EA).cotangentComplex (D (j0 hπ EA y)) := by
  have hs : ∀ (r : A) (y : EA.CotangentSpace), j0 hπ EA (r • y) = algebraMap A B r • j0 hπ EA y :=
    fun r y => by rw [map_smul, algebraMap_smul]
  refine cot_ext_semi EA (algebraMap A B) ((j0 hπ EA).toAddMonoidHom.comp Tw0)
    ((j0 hπ EA).toAddMonoidHom + ((extQ hπ EA).cotangentComplex.toAddMonoidHom.comp
      D.toAddMonoidHom).comp (j0 hπ EA).toAddMonoidHom) (fun r y => ?_) (fun r y => ?_)
    (fun p => ?_) y
  · change j0 hπ EA (Tw0 (r • y)) = algebraMap A B r • j0 hπ EA (Tw0 y)
    rw [sT0, hs, hτ]
  · change j0 hπ EA (r • y) + (extQ hπ EA).cotangentComplex (D (j0 hπ EA (r • y))) =
      algebraMap A B r • (j0 hπ EA y + (extQ hπ EA).cotangentComplex (D (j0 hπ EA y)))
    rw [hs, map_smul, map_smul, smul_add]
  · let y₀ : EA.CotangentSpace := 1 ⊗ₜ KaehlerDifferential.D k EA.Ring p
    change j0 hπ EA (Tw0 y₀) = j0 hπ EA y₀ + (extQ hπ EA).cotangentComplex (D (j0 hπ EA y₀))
    rw [hT0, j0_D, j0_D]
    refine Eq.trans ?_ (congrArg (fun m => _ + (extQ hπ EA).cotangentComplex m)
      (hD p (tw_ker hπ EA τ hτ τP h1 p))).symm
    rw [Extension.cotangentComplex_mk]
    refine Eq.trans ?_ (TensorProduct.tmul_add _ _ _)
    congr 1
    refine Eq.trans ?_ (map_add (KaehlerDifferential.D k (extQ hπ EA).Ring) _ _)
    congr 1
    change τP p = p + (τP p - p)
    ring

end

/-! ### The fixed component on naive cotangent complexes -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.EquivariantPerfectObstructionTheoryModels
open MathlibExt.AlgebraicGeometry.EquivariantDerivedObstructionModels
open MathlibExt.AlgebraicGeometry.FixedDerivedObstructionMaps
open MathlibExt.AlgebraicGeometry.DerivedTwoTermObstructionModels
open MathlibExt.AlgebraicGeometry.TorusFixedSchemeModels
open MathlibExt.AlgebraicGeometry.CotangentSquareResolutionMaps
open MathlibExt.AlgebraicGeometry.GlobalCotangentSquareMaps

attribute [local instance] HasDerivedCategory.standard

variable {X : Over base} [ModObj Gm X] (E : EquivariantPOT X)
  {U : X.left.Opens} (hU : IsAffineOpen U) (x : X.left) (hx : x ∈ U)
  {F : Over base} (i : F ⟶ X) [IsClosedImmersion i.left]
  {CF : CotangentNormalization F.hom}
  (M : SquareMap (fixedSquare i) E.terms.obstruction.cotangent CF)
  (z : F.left) (hzU : z ∈ i.left ⁻¹ᵁ U) (hz : i.left z = x)

/-- The fixed square on charts. -/
private def sqF : AffineSquare (fixedSquare i) :=
  ⟨cX U hU, cX (X := F) (i.left ⁻¹ᵁ U) (hU.preimage i.left), le_rfl, fun _ _ => trivial⟩

section naive
variable [Algebra Γ(base, ⊤) (X.left.presheaf.stalk x)]
  [ikB : Algebra Γ(base, ⊤) (F.left.presheaf.stalk z)]
  [Algebra (X.left.presheaf.stalk x) (F.left.presheaf.stalk z)]
  [IsScalarTower Γ(base, ⊤) (X.left.presheaf.stalk x) (F.left.presheaf.stalk z)]
  (hkA : ∀ r, algebraMap Γ(base, ⊤) (X.left.presheaf.stalk x) r =
    X.left.presheaf.germ ⊤ x trivial (X.hom.appTop r))
  (hAB : ∀ a, algebraMap (X.left.presheaf.stalk x) (F.left.presheaf.stalk z) a =
    lmap i.left z x hz a)
  (hπ : Function.Surjective (algebraMap (X.left.presheaf.stalk x) (F.left.presheaf.stalk z)))

private theorem base_id (h : (⊤ : base.Opens) ≤ (𝟙 base) ⁻¹ᵁ ⊤) (r : Γ(base, ⊤)) :
    ((𝟙 base : base ⟶ base).appLE ⊤ ⊤ h).hom r = r := by
  have h1 : (𝟙 base : base ⟶ base).appLE ⊤ ⊤ h = 𝟙 _ := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact base.presheaf.map_id _
  rw [h1]
  rfl

omit [ModObj Gm X] [IsClosedImmersion i.left] in
include hkA hAB in
private theorem algebraMap_F (r : Γ(base, ⊤)) : algebraMap Γ(base, ⊤) (F.left.presheaf.stalk z) r =
    F.left.presheaf.germ ⊤ z trivial (F.hom.appTop r) := by
  rw [IsScalarTower.algebraMap_apply Γ(base, ⊤) (X.left.presheaf.stalk x), hkA, hAB]
  refine (lmap_germ i.left z x hz ⊤ trivial trivial _).trans ?_
  refine congrArg (F.left.presheaf.germ ⊤ z trivial) ?_
  have h1 := congr($(congrArg Scheme.Hom.appTop (Over.w i)) r)
  rw [Scheme.Hom.comp_appTop] at h1
  exact h1

variable {EA : Algebra.Extension.{0} Γ(base, ⊤) (X.left.presheaf.stalk x)}
  (lX : Lift (E.terms.obstruction.cotangent.resolution (cX U hU)) EA (RingHom.id _)
    (eg (cX U hU) x hx))
  (hE : (extQ hπ EA).Hom (Algebra.Generators.self Γ(base, ⊤)
    (F.left.presheaf.stalk z)).toExtension)

include hkA hAB hE in
/-- The naive comparison on the fixed locus. -/
private theorem naive_F : ∃ (v1 : BT (eg (cX (X := F) (i.left ⁻¹ᵁ U) (hU.preimage i.left)) z hzU)
      (Lam (CF.resolution (cX (X := F) (i.left ⁻¹ᵁ U) (hU.preimage i.left))) 1)
        →ₗ[F.left.presheaf.stalk z] (extQ hπ EA).Cotangent)
    (v0 : BT (eg (cX (X := F) (i.left ⁻¹ᵁ U) (hU.preimage i.left)) z hzU)
      (Lam (CF.resolution (cX (X := F) (i.left ⁻¹ᵁ U) (hU.preimage i.left))) 0)
        →ₗ[F.left.presheaf.stalk z] (extQ hπ EA).CotangentSpace)
    (K : BT (eg (cX U hU) x hx)
      (Lam (E.terms.obstruction.cotangent.resolution (cX U hU)) 0) →+ (extQ hπ EA).Cotangent),
    GoodMap (bd2 _ _) (bd1 _ _) (0 : PUnit.{1} →ₗ[F.left.presheaf.stalk z] (extQ hπ EA).Cotangent)
      (extQ hπ EA).cotangentComplex v1 v0 ∧
    (∀ r k, K (r • k) = lmap i.left z x hz r • K k) ∧
    (∀ k, v1 (sqB M (sqF hU i) z hzU x hx hz 1 k) =
      j1 hπ EA (btLift _ (nl1 lX) k) + K (bd1 _ _ k)) ∧
    ∀ k, v0 (sqB M (sqF hU i) z hzU x hx hz 0 k) =
      j0 hπ EA (btLift _ (nl0 lX) k) + (extQ hπ EA).cotangentComplex (K k) := by
  let cF : AffineChart F.hom := cX (X := F) (i.left ⁻¹ᵁ U) (hU.preimage i.left)
  let ic : Algebra cF.base (F.left.presheaf.stalk z) :=
    ikB
  have hcF : ∀ r : cF.base, algebraMap Γ(base, ⊤) (F.left.presheaf.stalk z) r =
      eg cF z hzU (algebraMap cF.base cF.ring r) := fun r =>
    (algebraMap_F x i z hz hkA hAB r).trans (eg_base (hU.preimage i.left) z hzU r).symm
  obtain ⟨lF⟩ := exists_Lift (CF.resolution cF) (extQ hπ EA) (RingHom.id _) (eg cF z hzU) hcF
  have hs1 : ∀ (r : X.left.presheaf.stalk x) (m : EA.Cotangent),
      (j1 hπ EA).toAddMonoidHom (r • m) = lmap i.left z x hz r • (j1 hπ EA).toAddMonoidHom m :=
    fun r m => by
      rw [← hAB]
      exact (map_smul (j1 hπ EA) r m).trans (algebraMap_smul _ r _).symm
  have hs0 : ∀ (r : X.left.presheaf.stalk x) (m : EA.CotangentSpace),
      (j0 hπ EA).toAddMonoidHom (r • m) = lmap i.left z x hz r • (j0 hπ EA).toAddMonoidHom m :=
    fun r m => by
      rw [← hAB]
      exact (map_smul (j0 hπ EA) r m).trans (algebraMap_smul _ r _).symm
  obtain ⟨K, sK, hK1, hK0⟩ := square_homotopy M (sqF hU i) z hzU x hx hz (E := EA)
    (E' := extQ hπ EA) (show EA.Ring →+* (extQ hπ EA).Ring from RingHom.id EA.Ring)
    (lmap i.left z x hz) (fun p => hAB _) (RingHom.id _) (fun _ => rfl) hs1 hs0
    (fun u h => j1_mk hπ EA u h) (fun p => j0_D hπ EA p) lX (RingHom.id _) (fun _ => rfl)
    (fun _ => rfl) lF (fun r => (base_id le_rfl r).symm)
    (v1 := (btLift _ (nl1 lF)).toAddMonoidHom) (v0 := (btLift _ (nl0 lF)).toAddMonoidHom)
    (fun r k => map_smul (btLift _ (nl1 lF)) r k) (fun r k => map_smul (btLift _ (nl0 lF)) r k)
    (fun ω => btLift_inc _ (nl1 lF) ω) (fun ω => btLift_inc _ (nl0 lF) ω)
  exact ⟨btLift _ (nl1 lF), btLift _ (nl0 lF), K,
    goodNL (R := CF.resolution cF) hcF (locS_spec cF z hzU) lF hE, sK, hK1,
    hK0⟩

end naive

end

/-! ### The weight-zero part at a fixed point -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.EquivariantPerfectObstructionTheoryModels
open MathlibExt.AlgebraicGeometry.EquivariantDerivedObstructionModels
open MathlibExt.AlgebraicGeometry.FixedDerivedObstructionMaps
open MathlibExt.AlgebraicGeometry.TorusFixedSchemeModels
open MathlibExt.AlgebraicGeometry.CotangentSquareResolutionMaps
open MathlibExt.AlgebraicGeometry.GlobalCotangentSquareMaps

attribute [local instance] HasDerivedCategory.standard

variable {X : Over base} [ModObj Gm X] (E : EquivariantPOT X) (t : ℂˣ)
  (x : X.left) (w : (Gm ⊗ X).left) (hw : (sec t X).left x = w)
  (hp : projectionMap X w = x) (ha : actionMap X w = x)

/-- The automorphism of the local ring at a fixed point given by a point of the torus. -/
private def tauA : X.left.presheaf.stalk x →+* X.left.presheaf.stalk x :=
  (lmap (sec t X).left x w hw).comp (lmap (actionMap X) w x ha)

private theorem tauA_const (r : Γ(base, ⊤)) :
    tauA t x w hw ha (X.left.presheaf.germ ⊤ x trivial (X.hom.appTop r)) =
      X.left.presheaf.germ ⊤ x trivial (X.hom.appTop r) := by
  have h1 : (tau t X).left x = x := by
    change (actionMap X) ((sec t X).left x) = x
    rw [hw, ha]
  refine (lmap_comp (sec t X).left (actionMap X) x w x hw ha h1 _).trans ?_
  refine (lmap_germ (tau t X).left x x h1 ⊤ trivial trivial _).trans ?_
  refine congrArg (X.left.presheaf.germ ⊤ x trivial) ?_
  have h2 := congr($(congrArg Scheme.Hom.appTop (Over.w (tau t X))) r)
  rw [Scheme.Hom.comp_appTop] at h2
  exact h2

variable {F : Over base} (i : F ⟶ X) [IsClosedImmersion i.left]
  {CF : CotangentNormalization F.hom}
  (M : SquareMap (fixedSquare i) E.terms.obstruction.cotangent CF)
  (z : F.left) (hz : i.left z = x)

omit [ModObj Gm X] in
private theorem lmap_surjective : Function.Surjective (lmap i.left z x hz) := by
  subst hz
  exact i.left.stalkMap_surjective z

/-- The stalk complex of the restricted source. -/
private abbrev Kz := (SC z).obj ((PC i.left).obj (Ec E))

/-- The restricted obstruction map at a stalk. -/
private abbrev GF (ψ : ∀ x : X.left, (SC x).obj (Ec E) ⟶ (SC x).obj (Lc E)) :
    Kz E i z ⟶ (SC z).obj CF.complex :=
  pullMap i.left z (ψ (i.left z)) ≫ (SC z).map M.cochain

section main
variable [ikA : Algebra Γ(base, ⊤) (X.left.presheaf.stalk x)]
  [ikB : Algebra Γ(base, ⊤) (F.left.presheaf.stalk z)]
  [Algebra (X.left.presheaf.stalk x) (F.left.presheaf.stalk z)]
  [IsScalarTower Γ(base, ⊤) (X.left.presheaf.stalk x) (F.left.presheaf.stalk z)]
  (hkA : ∀ r, algebraMap Γ(base, ⊤) (X.left.presheaf.stalk x) r =
    X.left.presheaf.germ ⊤ x trivial (X.hom.appTop r))
  (hAB : ∀ a, algebraMap (X.left.presheaf.stalk x) (F.left.presheaf.stalk z) a =
    lmap i.left z x hz a)
  (hi' : i.left ≫ (sec t X).left ≫ actionMap X = i.left)
  (KB : ∀ u, algebraMap (X.left.presheaf.stalk x) (F.left.presheaf.stalk z) u = 0 →
    tauA t x w hw ha u - u ∈
      (RingHom.ker (algebraMap (X.left.presheaf.stalk x) (F.left.presheaf.stalk z))) ^ 2 →
    u ∈ (RingHom.ker (algebraMap (X.left.presheaf.stalk x) (F.left.presheaf.stalk z))) ^ 2)
  (ψ : ∀ x : X.left, (SC x).obj (Ec E) ⟶ (SC x).obj (Lc E))
  (hom : Homotopy (GA E w ψ) ((SC w).map E.source.map ≫ GP E w ψ))
  (hm0 : Mono (HomologicalComplex.homologyMap (ψ x) 0))
  (he0 : Epi (HomologicalComplex.homologyMap (ψ x) 0))
  (he1 : Epi (HomologicalComplex.homologyMap (ψ x) (-1)))
  (S1 r1 q1 : Kn (Kz E i z) 1 →ₗ[F.left.presheaf.stalk z] Kn (Kz E i z) 1)
  (S0 r0 q0 : Kn (Kz E i z) 0 →ₗ[F.left.presheaf.stalk z] Kn (Kz E i z) 0)
  (hS1 : ∀ e, S1 (pl i.left z x hz _ e) = pl i.left z x hz _ (Sx E t x w hw hp ha 1 e))
  (hS0 : ∀ e, S0 (pl i.left z x hz _ e) = pl i.left z x hz _ (Sx E t x w hw hp ha 0 e))
  (hq : ∀ e, dK (Kz E i z) (q1 e) = q0 (dK (Kz E i z) e))
  (hr : ∀ e, dK (Kz E i z) (r1 e) = r0 (dK (Kz E i z) e))
  (q1q : ∀ e, q1 (q1 e) = q1 e) (q0q : ∀ e, q0 (q0 e) = q0 e) (Sq0 : ∀ f, S0 (q0 f) = q0 f)
  (mv1 : ∀ e, e - q1 e = r1 e - S1 (r1 e)) (mv0 : ∀ f, f - q0 f = r0 f - S0 (r0 f))

include hkA in
private theorem exists_lX {U : X.left.Opens} (hU : IsAffineOpen U) (hx : x ∈ U)
    (EA : Algebra.Extension.{0} Γ(base, ⊤) (X.left.presheaf.stalk x)) :
    Nonempty (Lift (E.terms.obstruction.cotangent.resolution (cX U hU)) EA (RingHom.id _)
      (eg (cX U hU) x hx)) :=
  exists_Lift (E.terms.obstruction.cotangent.resolution (cX U hU)) EA
    (RingHom.id _) (eg (cX U hU) x hx) fun r => (hkA r).trans (eg_base hU x hx r).symm

include hkA in
private theorem good_X {U : X.left.Opens} (hU : IsAffineOpen U) (hx : x ∈ U)
    {EA : Algebra.Extension.{0} Γ(base, ⊤) (X.left.presheaf.stalk x)}
    (lX : Lift (E.terms.obstruction.cotangent.resolution (cX U hU)) EA (RingHom.id _)
      (eg (cX U hU) x hx))
    (hE : EA.Hom (Algebra.Generators.self Γ(base, ⊤) (X.left.presheaf.stalk x)).toExtension) :
    GoodMap (bd2 _ _) (bd1 _ _) (0 : PUnit.{1} →ₗ[X.left.presheaf.stalk x] EA.Cotangent)
      EA.cotangentComplex (btLift (eg (cX U hU) x hx) (nl1 lX))
      (btLift (eg (cX U hU) x hx) (nl0 lX)) := by
  let ic : Algebra (cX U hU).base (X.left.presheaf.stalk x) := ikA
  have hcX : ∀ r : (cX U hU).base, algebraMap Γ(base, ⊤) (X.left.presheaf.stalk x) r =
      eg (cX U hU) x hx (algebraMap (cX U hU).base (cX U hU).ring r) := fun r =>
    (hkA r).trans (eg_base hU x hx r).symm
  exact goodNL (R := E.terms.obstruction.cotangent.resolution (cX U hU)) hcX
    (locS_spec (cX U hU) x hx) lX hE

include hkA hAB hi' KB hom hm0 he0 he1 hS1 hS0 hq hr q1q q0q Sq0 mv1 mv0 in
private theorem fix_at :
    (∀ c, dLZ CF.complex z c = 0 → ∃ q, q1 q = q ∧ dK (Kz E i z) q = 0 ∧
      ∃ l, c = k1 (GF E i M z ψ) q + dL CF.complex z 1 l) ∧
    (∀ q, q0 q = q → ∀ l, k0 (isZero_pull E i.left z) (GF E i M z ψ) q = dLZ CF.complex z l →
      ∃ e, q1 e = e ∧ dK (Kz E i z) e = q) ∧
    ∀ c, ∃ q, q0 q = q ∧ ∃ l, c = k0 (isZero_pull E i.left z) (GF E i M z ψ) q +
      dLZ CF.complex z l := by
  obtain ⟨U, hU, hx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X.left) (x := x) (U := ⊤) trivial
  obtain ⟨V, hV, hwV, hVV⟩ := exists_isAffineOpen_mem_and_subset (X := (Gm ⊗ X).left) (x := w)
    (U := actionMap X ⁻¹ᵁ U ⊓ projectionMap X ⁻¹ᵁ U)
    ⟨by change actionMap X w ∈ U; rwa [ha], by change projectionMap X w ∈ U; rwa [hp]⟩
  have hVa : V ≤ actionMap X ⁻¹ᵁ U := hVV.trans inf_le_left
  have hVp : V ≤ projectionMap X ⁻¹ᵁ U := hVV.trans inf_le_right
  have hzU : z ∈ i.left ⁻¹ᵁ U := by change i.left z ∈ U; rwa [hz]
  let τ := tauA t x w hw ha
  have hτB : ∀ a, algebraMap (X.left.presheaf.stalk x) (F.left.presheaf.stalk z) (τ a) =
      algebraMap (X.left.presheaf.stalk x) (F.left.presheaf.stalk z) a := fun a => by
    rw [hAB, hAB]
    exact lmap_fix (actionMap X) (sec t X).left i.left z x w hz hw ha hi' a
  have hτk : ∀ r : Γ(base, ⊤), τ (algebraMap _ _ r) = algebraMap _ _ r := fun r => by
    rw [hkA]; exact tauA_const t x w hw ha r
  have hπ : Function.Surjective
      (algebraMap (X.left.presheaf.stalk x) (F.left.presheaf.stalk z)) := fun b => by
    obtain ⟨a, rfl⟩ := lmap_surjective x i z hz b
    exact ⟨a, hAB a⟩
  let EA := (Algebra.Generators.self Γ(base, ⊤) (X.left.presheaf.stalk x)).toExtension
  obtain ⟨τP, hτ1, hτ2⟩ := exists_tauP τ hτk
  obtain ⟨hEF⟩ := exists_homQ (k := Γ(base, ⊤)) hπ
  obtain ⟨lX⟩ := exists_lX E x hkA hU hx EA
  obtain ⟨Tw1, Tw0, sT1, sT0, hT1, hT0, -⟩ :=
    exists_naive_map EA EA τ τP hτ1 (RingHom.id _) hτ2
  obtain ⟨D, hD⟩ := exists_D hπ EA τ hτB τP hτ1 hτ2
  obtain ⟨v1, v0, Ka, Kp, sv1, sv0, hv, hv2, sKa, sKp, hKa1, hKa0, hKp1, hKp0⟩ :=
    naive_W t hU hV x w hx hwV hw E hVa hVp hp ha hkA lX τP hτ1 hτ2 sT1 sT0 hT1 hT0
  have hP1 := projective_x E x 1
  have hP0 := projective_x E x 0
  have hu := goodStalk E.terms.obstruction.cotangent (cX U hU) x hx
  obtain ⟨b1, b0, h0, h1, hb, hb0, hb1⟩ := hu.lift (dK (Kx E x)) (k1 (ψ x))
    (k0 (isZero_one E x) (ψ x)) (k_comm (isZero_one E x) (ψ x))
  obtain ⟨H', sH', hH1, hH0⟩ := eqv_at E t hU hV x w hx hwV hw hVa hVp hp ha ψ hom sv1 sv0 hv hv2
    sKa sKp hKa1 hKa0 hKp1 hKp0 hb hb0 hb1
  obtain ⟨vF1, vF0, KF, hvF, sKF, hKF1, hKF0⟩ := naive_F E hU x hx i M z hzU hz hkA hAB hπ lX hEF
  have hvX := good_X E x hkA hU hx lX (Algebra.Extension.Hom.id EA)
  let vX1 := btLift (eg (cX U hU) x hx) (nl1 lX)
  let vX0 := btLift (eg (cX U hU) x hx) (nl0 lX)
  let θ1 : Kn (Kx E x) 1 →ₗ[X.left.presheaf.stalk x] EA.Cotangent := vX1.comp b1
  let θ0 : Kn (Kx E x) 0 →ₗ[X.left.presheaf.stalk x] EA.CotangentSpace := vX0.comp b0
  have exA : ∀ p m, θ0 p = EA.cotangentComplex m → ∃ e, dK (Kx E x) e = p ∧ θ1 e = m :=
    fun p m h => zig_exact hu hvX hb hb0 hb1 (inj0_of (isZero_one E x) (ψ x) hm0)
      (sur1_of (ψ x) he1) p m h
  have suA : ∀ y, ∃ p m, y = θ0 p + EA.cotangentComplex m :=
    zig_surj hu hvX hb0 (sur0_of (isZero_one E x) (ψ x) he0)
  have hj1 : ∀ (r : X.left.presheaf.stalk x) (m : EA.Cotangent), j1 hπ EA (r • m) =
      algebraMap _ (F.left.presheaf.stalk z) r • j1 hπ EA m := fun r m =>
    (map_smul (j1 hπ EA) r m).trans (algebraMap_smul _ r _).symm
  have hj0 : ∀ (r : X.left.presheaf.stalk x) (m : EA.CotangentSpace), j0 hπ EA (r • m) =
      algebraMap _ (F.left.presheaf.stalk z) r • j0 hπ EA m := fun r m =>
    (map_smul (j0 hπ EA) r m).trans (algebraMap_smul _ r _).symm
  obtain ⟨t1, ht1⟩ := (pl_isExt i.left z x hz ((Ec E).X (-((1 : ℕ) : ℤ)))).lift _
    ((j1 hπ EA).toAddMonoidHom.comp θ1.toAddMonoidHom) (fun r p => by
      change j1 hπ EA (θ1 (r • p)) = _ • j1 hπ EA (θ1 p)
      rw [map_smul, hj1, hAB])
  obtain ⟨t0, ht0⟩ := (pl_isExt i.left z x hz ((Ec E).X (-((0 : ℕ) : ℤ)))).lift _
    ((j0 hπ EA).toAddMonoidHom.comp θ0.toAddMonoidHom) (fun r p => by
      change j0 hπ EA (θ0 (r • p)) = _ • j0 hπ EA (θ0 p)
      rw [map_smul, hj0, hAB])
  obtain ⟨Hq, hHq⟩ := (pl_isExt i.left z x hz ((Ec E).X (-((0 : ℕ) : ℤ)))).lift _
    ((j1 hπ EA).toAddMonoidHom.comp H') (fun r p => by
      change j1 hπ EA (H' (r • p)) = _ • j1 hπ EA (H' p)
      rw [sH', hj1, ← hAB]
      congr 1
      exact hτB r)
  let pu1 : Kn (Kx E x) 1 →ₛₗ[algebraMap (X.left.presheaf.stalk x) (F.left.presheaf.stalk z)]
      Kn (Kz E i z) 1 :=
    { toFun := pl i.left z x hz ((Ec E).X (-((1 : ℕ) : ℤ)))
      map_add' := map_add _
      map_smul' := fun r p => by
        rw [hAB]; exact (pl i.left z x hz ((Ec E).X (-((1 : ℕ) : ℤ)))).map_smulₛₗ r p }
  let pu0 : Kn (Kx E x) 0 →ₛₗ[algebraMap (X.left.presheaf.stalk x) (F.left.presheaf.stalk z)]
      Kn (Kz E i z) 0 :=
    { toFun := pl i.left z x hz ((Ec E).X (-((0 : ℕ) : ℤ)))
      map_add' := map_add _
      map_smul' := fun r p => by
        rw [hAB]; exact (pl i.left z x hz ((Ec E).X (-((0 : ℕ) : ℤ)))).map_smulₛₗ r p }
  have hd : ∀ e, dK (Kz E i z) (pu1 e) = pu0 (dK (Kx E x) e) := fun e =>
    (pl_naturality i.left z x hz ((Ec E).d _ _) e).symm
  have hcA : ∀ e, EA.cotangentComplex (θ1 e) = θ0 (dK (Kx E x) e) := fun e =>
    (hvX.comm (b1 e)).trans (congrArg vX0 (hb e))
  obtain ⟨Fa, Fb, Fc⟩ := al_quot hπ EA (dK (Kx E x)) (dK (Kz E i z)) pu1 pu0
    (pl_surjective i.left z x hz (lmap_surjective x i z hz) _)
    (pl_surjective i.left z x hz (lmap_surjective x i z hz) _) hd θ1 θ0 t1 t0 ht1 ht0 exA suA
    τ hτB τP hτ1 KB D hD (Sx E t x w hw hp ha 1) (Sx E t x w hw hp ha 0)
    S1.toAddMonoidHom r1.toAddMonoidHom q1.toAddMonoidHom S0.toAddMonoidHom r0.toAddMonoidHom
    q0.toAddMonoidHom hS1 hS0 H' Hq.toAddMonoidHom hHq
    (fun e => by
      have h2 := congrArg (j1 hπ EA) (hH1 e)
      rw [tw_one hπ EA τ hτB τP hτ1 D hD hT1, map_add] at h2
      refine Eq.trans ?_ h2
      congr 2
      rw [← hcA]
      exact (j_comm hπ EA (θ1 e)).symm)
    (fun p => by
      have h2 := congrArg (j0 hπ EA) (hH0 p)
      rw [tw_zero hπ EA τ hτB τP hτ1 D hD sT0 hT0, map_add, ← j_comm] at h2
      exact h2)
    hq hr q1q q0q Sq0 mv1 mv0
  exact fix_core (pl_isExt i.left z x hz ((Ec E).X (-((1 : ℕ) : ℤ))))
    (pl_isExt i.left z x hz ((Ec E).X (-((0 : ℕ) : ℤ)))) hd
    (goodStalk CF (cX (X := F) (i.left ⁻¹ᵁ U) (hU.preimage i.left)) z hzU)
    (sqMaps_stalk M (sqF hU i) z hzU x hx hz) hb hb0 hb1
    (a1 := k1 (GF E i M z ψ)) (a0 := k0 (isZero_pull E i.left z) (GF E i M z ψ))
    (fun e => sq_eval E x ψ M z hz 1 e)
    (fun e => Subtype.ext (sq_eval E x ψ M z hz 0 e)) hvF
    (jv1 := (j1 hπ EA).toAddMonoidHom.comp vX1.toAddMonoidHom)
    (jv0 := (j0 hπ EA).toAddMonoidHom.comp vX0.toAddMonoidHom) ht1 ht0 sKF hKF1 hKF0 Fa Fb Fc

end main

end

/-! ### Characters and general points of the torus -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open LaurentPolynomial CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.TorusFixedSchemeModels

private theorem exists_pt {R : Type} [CommRing R] [Algebra ℂ R] (f : SpO R ⟶ Gm) :
    ∃ g : Rˣ, f = pt g := by
  obtain ⟨φ, rfl⟩ := (Spec.mapMulEquiv (R := ℂ) (S := ℂ[T;T⁻¹]) (T := R)).surjective f
  refine ⟨Units.map (φ.ofConv : ℂ[T;T⁻¹] →* R) (tU ℂ), ?_⟩
  rw [pt]
  congr 1
  apply WithConv.ofConv_injective
  refine laurent_algHom_ext ?_
  change _ = evA _ (T 1)
  rw [evA_T, zpow_one]
  rfl

private theorem pt_injective {R : Type} [CommRing R] [Algebra ℂ R] {g g' : Rˣ} (h : pt g = pt g') :
    g = g' := by
  have h1 := (Spec.mapMulEquiv (R := ℂ) (S := ℂ[T;T⁻¹]) (T := R)).injective h
  have h2 : evA g = evA g' := congrArg WithConv.ofConv h1
  have h3 := congr($h2 (T 1))
  rw [evA_T, evA_T, zpow_one, zpow_one] at h3
  exact Units.ext h3

/-- The Laurent unit of a character. -/
private def chU (χ : Character Gm) : (ℂ[T;T⁻¹])ˣ := (exists_pt (R := ℂ[T;T⁻¹]) χ.map).choose

private theorem chU_spec (χ : Character Gm) : χ.map = pt (chU χ) :=
  (exists_pt (R := ℂ[T;T⁻¹]) χ.map).choose_spec

private theorem isTrivial_iff (χ : Character Gm) : IsTrivialCharacter χ ↔ chU χ = 1 := by
  have h1 : (toUnit Gm ≫ η[Gm] : Gm ⟶ Gm) = pt (R := ℂ[T;T⁻¹]) 1 := pt_one.symm
  rw [IsTrivialCharacter, h1, chU_spec]
  exact ⟨fun h => pt_injective h, fun h => by rw [h]⟩

/-- The value of the inverse of a character at a point. -/
private def chV (χ : Character Gm) (t : ℂˣ) : ℂ := evA t ((chU χ)⁻¹ : (ℂ[T;T⁻¹])ˣ)

private theorem chV_trivial (χ : Character Gm) (t : ℂˣ) (h : IsTrivialCharacter χ) :
    chV χ t = 1 := by
  rw [chV, (isTrivial_iff χ).1 h, inv_one, Units.val_one, map_one]

/-- Constants in a stalk. -/
private def cst {F : Over base} (z : F.left) : ℂ →+* F.left.presheaf.stalk z :=
  ((F.left.presheaf.germ ⊤ z trivial).hom.comp F.hom.appTop.hom).comp
    (Scheme.ΓSpecIso (.of ℂ)).inv.hom

private theorem Spec_appTop {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) :
    (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso (.of R)).inv a) =
      (Scheme.ΓSpecIso (.of S)).inv (φ a) :=
  congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) a).symm

private theorem gmUnit_inv : ((gmUnit⁻¹ : Γ(Gm.left, ⊤)ˣ) : Γ(Gm.left, ⊤)) =
    (Scheme.ΓSpecIso (.of ℂ[T;T⁻¹])).inv ((tU ℂ)⁻¹ : (ℂ[T;T⁻¹])ˣ) := by
  exact congrArg Units.val (map_inv (Units.map
    (Scheme.ΓSpecIso (.of ℂ[T;T⁻¹])).inv.hom.toMonoidHom) (tU ℂ)).symm

private theorem chV_function (χ : Character Gm) (t : ℂˣ) :
    (tp t).left.appTop (χ.map.left.appTop ((gmUnit⁻¹ : Γ(Gm.left, ⊤)ˣ) : Γ(Gm.left, ⊤))) =
      (Scheme.ΓSpecIso (.of ℂ)).inv (chV χ t) := by
  have h1 : χ.map.left.appTop ((gmUnit⁻¹ : Γ(Gm.left, ⊤)ˣ) : Γ(Gm.left, ⊤)) =
      (Scheme.ΓSpecIso (.of ℂ[T;T⁻¹])).inv ((chU χ)⁻¹ : (ℂ[T;T⁻¹])ˣ) := by
    rw [gmUnit_inv, chU_spec]
    refine (Spec_appTop (evA (chU χ)).toRingHom _).trans ?_
    congr 1
    have h2 : Units.map ((evA (chU χ) : ℂ[T;T⁻¹] →* ℂ[T;T⁻¹])) (tU ℂ) = chU χ := by
      ext1
      refine (evA_T (chU χ) 1).trans ?_
      rw [zpow_one]
    conv_rhs => rw [← h2, ← map_inv]
    rfl
  rw [h1]
  exact Spec_appTop (evA t).toRingHom _

private theorem character_scalar {F : Over base} (t : ℂˣ) (z : F.left) (v : (Gm ⊗ F).left)
    (hv : (sec t F).left z = v) (χ : Character Gm) :
    lmap (sec t F).left z v hv ((Gm ⊗ F).left.presheaf.germ ⊤ v trivial
      (inverseCharacterFunction χ F)) = cst z (chV χ t) := by
  refine (lmap_germ (sec t F).left z v hv ⊤ trivial trivial _).trans ?_
  refine congrArg (F.left.presheaf.germ ⊤ z trivial) ?_
  have h1 : (sec t F).left ≫ (fst Gm F).left = F.hom ≫ (tp t).left :=
    congrArg Over.Hom.left (sec_fst t F)
  have h2 : ∀ s, (sec t F).left.appTop ((fst Gm F).left.appTop s) =
      F.hom.appTop ((tp t).left.appTop s) := by
    intro s
    have h3 := congr($(congrArg Scheme.Hom.appTop h1) s)
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h3
    exact h3
  refine (h2 _).trans ?_
  exact congrArg F.hom.appTop (chV_function χ t)

/-- A Laurent polynomial has finitely many zeros. -/
private theorem finite_zeros (P : ℂ[T;T⁻¹]) (hP : P ≠ 0) : {t : ℂˣ | evA t P = 0}.Finite := by
  obtain ⟨n, p, hp⟩ := P.exists_T_pow
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp
    refine hP ?_
    have h1 : P * T n * T (-(n : ℤ)) = 0 := by rw [← hp, zero_mul]
    rwa [_root_.mul_assoc, ← T_add, add_neg_cancel, T_zero, _root_.mul_one] at h1
  refine Set.Finite.of_finite_image (f := ((↑) : ℂˣ → ℂ)) ?_ Units.val_injective.injOn
  refine (p.roots.toFinset.finite_toSet).subset ?_
  rintro _ ⟨t, ht, rfl⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
  have h1 : evA t (Polynomial.toLaurent p) = 0 := by
    rw [hp, map_mul, show evA t P = 0 from ht, zero_mul]
  have h2 : evA t (Polynomial.toLaurent p) = Polynomial.eval₂ (algebraMap ℂ ℂ) t p :=
    eval₂_toLaurent _ _ p
  rw [h2] at h1
  simpa [Polynomial.eval₂_eq_eval_map] using h1

/-- A general point of the torus: of infinite order, and not a zero of countably many given
Laurent polynomials. -/
private theorem exists_general {I : Type} [Countable I] (P : I → ℂ[T;T⁻¹]) (hP : ∀ i, P i ≠ 0) :
    ∃ t : ℂˣ, (∀ n : ℤ, n ≠ 0 → t ^ n ≠ 1) ∧ ∀ i, evA t (P i) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hbad : (Set.univ : Set ℂˣ) ⊆ (⋃ n : {n : ℤ // n ≠ 0}, {t | evA t (T n.1 - 1) = 0}) ∪
      ⋃ i, {t | evA t (P i) = 0} := by
    intro t _
    by_cases h : ∀ n : ℤ, n ≠ 0 → t ^ n ≠ 1
    · obtain ⟨i, hi⟩ := hcon t h
      exact Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
    · push Not at h
      obtain ⟨n, hn, h1⟩ := h
      refine Or.inl (Set.mem_iUnion.2 ⟨⟨n, hn⟩, ?_⟩)
      change evA t (T n - 1) = 0
      rw [map_sub, evA_T, map_one, h1, Units.val_one, sub_self]
  have hT : ∀ n : ℤ, n ≠ 0 → (T n - 1 : ℂ[T;T⁻¹]) ≠ 0 := by
    intro n hn h
    have e : ∀ m : ℤ, (T m : ℂ[T;T⁻¹]).coeff 0 = if m = 0 then 1 else 0 := fun m => by
      have h1 := coeff_CT (1 : ℂ) m 0
      rwa [map_one, _root_.one_mul] at h1
    rw [sub_eq_zero, ← T_zero] at h
    have h2 := (e n).symm.trans ((congrArg (fun p : ℂ[T;T⁻¹] => p.coeff 0) h).trans (e 0))
    rw [ite_eq_right hn, ite_eq_left rfl] at h2
    exact zero_ne_one h2
  have hc : (Set.univ : Set ℂˣ).Countable := by
    refine Set.Countable.mono hbad (Set.Countable.union ?_ ?_)
    · exact Set.countable_iUnion fun n => (finite_zeros _ (hT n.1 n.2)).countable
    · exact Set.countable_iUnion fun i => (finite_zeros _ (hP i)).countable
  have hc' : (Set.univ : Set ℂ).Countable := by
    refine Set.Countable.mono ?_ ((hc.image ((↑) : ℂˣ → ℂ)).union (Set.countable_singleton 0))
    intro c _
    by_cases h : c = 0
    · exact Or.inr h
    · exact Or.inl ⟨Units.mk0 c h, trivial, rfl⟩
  exact not_countable_complex hc'

private theorem chV_ne_one (χ : Character Gm) (h : ¬ IsTrivialCharacter χ) :
    (((chU χ)⁻¹ : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹]) - 1 ≠ 0 := by
  intro h1
  rw [sub_eq_zero] at h1
  refine h ((isTrivial_iff χ).2 ?_)
  have h2 : (chU χ)⁻¹ = 1 := Units.ext h1
  exact inv_eq_one.1 h2

end

/-! ### Projectors of diagonalizable operators -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open LaurentPolynomial CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.TorusFixedSchemeModels
open MathlibExt.AlgebraicGeometry.LinearizedLineBundles

section poly
variable {B Q Q' : Type} [CommRing B] [AddCommGroup Q] [Module B Q] [AddCommGroup Q'] [Module B Q']
  (alg : ℂ →+* B) (S : Q →ₗ[B] Q) (S' : Q' →ₗ[B] Q')

/-- A polynomial in an operator. -/
private def pOp (P : Polynomial ℂ) : Q →ₗ[B] Q := Polynomial.aeval S (P.map alg)

private theorem pOp_eigen (P : Polynomial ℂ) (c : ℂ) (m : Q) (h : S m = alg c • m) :
    pOp alg S P m = alg (P.eval c) • m := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have h1 : pOp alg S (p + q) = pOp alg S p + pOp alg S q := by simp [pOp]
    rw [h1, LinearMap.add_apply, hp, hq, Polynomial.eval_add, map_add, add_smul]
  | monomial n a =>
    have h2 : ∀ n : ℕ, (S ^ n) m = alg (c ^ n) • m := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, ← map_mul, pow_succ]
    have h1 : pOp alg S (Polynomial.monomial n a) m = alg a • (S ^ n) m := by
      simp [pOp, Polynomial.aeval_monomial]
    rw [h1, h2, smul_smul, ← map_mul, Polynomial.eval_monomial]

private theorem pOp_comm (d : Q →ₗ[B] Q') (h : ∀ m, d (S m) = S' (d m)) (P : Polynomial ℂ) (m : Q) :
    d (pOp alg S P m) = pOp alg S' P (d m) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have h1 : pOp alg S (p + q) = pOp alg S p + pOp alg S q := by simp [pOp]
    have h1' : pOp alg S' (p + q) = pOp alg S' p + pOp alg S' q := by simp [pOp]
    rw [h1, h1', LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | monomial n a =>
    have h2 : ∀ n : ℕ, d ((S ^ n) m) = (S' ^ n) (d m) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]
    have h1 : pOp alg S (Polynomial.monomial n a) m = alg a • (S ^ n) m := by
      simp [pOp, Polynomial.aeval_monomial]
    have h1' : pOp alg S' (Polynomial.monomial n a) (d m) = alg a • (S' ^ n) (d m) := by
      simp [pOp, Polynomial.aeval_monomial]
    rw [h1, h1', map_smul, h2]

/-- An operator with finitely many eigenvalues. -/
private def Diag (Λ : Finset ℂ) : Prop := ∀ {p : Q → Prop}, p 0 →
  (∀ c ∈ Λ, ∀ m, S m = alg c • m → p m) → (∀ a b, p a → p b → p (a + b)) → ∀ m, p m

private theorem exists_projector (Λ : Finset ℂ) : ∃ P R : Polynomial ℂ, (∀ c ∈ Λ, P.eval c =
    if c = 1 then 1 else 0) ∧ ∀ c ∈ Λ, R.eval c = if c = 1 then 0 else (1 - c)⁻¹ := by
  classical
  exact ⟨Lagrange.interpolate Λ id fun c => if c = 1 then 1 else 0,
    Lagrange.interpolate Λ id fun c => if c = 1 then 0 else (1 - c)⁻¹,
    fun c hc => Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn hc,
    fun c hc => Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn hc⟩

variable {alg S} {Λ : Finset ℂ} (hS : Diag alg S Λ) {P R : Polynomial ℂ}
  (hP : ∀ c ∈ Λ, P.eval c = if c = 1 then 1 else 0)
  (hR : ∀ c ∈ Λ, R.eval c = if c = 1 then 0 else (1 - c)⁻¹)
include hS hP

private theorem diag_idem (m : Q) : pOp alg S P (pOp alg S P m) = pOp alg S P m := by
  refine hS (p := fun m => pOp alg S P (pOp alg S P m) = pOp alg S P m) (by simp)
    (fun c hc m hm => ?_) (fun a b ha hb => by rw [map_add, map_add, ha, hb]) m
  rw [pOp_eigen alg S P c m hm, map_smul, pOp_eigen alg S P c m hm, hP c hc]
  split_ifs <;> simp

private theorem diag_fix (m : Q) : S (pOp alg S P m) = pOp alg S P m := by
  refine hS (p := fun m => S (pOp alg S P m) = pOp alg S P m) (by simp)
    (fun c hc m hm => ?_) (fun a b ha hb => by rw [map_add, map_add, ha, hb]) m
  rw [pOp_eigen alg S P c m hm, map_smul, hm, hP c hc]
  split_ifs with h
  · rw [h]; simp
  · simp

include hR in
private theorem diag_move (m : Q) : m - pOp alg S P m = pOp alg S R m - S (pOp alg S R m) := by
  refine hS (p := fun m => m - pOp alg S P m = pOp alg S R m - S (pOp alg S R m)) (by simp)
    (fun c hc m hm => ?_) (fun a b ha hb => by
      rw [map_add, map_add, map_add, add_sub_add_comm, ha, hb, add_sub_add_comm]) m
  rw [pOp_eigen alg S P c m hm, pOp_eigen alg S R c m hm, map_smul, hm, hP c hc, hR c hc]
  split_ifs with h
  · simp
  · have h1 : (1 - c)⁻¹ * (1 - c) = 1 := inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm h))
    rw [map_zero, zero_smul, sub_zero, smul_smul, ← sub_smul, ← map_mul, ← map_sub, ← mul_one_sub,
      h1, map_one, one_smul]

end poly

end

/-! ### The operator on a weight decomposition -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open LaurentPolynomial CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.TorusFixedSchemeModels
open MathlibExt.AlgebraicGeometry.LinearizedLineBundles

private theorem desc_lift_retract {C J : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    [Finite J] {K : J → C} {M : C} (inc : ∀ j, K j ⟶ M) (pr : ∀ j, M ⟶ K j)
    (h1 : ∀ j, inc j ≫ pr j = 𝟙 _) (h2 : ∀ j k, j ≠ k → inc j ≫ pr k = 0) :
    biproduct.desc inc ≫ biproduct.lift pr = 𝟙 (⨁ K) := by
  classical
  refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun k => ?_
  simp only [Category.assoc, biproduct.lift_π, Category.comp_id]
  rw [← Category.assoc, biproduct.ι_desc]
  by_cases h : j = k
  · subst h
    rw [h1, biproduct.ι_π_self]
  · rw [h2 _ _ h, biproduct.ι_π_ne _ h]

private theorem lift_desc_subtype {C J : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    [Fintype J] (p : J → Prop) [DecidablePred p] {K : J → C} {M : C}
    (inc : ∀ j, K j ⟶ M) (pr : ∀ j, M ⟶ K j) :
    biproduct.lift (fun j : {j // p j} => pr j.val) ≫ biproduct.desc (fun j => inc j.val) =
      ∑ j, if p j then pr j ≫ inc j else 0 := by
  rw [biproduct.lift_desc, ← Finset.sum_filter]
  exact (Finset.sum_subtype (s := Finset.univ.filter p) (p := p) (fun j => by simp)
    (fun j => pr j ≫ inc j)).symm

section decomp
variable {X F : Over base} [ModObj Gm X] {i : F ⟶ X} {hi : FixedPoint Gm X i}
  {N : X.left.Modules} {A : Linearization Gm X N} (D : WeightDecomposition A i hi)

private theorem fixed_retract : D.fixedInclusion ≫ D.fixedProjection = 𝟙 D.fixed := by
  classical
  let _ := Fintype.ofFinite {j : Fin D.count // IsTrivialCharacter (D.character j)}
  exact desc_lift_retract (fun j : {j : Fin D.count // IsTrivialCharacter (D.character j)} =>
    D.inclusion j.val) (fun j => D.projection j.val) (fun j => D.retract j.val)
    (fun j k h => D.orthogonal _ _ (fun h' => h (Subtype.ext h')))

open Classical in
private theorem fixed_sum : D.fixedProjection ≫ D.fixedInclusion =
    ∑ j, if IsTrivialCharacter (D.character j) then D.projection j ≫ D.inclusion j else 0 := by
  let _ := Fintype.ofFinite {j : Fin D.count // IsTrivialCharacter (D.character j)}
  exact lift_desc_subtype (fun j => IsTrivialCharacter (D.character j)) D.inclusion D.projection

end decomp

section stalk
variable {X F : Over base} [ModObj Gm X] (t : ℂˣ) (i : F ⟶ X) (hi : FixedPoint Gm X i)
  (z : F.left) (x : X.left) (w : (Gm ⊗ X).left) (hz : i.left z = x)
  (hw : (sec t X).left x = w)
  (hp : (projection Gm X) w = x) (ha : (action Gm X) w = x)
  {N : X.left.Modules} {A : Linearization Gm X N} (D : WeightDecomposition A i hi)

private theorem opT_eigen (j : Fin D.count) (m : (stalkF z).obj (D.bundle j)) :
    opT (action Gm X) (projection Gm X) (sec t X).left (secX_left t) i.left z x w hz hw hp ha
        (fix_left t i hi) A.comparison.hom ((stalkF z).map (D.inclusion j) m) =
      cst z (chV (D.character j) t) • (stalkF z).map (D.inclusion j) m := by
  let v := (sec t F).left z
  have hvp : (snd Gm F).left v = z := by
    have := congr($(secF_left (F := F) t) z)
    exact this
  have hvw : (Gm ◁ i).left v = w := by
    have h1 := congr($(congrArg Over.Hom.left (comp_sec t i)) z)
    refine h1.symm.trans ?_
    change (sec t X).left (i.left z) = w
    rw [hz, hw]
  rw [opT_fixed t i hi z x w v hz hw rfl hp ha hvp hvw]
  have h2 := D.eigen j
  have h3 : (stalkF v).map (fixedComparison A i hi).hom
      (pl (snd Gm F).left v z hvp _ ((stalkF z).map (D.inclusion j) m)) =
      (stalkF v).map ((Scheme.Modules.pullback (snd Gm F).left).map (D.inclusion j))
        ((Gm ⊗ F).left.presheaf.germ ⊤ v trivial (inverseCharacterFunction (D.character j) F) •
          pl (snd Gm F).left v z hvp _ m) := by
    refine (congrArg ((stalkF v).map (fixedComparison A i hi).hom)
      (pl_naturality (snd Gm F).left v z hvp (D.inclusion j) m)).trans ?_
    rw [← stalk_comp_apply, h2, stalk_comp_apply, stalk_scalarEnd]
  rw [h3]
  refine (congrArg (sp _ _ _ z v rfl hvp _) (map_smul ((stalkF v).map
    ((Scheme.Modules.pullback (snd Gm F).left).map (D.inclusion j))).hom _ _)).trans ?_
  refine (sp_smul _ _ _ z v rfl hvp _ _ _).trans ?_
  rw [character_scalar t z v rfl]
  congr 1
  refine (sp_nat _ _ (secF_left t) z v rfl hvp (D.inclusion j) _).trans ?_
  rw [sp_pl]

private theorem stalk_sum_apply {Y : Scheme.{0}} (y : Y) {M K : Y.Modules} {J : Type} (s : Finset J)
    (f : J → (M ⟶ K)) (m) : (stalkF y).map (∑ j ∈ s, f j) m = ∑ j ∈ s, (stalkF y).map (f j) m := by
  classical
  rw [Functor.map_sum]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

variable {En : X.left.Modules} (e : N ⟶ En) (he : IsIso e)
  (Sn : (Scheme.Modules.pullback (action Gm X)).obj En ⟶
    (Scheme.Modules.pullback (projection Gm X)).obj En)
  (hSn : (Scheme.Modules.pullback (action Gm X)).map e ≫ Sn =
    A.comparison.hom ≫ (Scheme.Modules.pullback (projection Gm X)).map e)

/-- The operator of a point of the torus on a term of the source complex. -/
private abbrev opS :
    (stalkF z).obj ((Scheme.Modules.pullback i.left).obj En) →ₗ[F.left.presheaf.stalk z]
    (stalkF z).obj ((Scheme.Modules.pullback i.left).obj En) :=
  opT (action Gm X) (projection Gm X) (sec t X).left (secX_left t) i.left z x w hz hw hp ha
    (fix_left t i hi) Sn

/-- The transport of an element to a term of the source complex. -/
private abbrev trE :
    (stalkF z).obj ((Scheme.Modules.pullback i.left).obj N) →ₗ[F.left.presheaf.stalk z]
    (stalkF z).obj ((Scheme.Modules.pullback i.left).obj En) :=
  ((stalkF z).map ((Scheme.Modules.pullback i.left).map e)).hom

omit [ModObj Gm X] in
include he in
private theorem trE_surjective : Function.Surjective (trE i z e) := by
  have h1 : IsIso ((stalkF z).map ((Scheme.Modules.pullback i.left).map e)) := inferInstance
  exact ((ConcreteCategory.isIso_iff_bijective _).1 h1).2

omit [ModObj Gm X] in
include he in
private theorem trE_injective : Function.Injective (trE i z e) := by
  have h1 : IsIso ((stalkF z).map ((Scheme.Modules.pullback i.left).map e)) := inferInstance
  exact ((ConcreteCategory.isIso_iff_bijective _).1 h1).1

include hSn in
private theorem opS_eigen (j : Fin D.count) (m : (stalkF z).obj (D.bundle j)) :
    opS t i hi z x w hz hw hp ha Sn (trE i z e ((stalkF z).map (D.inclusion j) m)) =
      cst z (chV (D.character j) t) • trE i z e ((stalkF z).map (D.inclusion j) m) := by
  refine (opT_nat _ _ _ (secX_left t) i.left z x w hz hw hp ha (fix_left t i hi)
    A.comparison.hom Sn e hSn _).trans ?_
  refine (congrArg ((stalkF z).map ((Scheme.Modules.pullback i.left).map e)).hom
    (opT_eigen t i hi z x w hz hw hp ha D j m)).trans ?_
  exact map_smul _ _ _

private theorem decomp_apply (n : (stalkF z).obj ((Scheme.Modules.pullback i.left).obj N)) :
    n = ∑ j, (stalkF z).map (D.inclusion j) ((stalkF z).map (D.projection j) n) := by
  have h1 := congr($(congrArg (stalkF z).map D.complete) n)
  rw [stalk_sum_apply, CategoryTheory.Functor.map_id] at h1
  refine h1.symm.trans ?_
  exact Finset.sum_congr rfl fun j _ => stalk_comp_apply z _ _ n

include he hSn in
private theorem term_diag (Λ : Finset ℂ) (hΛ : ∀ j, chV (D.character j) t ∈ Λ) :
    Diag (cst z) (opS t i hi z x w hz hw hp ha Sn) Λ := by
  intro p h0 h1 h2 m
  obtain ⟨n, rfl⟩ := trE_surjective i z e he m
  rw [decomp_apply i hi z D n, map_sum]
  refine Finset.sum_induction _ p h2 h0 fun j _ => ?_
  exact h1 _ (hΛ j) _ (opS_eigen t i hi z x w hz hw hp ha D e Sn hSn j _)

include hSn in
open Classical in
private theorem term_fixed (Λ : Finset ℂ) (hΛ : ∀ j, chV (D.character j) t ∈ Λ)
    (hne : ∀ j, ¬ IsTrivialCharacter (D.character j) → chV (D.character j) t ≠ 1)
    {P : Polynomial ℂ} (hP : ∀ c ∈ Λ, P.eval c = if c = 1 then 1 else 0)
    (n : (stalkF z).obj ((Scheme.Modules.pullback i.left).obj N)) :
    pOp (cst z) (opS t i hi z x w hz hw hp ha Sn) P (trE i z e n) =
      trE i z e ((stalkF z).map D.fixedInclusion ((stalkF z).map D.fixedProjection n)) := by
  have h0 : (stalkF z).map D.fixedInclusion ((stalkF z).map D.fixedProjection n) =
      ∑ j, (stalkF z).map (if IsTrivialCharacter (D.character j) then
        D.projection j ≫ D.inclusion j else 0) n := by
    rw [← stalk_sum_apply, ← fixed_sum]
    exact (stalk_comp_apply z _ _ n).symm
  rw [h0]
  conv_lhs => rw [decomp_apply i hi z D n]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pOp_eigen (cst z) _ P _ _ (opS_eigen t i hi z x w hz hw hp ha D e Sn hSn j _), hP _ (hΛ j)]
  by_cases h : IsTrivialCharacter (D.character j)
  · rw [chV_trivial _ t h, ite_eq_left rfl, ite_eq_left h, map_one, one_smul, stalk_comp_apply]
  · rw [ite_eq_right (hne j h), ite_eq_right h, map_zero, zero_smul]
    refine (map_zero (trE i z e)).symm.trans ?_
    congr 1
    rw [Functor.map_zero]
    rfl

end stalk

end

/-! ### The fixed source as the invariants of the operator -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.GlobalPOTVirtualClass
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.EquivariantPerfectObstructionTheoryModels
open MathlibExt.AlgebraicGeometry.EquivariantDerivedObstructionModels
open MathlibExt.AlgebraicGeometry.FixedDerivedObstructionMaps
open MathlibExt.AlgebraicGeometry.DerivedTwoTermObstructionModels
open MathlibExt.AlgebraicGeometry.TorusFixedSchemeModels
open MathlibExt.AlgebraicGeometry.LinearizedLineBundles

attribute [local instance] HasDerivedCategory.standard

section src
variable {X F : Over base} [ModObj Gm X] (t : ℂˣ) (i : F ⟶ X) (hi : FixedPoint Gm X i)
  (z : F.left) (x : X.left) (w : (Gm ⊗ X).left) (hz : i.left z = x)
  (hw : (sec t X).left x = w)
  (hp : (projection Gm X) w = x) (ha : (action Gm X) w = x)
  {N : X.left.Modules} {A : Linearization Gm X N} (D : WeightDecomposition A i hi)
  {En : X.left.Modules} (e : N ⟶ En) (he : IsIso e)
  (Sn : (Scheme.Modules.pullback (action Gm X)).obj En ⟶
    (Scheme.Modules.pullback (projection Gm X)).obj En)
  (hSn : (Scheme.Modules.pullback (action Gm X)).map e ≫ Sn =
    A.comparison.hom ≫ (Scheme.Modules.pullback (projection Gm X)).map e)
  {FM : F.left.Modules} (eF : D.fixed ⟶ FM) (heF : IsIso eF)
  (fK : FM ⟶ (Scheme.Modules.pullback i.left).obj En)
  (hfK : eF ≫ fK = D.fixedInclusion ≫ (Scheme.Modules.pullback i.left).map e)

include heF hfK in
private theorem src_form (m : (stalkF z).obj FM) : ∃ y : (stalkF z).obj D.fixed,
    m = (stalkF z).map eF y ∧
      (stalkF z).map fK m = trE i z e ((stalkF z).map D.fixedInclusion y) := by
  have h1 : IsIso ((stalkF z).map eF) := inferInstance
  obtain ⟨y, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 h1).2 m
  refine ⟨y, rfl, ?_⟩
  refine (stalk_comp_apply z eF fK y).symm.trans ?_
  rw [hfK]
  exact stalk_comp_apply z _ _ y

private theorem fixed_retract_apply (y : (stalkF z).obj D.fixed) :
    (stalkF z).map D.fixedProjection ((stalkF z).map D.fixedInclusion y) = y := by
  rw [← stalk_comp_apply, fixed_retract, CategoryTheory.Functor.map_id]
  rfl

include he heF hfK in
private theorem src_injective (m : (stalkF z).obj FM) (hm : (stalkF z).map fK m = 0) : m = 0 := by
  obtain ⟨y, rfl, hy⟩ := src_form i hi z D e eF heF fK hfK m
  rw [hm] at hy
  have h1 := trE_injective i z e he (hy.symm.trans (map_zero _).symm)
  have h2 := fixed_retract_apply i hi z D y
  rw [h1, map_zero] at h2
  rw [← h2, map_zero]

variable (Λ : Finset ℂ) (hΛ : ∀ j, chV (D.character j) t ∈ Λ)
    (hne : ∀ j, ¬ IsTrivialCharacter (D.character j) → chV (D.character j) t ≠ 1)
    {P : Polynomial ℂ} (hP : ∀ c ∈ Λ, P.eval c = if c = 1 then 1 else 0)

include heF hfK hSn hΛ hne hP in
private theorem src_fixed (m : (stalkF z).obj FM) :
    pOp (cst z) (opS t i hi z x w hz hw hp ha Sn) P ((stalkF z).map fK m) =
      (stalkF z).map fK m := by
  obtain ⟨y, rfl, hy⟩ := src_form i hi z D e eF heF fK hfK m
  rw [hy, term_fixed t i hi z x w hz hw hp ha D e Sn hSn Λ hΛ hne hP, fixed_retract_apply]

include he hfK hSn hΛ hne hP in
private theorem src_surjective (q : (stalkF z).obj ((Scheme.Modules.pullback i.left).obj En))
    (hq : pOp (cst z) (opS t i hi z x w hz hw hp ha Sn) P q = q) :
    ∃ m, (stalkF z).map fK m = q := by
  obtain ⟨n, rfl⟩ := trE_surjective i z e he q
  rw [term_fixed t i hi z x w hz hw hp ha D e Sn hSn Λ hΛ hne hP] at hq
  refine ⟨(stalkF z).map eF ((stalkF z).map D.fixedProjection n), ?_⟩
  refine (stalk_comp_apply z eF fK _).symm.trans ?_
  rw [hfK]
  exact (stalk_comp_apply z _ _ _).trans hq

end src

end

/-! ### The homology conditions -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.AlgebraicGeometry MonObj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.GlobalPOTVirtualClass
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.EquivariantPerfectObstructionTheoryModels
open MathlibExt.AlgebraicGeometry.EquivariantDerivedObstructionModels
open MathlibExt.AlgebraicGeometry.FixedDerivedObstructionMaps
open MathlibExt.AlgebraicGeometry.DerivedTwoTermObstructionModels
open MathlibExt.AlgebraicGeometry.TorusFixedSchemeModels
open MathlibExt.AlgebraicGeometry.LinearizedLineBundles

attribute [local instance] HasDerivedCategory.standard

private theorem exists_t {n m : ℕ} (χ : Fin n → Character Gm) (χ' : Fin m → Character Gm) :
    ∃ t : ℂˣ, (∀ n : ℤ, n ≠ 0 → t ^ n ≠ 1) ∧
      (∀ j, ¬ IsTrivialCharacter (χ j) → chV (χ j) t ≠ 1) ∧
      ∀ j, ¬ IsTrivialCharacter (χ' j) → chV (χ' j) t ≠ 1 := by
  have key : ∀ (c : Character Gm) (t : ℂˣ),
      evA t ((((chU c)⁻¹ : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) - 1) ≠ 0 →
        chV c t ≠ 1 := by
    intro c t h h1
    refine h ?_
    rw [map_sub, map_one, sub_eq_zero]
    exact h1
  obtain ⟨t, h1, h2⟩ := exists_general
    (I := {j : Fin n // ¬ IsTrivialCharacter (χ j)} ⊕ {j : Fin m // ¬ IsTrivialCharacter (χ' j)})
    (Sum.elim (fun j => (((chU (χ j.1))⁻¹ : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) - 1)
      (fun j => (((chU (χ' j.1))⁻¹ : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) - 1))
    (by rintro (j | j); exacts [chV_ne_one _ j.2, chV_ne_one _ j.2])
  exact ⟨t, h1, fun j hj => key _ _ (h2 (Sum.inl ⟨j, hj⟩)),
    fun j hj => key _ _ (h2 (Sum.inr ⟨j, hj⟩))⟩

variable {X : Over base} [ModObj Gm X] (E : EquivariantPOT X) {S : FixedSchemeModel Gm X}
  (Z : FixedComponent Gm X S) (hi : FixedPoint Gm X (Z.toAmbient Gm X))
  (W : FixedTerms E.terms (Z.toAmbient Gm X) hi)
  (B : FixedBundleData E.terms (Z.toAmbient Gm X) hi W)
  (P : FixedObstructionData E.terms (Z.toAmbient Gm X) hi W B)

/-- The stalk of the source of the fixed theory. -/
private abbrev Kf (z : Z.data.scheme.left) :=
  (SC z).obj (sourceComplex (fixedModel E.terms (Z.toAmbient Gm X) hi W B))

/-- The fixed map at a stalk. -/
private abbrev Gfix (ψ : ∀ x : X.left, (SC x).obj (Ec E) ⟶ (SC x).obj (Lc E))
    (z : Z.data.scheme.left) :
    Kf E Z hi W B z ⟶ (SC z).obj P.cotangent.complex :=
  (SC z).map P.source.map ≫ GF E (Z.toAmbient Gm X) P.differential z ψ

private theorem stalk_properties (ψ : ∀ x : X.left, (SC x).obj (Ec E) ⟶ (SC x).obj (Lc E))
    (hψ : ∀ x, stalkQ x E.terms.obstruction.map = DerivedCategory.Q.map (ψ x))
    (hom : ∀ w : (Gm ⊗ X).left, Nonempty (Homotopy (GA E w ψ)
      ((SC w).map E.source.map ≫ GP E w ψ))) (z : Z.data.scheme.left) :
    Mono (HomologicalComplex.homologyMap (Gfix E Z hi W B P ψ z) 0) ∧
    Epi (HomologicalComplex.homologyMap (Gfix E Z hi W B P ψ z) 0) ∧
    Epi (HomologicalComplex.homologyMap (Gfix E Z hi W B P ψ z) (-1)) := by
  classical
  let i := Z.toAmbient Gm X
  obtain ⟨t, ht, hne1, hne0⟩ := exists_t W.negative.character W.degreeZero.character
  let x : X.left := i.left z
  let w : (Gm ⊗ X).left := (sec t X).left x
  have hp : projectionMap X w = x := congr($(secX_left (X := X) t) x)
  have ha : actionMap X w = x := congr($(fix_left t i hi) z)
  -- homology of the obstruction map at the image point
  have hm0 : Mono (HomologicalComplex.homologyMap (ψ x) 0) := by
    refine (mono_stalk_iff x 0 _ (ψ x) (hψ x)).1 ?_
    have := E.terms.obstruction.h0
    infer_instance
  have he0 : Epi (HomologicalComplex.homologyMap (ψ x) 0) := by
    refine (epi_stalk_iff x 0 _ (ψ x) (hψ x)).1 ?_
    have := E.terms.obstruction.h0
    infer_instance
  have he1 : Epi (HomologicalComplex.homologyMap (ψ x) (-1)) := by
    refine (epi_stalk_iff x (-1) _ (ψ x) (hψ x)).1 ?_
    have := E.terms.obstruction.hMinus
    infer_instance
  -- the weight decompositions at the chosen point of the torus
  let e1' : E.terms.obstruction.model.negative ⟶ (Ec E).X (-((1 : ℕ) : ℤ)) :=
    sourceNegativeInclusion E.terms.obstruction.model
  let e0' : E.terms.obstruction.model.degreeZero ⟶ (Ec E).X (-((0 : ℕ) : ℤ)) :=
    sourceZeroInclusion E.terms.obstruction.model
  have he1' : IsIso e1' := isIso_incl1 E.terms.obstruction.model.differential
  have he0' : IsIso e0' := isIso_incl0 E.terms.obstruction.model.differential
  let S1 := opS t i hi z x w rfl rfl hp ha (E.source.map.f (-((1 : ℕ) : ℤ)))
  let S0 := opS t i hi z x w rfl rfl hp ha (E.source.map.f (-((0 : ℕ) : ℤ)))
  let Λ : Finset ℂ := (Finset.univ.image fun j => chV (W.negative.character j) t) ∪
    (Finset.univ.image fun j => chV (W.degreeZero.character j) t)
  have hΛ1 : ∀ j, chV (W.negative.character j) t ∈ Λ := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hΛ0 : ∀ j, chV (W.degreeZero.character j) t ∈ Λ := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨Pp, R, hPp, hR⟩ := exists_projector Λ
  have hD1 : Diag (cst z) S1 Λ := term_diag t i hi z x w rfl rfl hp ha W.negative e1' he1' _
    E.source.negative Λ hΛ1
  have hD0 : Diag (cst z) S0 Λ := term_diag t i hi z x w rfl rfl hp ha W.degreeZero e0' he0' _
    E.source.zero Λ hΛ0
  have hcomm : ∀ m, dK (Kz E i z) (S1 m) = S0 (dK (Kz E i z) m) := fun m =>
    (opT_nat _ _ _ (secX_left t) i.left z x w rfl rfl hp ha (fix_left t i hi)
      (E.source.map.f (-((1 : ℕ) : ℤ))) (E.source.map.f (-((0 : ℕ) : ℤ))) ((Ec E).d _ _)
      (E.source.map.comm _ _).symm m).symm
  -- the local algebra
  let ikA : Algebra Γ(base, ⊤) (X.left.presheaf.stalk x) :=
    ((X.left.presheaf.germ ⊤ x trivial).hom.comp X.hom.appTop.hom).toAlgebra
  let iAB : Algebra (X.left.presheaf.stalk x) (Z.data.scheme.left.presheaf.stalk z) :=
    (lmap i.left z x rfl).toAlgebra
  let ikB : Algebra Γ(base, ⊤) (Z.data.scheme.left.presheaf.stalk z) :=
    ((lmap i.left z x rfl).comp (algebraMap Γ(base, ⊤) (X.left.presheaf.stalk x))).toAlgebra
  have iT : IsScalarTower Γ(base, ⊤) (X.left.presheaf.stalk x)
      (Z.data.scheme.left.presheaf.stalk z) := IsScalarTower.of_algebraMap_eq' rfl
  have hτx : (tau t X).left x = x := ha
  obtain ⟨c1, c2, c3⟩ := fix_at E t x w rfl hp ha i P.differential z rfl (fun _ => rfl)
    (fun _ => rfl) (fix_left t i hi) (fun u hu h => by
      refine KBstalk i hi (HU_component S Z) t ht (tau t X) (fun R _ _ y => act_tau t y)
        (fixed_tau t i hi) z x rfl hτx u hu ?_
      have h1 : lmap (tau t X).left x x hτx u = tauA t x w rfl ha u :=
        (lmap_comp (sec t X).left (actionMap X) x w x rfl ha hτx u).symm
      rw [h1]
      exact h) ψ (hom w).some hm0 he0 he1
    S1 (pOp (cst z) S1 R) (pOp (cst z) S1 Pp) S0 (pOp (cst z) S0 R) (pOp (cst z) S0 Pp)
    (fun e => opT_pl _ _ _ (secX_left t) i.left z x w rfl rfl hp ha (fix_left t i hi) _ e)
    (fun e => opT_pl _ _ _ (secX_left t) i.left z x w rfl rfl hp ha (fix_left t i hi) _ e)
    (pOp_comm (cst z) S1 S0 (dK (Kz E i z)) hcomm Pp)
    (pOp_comm (cst z) S1 S0 (dK (Kz E i z)) hcomm R)
    (diag_idem hD1 hPp) (diag_idem hD0 hPp) (diag_fix hD0 hPp) (diag_move hD1 hPp hR)
    (diag_move hD0 hPp hR)
  -- the source of the fixed theory is the fixed part of the restricted source
  let fM := fixedModel E.terms i hi W B
  let eF1 : W.negative.fixed ⟶ (sourceComplex fM).X (-((1 : ℕ) : ℤ)) := sourceNegativeInclusion fM
  let eF0 : W.degreeZero.fixed ⟶ (sourceComplex fM).X (-((0 : ℕ) : ℤ)) := sourceZeroInclusion fM
  have heF1 : IsIso eF1 := isIso_incl1 fM.differential
  have heF0 : IsIso eF0 := isIso_incl0 fM.differential
  let s1 : Kn (Kf E Z hi W B z) 1 →ₗ[Z.data.scheme.left.presheaf.stalk z] Kn (Kz E i z) 1 :=
    ((stalkF z).map (P.source.map.f (-((1 : ℕ) : ℤ)))).hom
  let s0 : Kn (Kf E Z hi W B z) 0 →ₗ[Z.data.scheme.left.presheaf.stalk z] Kn (Kz E i z) 0 :=
    ((stalkF z).map (P.source.map.f (-((0 : ℕ) : ℤ)))).hom
  have hsd : ∀ m, dK (Kz E i z) (s1 m) = s0 (dK (Kf E Z hi W B z) m) := fun m =>
    congr($(((SC z).map P.source.map).comm (-((1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ))) m)
  have hinj0 : ∀ m, s0 m = 0 → m = 0 := src_injective i hi z W.degreeZero e0' he0' eF0 heF0 _
    P.source.zero
  have hfix1 : ∀ m, pOp (cst z) S1 Pp (s1 m) = s1 m := src_fixed t i hi z x w rfl rfl hp ha
    W.negative e1' _ E.source.negative eF1 heF1 _ P.source.negative Λ hΛ1 hne1 hPp
  have hfix0 : ∀ m, pOp (cst z) S0 Pp (s0 m) = s0 m := src_fixed t i hi z x w rfl rfl hp ha
    W.degreeZero e0' _ E.source.zero eF0 heF0 _ P.source.zero Λ hΛ0 hne0 hPp
  have hsur1 : ∀ q, pOp (cst z) S1 Pp q = q → ∃ m, s1 m = q := src_surjective t i hi z x w rfl
    rfl hp ha W.negative e1' he1' _ E.source.negative eF1 _ P.source.negative Λ hΛ1 hne1 hPp
  have hsur0 : ∀ q, pOp (cst z) S0 Pp q = q → ∃ m, s0 m = q := src_surjective t i hi z x w rfl
    rfl hp ha W.degreeZero e0' he0' _ E.source.zero eF0 _ P.source.zero Λ hΛ0 hne0 hPp
  have hK : IsZero ((Kf E Z hi W B z).X 1) :=
    (stalkF z).map_isZero (CochainComplex.isZero_of_isStrictlyLE _ 0 1 one_pos)
  have hk0 : ∀ m, k0 hK (Gfix E Z hi W B P ψ z) m =
      k0 (isZero_pull E i.left z) (GF E i P.differential z ψ) (s0 m) := fun m => rfl
  have hk1 : ∀ m, k1 (Gfix E Z hi W B P ψ z) m = k1 (GF E i P.differential z ψ) (s1 m) :=
    fun m => rfl
  refine ⟨mono0_of hK _ fun p l hl => ?_, epi0_of hK _ fun l => ?_, epi1_of _ fun l hl => ?_⟩
  · rw [hk0] at hl
    obtain ⟨e, he, hde⟩ := c2 _ (hfix0 p) l hl
    obtain ⟨m, rfl⟩ := hsur1 e he
    refine ⟨m, ?_⟩
    rw [hsd] at hde
    have h1 : s0 (dK (Kf E Z hi W B z) m - p) = 0 := by rw [map_sub, hde, sub_self]
    exact sub_eq_zero.1 (hinj0 _ h1)
  · obtain ⟨q, hq, l', hl'⟩ := c3 l
    obtain ⟨m, rfl⟩ := hsur0 q hq
    exact ⟨m, l', hl'⟩
  · obtain ⟨q, hq, hdq, l', hl'⟩ := c1 l hl
    obtain ⟨m, rfl⟩ := hsur1 q hq
    refine ⟨m, ?_, l', hl'⟩
    rw [hsd] at hdq
    exact hinj0 _ hdq

/-- The homology conditions for the fixed obstruction map. -/
private theorem pot_properties : FixedPOTProperties E.terms (Z.toAmbient Gm X) hi W P := by
  obtain ⟨ψ, hψ, hom, hP⟩ := exists_stalk_data E
  have hG : ∀ z : Z.data.scheme.left, stalkQ z P.map =
      DerivedCategory.Q.map (Gfix E Z hi W B P ψ z) := fun z => hP _ _ hi W B P z
  constructor
  · refine isIso_of_stalk _ fun z => ?_
    obtain ⟨h1, h2, -⟩ := stalk_properties E Z hi W B P ψ hψ hom z
    have h3 := (mono_stalk_iff z 0 _ _ (hG z)).2 h1
    have h4 := (epi_stalk_iff z 0 _ _ (hG z)).2 h2
    exact isIso_of_mono_of_epi _
  · refine epi_of_stalk _ fun z => ?_
    obtain ⟨-, -, h3⟩ := stalk_properties E Z hi W B P ψ hψ hom z
    exact (epi_stalk_iff z (-1) _ _ (hG z)).2 h3

end

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry
open IntegralChowChernModels AlgebraicWeightBundleModels TorusFixedSchemeModels
open DerivedTwoTermObstructionModels FixedDerivedObstructionMaps
open EquivariantPerfectObstructionTheoryModels VirtualLocalizationModels

/-- The fixed homology and amplitude claims concern the already computed induced phi. -/
public theorem induced_fixed_pot_properties (X : SchemeData) [ModObj Gm X.scheme]
    (E : EquivariantPOT X.scheme) (_ambient : EquivariantSmoothEmbedding X.scheme)
    (S : FixedSchemeModel Gm X.scheme)
    (Z : FixedComponent Gm X.scheme S)
    (W : FixedTerms E.terms (Z.toAmbient Gm X.scheme) (componentFixed Z))
    (B : FixedBundleData E.terms (Z.toAmbient Gm X.scheme) (componentFixed Z) W)
    (P : FixedObstructionData E.terms (Z.toAmbient Gm X.scheme) (componentFixed Z) W B) :
    FixedTheoryProperties E (Z.toAmbient Gm X.scheme) (componentFixed Z) W B P :=
  ⟨pot_properties E Z (componentFixed Z) W B P, amplitude_model _⟩

end WantedExt.AlgebraicGeometry.VirtualLocalizationSources
