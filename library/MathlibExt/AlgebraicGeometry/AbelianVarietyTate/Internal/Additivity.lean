/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Smooth.Localization
public import MathlibExt.AlgebraicGeometry.Curve.Internal.PointedCurve
public import MathlibExt.AlgebraicGeometry.GaloisSchemeOperatorMultiplication
public import MathlibExt.AlgebraicGeometry.GeometricallyIntegral
public import MathlibExt.AlgebraicGeometry.Internal.ContCocycle.CurveFamily
public import MathlibExt.AlgebraicGeometry.Internal.ContCocycle.Extension
public import MathlibExt.AlgebraicGeometry.Internal.ProEtaleHOne
public import MathlibExt.AlgebraicGeometry.SmoothComponents
public import MathlibExt.AlgebraicGeometry.SmoothReduced

/-!
# The first cohomology of an abelian variety modulo `n`

Let `B` be an abelian variety over a separably closed field in which `n` is invertible. Every
cocycle with values in `ℤ/n` for a weakly étale, surjective and quasi-compact morphism to `B`
becomes a coboundary after pullback along multiplication by `n` on `B`
(`trivialOn_multiplication`).
-/

universe u

section Rigidity

open CategoryTheory CategoryTheory.Limits IntermediateField
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicCurve AlgebraicCurve.CurveModel

namespace AlgebraicGeometry.ProEtaleHOne

variable {n : ℕ} [NeZero n] {K : Type u} [Field K] {ζ : K}

-- The local rings of a smooth scheme over a field are integrally closed.
private lemma isIntegrallyClosed_stalk_of_smooth {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [Smooth f]
    (x : X) : IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU : IsAffineOpen U := hU
  have hsm := f.smooth_appLE (isAffineOpen_top (Spec (.of K))) hU le_top
  let e := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsDomain Γ(Spec (.of K), ⊤) := e.symm.injective.isDomain e.symm.toRingHom
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) := IsIntegrallyClosed.of_equiv e
  let _ := (f.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.Smooth Γ(Spec (.of K), ⊤) Γ(X, U) := hsm
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  open Algebra.Smooth in
  exact (isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
    Γ(Spec (.of K), ⊤) Γ(X, U) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal (X.presheaf.stalk x)).2

-- Let `K` be a field containing a primitive `n`-th root of unity, with `n` invertible in `K`, and
-- `X` a quasi-compact, separated, normal and integral scheme over `K`. A class of the first
-- pro-étale cohomology of `X` with coefficients in `ℤ/n` that vanishes at the generic point
-- vanishes.
private theorem eq_zero_of_genericPoint (hn : (n : K) ≠ 0) (hζ : IsPrimitiveRoot ζ n)
    {X : Scheme.{u}} [IsIntegral X] [CompactSpace X] [X.IsSeparated]
    [∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)] (t : X ⟶ Spec (.of K)) (x : ProEtaleHOne n X)
    (h : res (X.fromSpecStalk (genericPoint X)) x = 0) : x = 0 := by
  obtain ⟨W, p, _, _, _, _, c, hc⟩ := exists_contCocycle x
  have := IsAffineHom.of_comp p (terminal.from _)
  rw [← res_id x, hc]
  exact c.isCoboundary_iff_trivialOn_id.1
    (ContCocycle.isCoboundary_of_trivialOn_genericPoint t hn hζ ((hc _).1 h))

-- Let `F` be an extension of a field containing a primitive `n`-th root of unity, with `n`
-- invertible, and `X` a quasi-compact and separated scheme over `F` whose only global functions are
-- the elements of `F`. A class of the first pro-étale cohomology of `X` with coefficients in `ℤ/n`
-- that vanishes after an extension of `F` and at a rational point vanishes.
private theorem eq_zero_of_fieldExtension (hn : (n : K) ≠ 0) (hζ : IsPrimitiveRoot ζ n)
    (F F' : Type u) [Field F] [Field F'] [Algebra F F'] (k₀ : Spec (.of F) ⟶ Spec (.of K))
    {X : Scheme.{u}} [CompactSpace X] [X.IsSeparated] (z : X ⟶ Spec (.of F))
    (hz : ∀ r : Γ(X, ⊤), ∃ a : F, constFn z a = r) (z₀ : Spec (.of F) ⟶ X) (hz₀ : z₀ ≫ z = 𝟙 _)
    (x : ProEtaleHOne n X) (h₀ : res z₀ x = 0)
    (h : res (pullback.fst z (Spec.map (CommRingCat.ofHom (algebraMap F F')))) x = 0) : x = 0 := by
  obtain ⟨W, p, _, _, _, _, c, hc⟩ := exists_contCocycle x
  rw [← res_id x, hc]
  exact c.isCoboundary_iff_trivialOn_id.1 (ContCocycle.isCoboundary_of_trivialOn_fieldExtension hn
    hζ F F' k₀ z hz z₀ hz₀ ((hc _).1 h₀) ((hc _).1 h))

-- A class on the product of a pointed curve and the spectrum of a noetherian local ring that
-- vanishes on the closed fibre and along the constant section vanishes.
private theorem eq_zero_of_curveFamily (hn : (n : K) ≠ 0) (hζ : IsPrimitiveRoot ζ n)
    (C : PointedCurve K) {A : Type u} [CommRing A] [Algebra K A]
    [IsNoetherianRing A] [IsLocalRing A] {Z : Scheme.{u}} {zC : Z ⟶ C.scheme}
    {zA : Z ⟶ Spec (.of A)}
    (H : IsPullback zC zA C.toBase (Spec.map (CommRingCat.ofHom (algebraMap K A))))
    (x : ProEtaleHOne n Z)
    (h₀ : ∀ s : Spec (.of A) ⟶ Z, s ≫ zA = 𝟙 _ →
      s ≫ zC = Spec.map (CommRingCat.ofHom (algebraMap K A)) ≫ C.base → res s x = 0)
    (h : res (pullback.fst zA (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A))))) x = 0) : x = 0 := by
  have : IsProper zA := MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace zA
  have : Z.IsSeparated := ⟨by
    rw [← terminal.comp_from zA]
    infer_instance⟩
  obtain ⟨W, p, _, _, _, _, c, hc⟩ := exists_contCocycle x
  have := IsAffineHom.of_comp p (terminal.from _)
  rw [← res_id x, hc]
  refine c.isCoboundary_iff_trivialOn_id.1 (ContCocycle.isCoboundary_of_curveFamily C.t H
    C.point hn hζ (fun s hs hs' ↦ (hc _).1 (h₀ s hs hs')) ((hc _).1 h))

-- The spectrum of the local ring at a rational point, as a scheme over the field, and the rational
-- point in it.
private lemma exists_algebra_stalk {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) (y₀ : Spec (.of K) ⟶ Y)
    (hy₀ : y₀ ≫ g = 𝟙 _) {y : Y} (hy : y₀ (IsLocalRing.closedPoint K) = y) :
    ∃ (_ : Algebra K (Y.presheaf.stalk y)),
      Y.fromSpecStalk y ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K (Y.presheaf.stalk y))) ∧
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (Y.presheaf.stalk y)))) ≫ Y.fromSpecStalk y =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal
          (Y.presheaf.stalk y)))) ≫ Y.fromSpecStalk y ≫ g ≫ y₀ := by
  subst hy
  let : Algebra K (Y.presheaf.stalk (y₀ (IsLocalRing.closedPoint K))) :=
    (Spec.preimage (Y.fromSpecStalk (y₀ (IsLocalRing.closedPoint K)) ≫ g)).hom.toAlgebra
  have h₀ : Y.fromSpecStalk (y₀ (IsLocalRing.closedPoint K)) ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap K (Y.presheaf.stalk
        (y₀ (IsLocalRing.closedPoint K))))) := (Spec.map_preimage _).symm
  refine ⟨inferInstance, h₀, ?_⟩
  obtain ⟨e, he⟩ : ∃ e : Y.presheaf.stalk (y₀ (IsLocalRing.closedPoint K)) ⟶ .of K,
      Spec.map e ≫ Y.fromSpecStalk (y₀ (IsLocalRing.closedPoint K)) = y₀ :=
    ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk y₀⟩
  have he' : e.hom.comp (algebraMap K _) = RingHom.id K := by
    have h1 : Spec.map (CommRingCat.ofHom (e.hom.comp (algebraMap K _))) =
        Spec.map (CommRingCat.ofHom (RingHom.id K)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ← h₀, CommRingCat.ofHom_id, Spec.map_id, ← hy₀]
      conv_rhs => rw [← he]
      rw [Category.assoc]
      rfl
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  have h2 : (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Y.presheaf.stalk
      (y₀ (IsLocalRing.closedPoint K))))).comp ((algebraMap K _).comp e.hom) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Y.presheaf.stalk
        (y₀ (IsLocalRing.closedPoint K)))) := by
    refine RingHom.ext fun a ↦ (Ideal.Quotient.eq.2 ?_)
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    have h3 := hu.map e.hom
    have h4 : e.hom (algebraMap K _ (e.hom a)) = e.hom a := RingHom.congr_fun he' _
    rw [map_sub] at h3
    refine h3.ne_zero ?_
    change e.hom (algebraMap K _ (e.hom a)) - e.hom a = 0
    rw [h4, sub_self]
  have h5 : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal
      (Y.presheaf.stalk (y₀ (IsLocalRing.closedPoint K)))))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal
        (Y.presheaf.stalk (y₀ (IsLocalRing.closedPoint K)))))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K _)) ≫ Spec.map e := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) h2.symm
  refine (congrArg (· ≫ Y.fromSpecStalk (y₀ (IsLocalRing.closedPoint K))) h5).trans ?_
  rw [reassoc_of% h₀]
  simp only [Category.assoc]
  exact congrArg (fun φ ↦ Spec.map _ ≫ Spec.map _ ≫ φ) he

-- Rigidity. Let `K` be a field containing a primitive `n`-th root of unity, with `n` invertible in
-- `K`, `Y` a smooth, separated and quasi-compact scheme over `K` with a rational point `y₀`, and
-- `C` a proper curve with a rational point `c₀` (`PointedCurve`), such that the product of `Y` and
-- `C` is smooth over `K` and integral. A class of the first pro-étale cohomology of this product
-- with coefficients in `ℤ/n` that vanishes on the two axes `Y × c₀` and `y₀ × C` vanishes.
private theorem eq_zero_of_product_curve (hn : (n : K) ≠ 0) (hζ : IsPrimitiveRoot ζ n)
    (C : PointedCurve K) {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) [Smooth g] [IsSeparated g]
    [QuasiCompact g] (y₀ : Spec (.of K) ⟶ Y) (hy₀ : y₀ ≫ g = 𝟙 _)
    {P : Scheme.{u}} [IsIntegral P] {pY : P ⟶ Y} {pC : P ⟶ C.scheme} [Smooth (pY ≫ g)]
    (H : IsPullback pY pC g C.toBase) (x : ProEtaleHOne n P)
    (h₁ : ∀ s : Y ⟶ P, s ≫ pY = 𝟙 _ → s ≫ pC = g ≫ C.base → res s x = 0)
    (h₂ : ∀ s : C.scheme ⟶ P, s ≫ pY = C.toBase ≫ y₀ → s ≫ pC = 𝟙 _ → res s x = 0) : x = 0 := by
  have : IsProper pY := MorphismProperty.of_isPullback (P := @IsProper) H.flip inferInstance
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace pY
  have : Y.IsSeparated := ⟨by
    rw [← terminal.comp_from g]
    infer_instance⟩
  have : P.IsSeparated := ⟨by
    rw [← terminal.comp_from pY]
    infer_instance⟩
  have := isIntegrallyClosed_stalk_of_smooth (pY ≫ g)
  -- the local ring at the point
  obtain ⟨y, hy⟩ : ∃ y, y₀ (IsLocalRing.closedPoint K) = y := ⟨_, rfl⟩
  obtain ⟨_, hA, hA'⟩ := exists_algebra_stalk g y₀ hy₀ hy
  have : IsNoetherianRing (Y.presheaf.stalk y) := by
    have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
    infer_instance
  -- the restriction to the product of the local ring and the curve
  let r : pullback C.toBase (Spec.map (CommRingCat.ofHom (algebraMap K (Y.presheaf.stalk y)))) ⟶
      P :=
    H.lift (pullback.snd _ _ ≫ Y.fromSpecStalk y) (pullback.fst _ _) (by
      rw [Category.assoc, hA, pullback.condition])
  have hr₁ : r ≫ pY = pullback.snd _ _ ≫ Y.fromSpecStalk y := H.lift_fst _ _ _
  have hr₂ : r ≫ pC = pullback.fst _ _ := H.lift_snd _ _ _
  have hx : res r x = 0 := by
    refine eq_zero_of_curveFamily hn hζ C (IsPullback.of_hasPullback _ _) _ (fun s hs hs' ↦ ?_) ?_
    · let σ : Y ⟶ P := H.lift (𝟙 Y) (g ≫ C.base) (by
        rw [Category.id_comp, Category.assoc, C.base_toBase, Category.comp_id])
      have hσ : s ≫ r = Y.fromSpecStalk y ≫ σ := by
        apply H.hom_ext
        · rw [Category.assoc, Category.assoc, hr₁, H.lift_fst, reassoc_of% hs, Category.comp_id]
        · rw [Category.assoc, Category.assoc, hr₂, H.lift_snd, hs', ← hA, Category.assoc]
      rw [res_res, hσ, ← res_res, h₁ σ (H.lift_fst _ _ _) (H.lift_snd _ _ _), map_zero]
    · let τ : C.scheme ⟶ P := H.lift (C.toBase ≫ y₀) (𝟙 _) (by
        rw [Category.assoc, hy₀, Category.id_comp, Category.comp_id])
      have hτ : pullback.fst (pullback.snd C.toBase (Spec.map (CommRingCat.ofHom
          (algebraMap K (Y.presheaf.stalk y))))) (Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))))) ≫ r =
          (pullback.fst _ _ ≫ pullback.fst _ _) ≫ τ := by
        apply H.hom_ext
        · rw [Category.assoc, Category.assoc, hr₁, H.lift_fst, pullback.condition_assoc, hA',
            reassoc_of% hA, Category.assoc, pullback.condition_assoc, pullback.condition_assoc]
        · rw [Category.assoc, Category.assoc, hr₂, H.lift_snd, Category.comp_id]
      rw [res_res, hτ, ← res_res, h₂ τ (H.lift_fst _ _ _) (H.lift_snd _ _ _), map_zero]
  refine eq_zero_of_genericPoint hn hζ (pY ≫ g) x ?_
  -- the generic point factors through the product of the local ring and the curve
  have hspec : pY (genericPoint P) ⤳ y := by
    let σ : Y ⟶ P := H.lift (𝟙 Y) (g ≫ C.base) (by
      rw [Category.id_comp, Category.assoc, C.base_toBase, Category.comp_id])
    have h3 : pY (σ y) = y :=
      congrArg (fun φ : Y ⟶ Y ↦ φ y) (H.lift_fst (𝟙 Y) (g ≫ C.base) _)
    rw [← h3]
    exact ((genericPoint_spec P).specializes trivial).map pY.continuous
  let v : Spec (P.presheaf.stalk (genericPoint P)) ⟶ Spec (Y.presheaf.stalk y) :=
    Spec.map (pY.stalkMap (genericPoint P)) ≫ Spec.map (Y.presheaf.stalkSpecializes hspec)
  have hv : v ≫ Y.fromSpecStalk y = P.fromSpecStalk (genericPoint P) ≫ pY := by
    rw [Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  let w : Spec (P.presheaf.stalk (genericPoint P)) ⟶ pullback C.toBase
      (Spec.map (CommRingCat.ofHom (algebraMap K (Y.presheaf.stalk y)))) :=
    pullback.lift (P.fromSpecStalk (genericPoint P) ≫ pC) v (by
      rw [Category.assoc, ← H.w, ← reassoc_of% hv, hA])
  have hw : w ≫ r = P.fromSpecStalk (genericPoint P) := by
    apply H.hom_ext
    · rw [Category.assoc, hr₁, pullback.lift_snd_assoc, hv]
    · rw [Category.assoc, hr₂, pullback.lift_fst]
  rw [← hw, ← res_res, hx, map_zero]

end AlgebraicGeometry.ProEtaleHOne

end Rigidity

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.Scheme
open MathlibExt.AlgebraicGeometry.AbelianSchemes

namespace AlgebraicGeometry.AbelianVarietyTate

variable {K : Type u} [Field K]

section Integral

-- A scheme that is separated over a separated scheme is separated.
private lemma isSeparated_of_hom {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] :
    X.IsSeparated := ⟨by
  rw [← terminal.comp_from f]
  infer_instance⟩

-- A connected smooth scheme over a field is integral.
private lemma isIntegral_of_smooth_of_connectedSpace {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [Smooth f] [ConnectedSpace X] : IsIntegral X := by
  have : IrreducibleSpace X := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have h := connectedComponent_eq_irreducibleComponent_of_smooth f x
    rw [PreconnectedSpace.connectedComponent_eq_univ] at h
    rw [irreducibleSpace_def, Set.top_eq_univ, h]
    exact isIrreducible_irreducibleComponent
  have : IsReduced X := isReduced_of_smooth_over_field ‹Smooth f›
  exact isIntegral_of_irreducibleSpace_of_isReduced X

variable (B : AbelianScheme (Spec (.of K)))

/-- An abelian variety is quasi-compact: `QuasiCompact.compactSpace_of_compactSpace` for its
structure morphism. -/
instance instCompactSpaceModel : CompactSpace B.model.left :=
  QuasiCompact.compactSpace_of_compactSpace B.model.hom

/-- An abelian variety is separated, as the composite of two separated morphisms. -/
instance instIsSeparatedModel : B.model.left.IsSeparated := ⟨by
  rw [← terminal.comp_from B.model.hom]
  infer_instance⟩

-- An abelian variety is geometrically integral.
private instance instGeometricallyIntegralModel : GeometricallyIntegral B.model.hom := ⟨by
  intro L _ y Z fst snd h
  have : Smooth snd := MorphismProperty.of_isPullback (P := @Smooth) h inferInstance
  have : ConnectedSpace Z := GeometricallyConnected.geometrically_connectedSpace y fst snd h
  exact isIntegral_of_smooth_of_connectedSpace snd⟩

/-- An abelian variety is integral: `GeometricallyIntegral.isIntegral_of_subsingleton` for its
structure morphism. -/
instance instIsIntegralModel : IsIntegral B.model.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton B.model.hom

end Integral

section Defect

variable (B : AbelianScheme (Spec (.of K))) {n : ℕ} (x : ProEtaleHOne n B.model.left)

-- Let `x` be a class of the first pro-étale cohomology of an abelian variety `B` over a field with
-- coefficients in `ℤ/n`. The defect of additivity of `x` at two points `a` and `b` of `B` with
-- values in a scheme `T` is the class `(a * b)^* x - a^* x - b^* x` on `T`, where `a * b` is the
-- product for the group law of `B`.
private noncomputable def defect {T : Over (Spec (.of K))} (a b : T ⟶ B.model) :
    ProEtaleHOne n T.left :=
  ProEtaleHOne.res (a * b).left x - ProEtaleHOne.res a.left x - ProEtaleHOne.res b.left x

private lemma res_defect {T T' : Over (Spec (.of K))} (g : T' ⟶ T) (a b : T ⟶ B.model) :
    ProEtaleHOne.res g.left (defect B x a b) = defect B x (g ≫ a) (g ≫ b) := by
  simp only [defect, map_sub, ProEtaleHOne.res_res, ← Over.comp_left, comp_mul]

variable [NeZero n] [IsSepClosed K] (hn : (n : K) ≠ 0)

include hn

private lemma res_one (T : Over (Spec (.of K))) :
    ProEtaleHOne.res (1 : T ⟶ B.model).left x = 0 := by
  have h : (1 : T ⟶ B.model).left = T.hom ≫ (η[B.model]).left := rfl
  rw [h, ← ProEtaleHOne.res_res,
    ProEtaleHOne.eq_zero_of_isSepClosed K hn (ProEtaleHOne.res (η[B.model]).left x), map_zero]

private lemma defect_one_left {T : Over (Spec (.of K))} (b : T ⟶ B.model) : defect B x 1 b = 0 := by
  rw [defect, _root_.one_mul, res_one B x hn, sub_zero, sub_self]

private lemma defect_one_right {T : Over (Spec (.of K))} (a : T ⟶ B.model) :
    defect B x a 1 = 0 := by
  rw [defect, _root_.mul_one, res_one B x hn, sub_zero, sub_self]

end Defect

-- A smooth integral variety with a rational point and a morphism to `B` that maps the point to
-- zero, along which the class `x` is additive.
private structure AdditiveFamily (B : AbelianScheme (Spec (.of K))) {n : ℕ}
    (x : ProEtaleHOne n B.model.left) where
  -- The variety.
  D : Over (Spec (.of K))
  -- The morphism to the abelian variety.
  b : D ⟶ B.model
  -- The rational point.
  d₀ : 𝟙_ (Over (Spec (.of K))) ⟶ D
  d₀_b : d₀ ≫ b = 1
  smooth : Smooth D.hom
  isIntegral : IsIntegral D.left
  isSeparated : IsSeparated D.hom
  quasiCompact : QuasiCompact D.hom
  defect_eq_zero : ∀ {T : Over (Spec (.of K))} (a : T ⟶ B.model) (d : T ⟶ D),
    defect B x a (d ≫ b) = 0

attribute [local instance] AdditiveFamily.smooth AdditiveFamily.isIntegral
  AdditiveFamily.isSeparated AdditiveFamily.quasiCompact

namespace AdditiveFamily

variable {B : AbelianScheme (Spec (.of K))} {n : ℕ} {x : ProEtaleHOne n B.model.left} [NeZero n]
  [IsAlgClosed K] (hn : (n : K) ≠ 0)

include hn

variable (B x) in
private lemma nonempty : Nonempty (AdditiveFamily B x) := by
  refine ⟨{ D := 𝟙_ _, b := 1, d₀ := 𝟙 _, d₀_b := Category.id_comp _, smooth := ?_,
            isIntegral := ?_, isSeparated := ?_, quasiCompact := ?_,
            defect_eq_zero := fun a d ↦ ?_ }⟩
  · exact inferInstanceAs (Smooth (𝟙 (Spec (.of K))))
  · exact inferInstanceAs (IsIntegral (Spec (.of K)))
  · exact inferInstanceAs (IsSeparated (𝟙 (Spec (.of K))))
  · exact inferInstanceAs (QuasiCompact (𝟙 (Spec (.of K))))
  · rw [comp_one, defect_one_right B x hn]

omit [IsAlgClosed K] [NeZero n] hn in
private lemma eq_lift_left {T U V : Over (Spec (.of K))} (a : T ⟶ U) (b : T ⟶ V)
    (s : T.left ⟶ (U ⊗ V).left) (h₁ : s ≫ pullback.fst U.hom V.hom = a.left)
    (h₂ : s ≫ pullback.snd U.hom V.hom = b.left) : s = (lift a b).left :=
  pullback.hom_ext (h₁.trans (congrArg (fun φ : T ⟶ U ↦ φ.left) (lift_fst a b)).symm)
    (h₂.trans (congrArg (fun φ : T ⟶ V ↦ φ.left) (lift_snd a b)).symm)

-- Adding a curve through zero to a family.
private theorem exists_add_curve (G : AdditiveFamily B x) (C : PointedCurve K)
    (h : C.scheme ⟶ B.model.left) (hh : h ≫ B.model.hom = C.toBase)
    (hb : C.base ≫ h = (η[B.model]).left) :
    ∃ G' : AdditiveFamily B x, (∃ i : G.D.left ⟶ G'.D.left, i ≫ G'.b.left = G.b.left) ∧
      ∃ j : C.scheme ⟶ G'.D.left, j ≫ G'.b.left = h := by
  have : NeZero (n : K) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  let C' : Over (Spec (.of K)) := Over.mk C.toBase
  let h' : C' ⟶ B.model := Over.homMk h hh
  let c₀ : 𝟙_ (Over (Spec (.of K))) ⟶ C' := Over.homMk C.base C.base_toBase
  have hc₀ : c₀ ≫ h' = 1 := by
    ext1
    exact hb.trans (Category.id_comp _).symm
  have : SmoothOfRelativeDimension 1 C'.hom :=
    AlgebraicCurve.CurveModel.smoothOfRelativeDimension_one_gluedToBase K C.t C.transcendental
  have : Smooth C'.hom := SmoothOfRelativeDimension.smooth 1 C'.hom
  have : IsIntegral C'.left := inferInstanceAs (IsIntegral C.scheme)
  have : GeometricallyIntegral C'.hom := .of_isIntegral_of_isAlgClosed _
  have : IsProper C'.hom := inferInstanceAs (IsProper C.toBase)
  have hprod (U V : Over (Spec (.of K))) [Smooth U.hom] [Smooth V.hom] [IsIntegral U.left]
      [IsIntegral V.left] : Smooth (U ⊗ V).hom ∧ IsIntegral (U ⊗ V).left := by
    have : GeometricallyIntegral U.hom := .of_isIntegral_of_isAlgClosed _
    have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian V.hom
    exact ⟨inferInstanceAs (Smooth (pullback.fst U.hom V.hom ≫ U.hom)),
      inferInstanceAs (IsIntegral (pullback U.hom V.hom))⟩
  obtain ⟨_, _⟩ := hprod B.model G.D
  obtain ⟨_, _⟩ := hprod G.D C'
  obtain ⟨_, _⟩ := hprod (B.model ⊗ G.D) C'
  have : IsSeparated (B.model ⊗ G.D).hom :=
    inferInstanceAs (IsSeparated (pullback.fst B.model.hom G.D.hom ≫ B.model.hom))
  have : QuasiCompact (B.model ⊗ G.D).hom :=
    inferInstanceAs (QuasiCompact (pullback.fst B.model.hom G.D.hom ≫ B.model.hom))
  have : IsSeparated (G.D ⊗ C').hom :=
    inferInstanceAs (IsSeparated (pullback.fst G.D.hom C'.hom ≫ G.D.hom))
  have : QuasiCompact (G.D ⊗ C').hom :=
    inferInstanceAs (QuasiCompact (pullback.fst G.D.hom C'.hom ≫ G.D.hom))
  have : IsIntegral (pullback (B.model ⊗ G.D).hom C'.hom) :=
    ‹IsIntegral ((B.model ⊗ G.D) ⊗ C').left›
  have : Smooth (pullback.fst (B.model ⊗ G.D).hom C'.hom ≫ (B.model ⊗ G.D).hom) :=
    ‹Smooth ((B.model ⊗ G.D) ⊗ C').hom›
  -- the universal case
  have key : defect B x (T := (B.model ⊗ G.D) ⊗ C') (fst _ _ ≫ fst _ _)
      ((fst _ _ ≫ snd _ _ ≫ G.b) * (snd _ _ ≫ h')) = 0 := by
    refine ProEtaleHOne.eq_zero_of_product_curve hn hζ C (B.model ⊗ G.D).hom (lift 1 G.d₀).left
      (Over.w _) (pY := pullback.fst (B.model ⊗ G.D).hom C'.hom)
      (pC := pullback.snd (B.model ⊗ G.D).hom C'.hom) (.of_hasPullback _ _) _ ?_ ?_
    · intro s hs₁ hs₂
      let s' : B.model ⊗ G.D ⟶ (B.model ⊗ G.D) ⊗ C' := lift (𝟙 _) (toUnit _ ≫ c₀)
      have hs : s = s'.left := eq_lift_left _ _ s hs₁ hs₂
      have e₁ : s' ≫ fst _ _ ≫ fst _ _ = fst _ _ := by rw [lift_fst_assoc, Category.id_comp]
      have e₂ : s' ≫ fst _ _ ≫ snd _ _ ≫ G.b = snd _ _ ≫ G.b := by
        rw [lift_fst_assoc, Category.id_comp]
      have e₃ : s' ≫ snd _ _ ≫ h' = 1 := by rw [lift_snd_assoc, Category.assoc, hc₀, comp_one]
      rw [hs, res_defect, comp_mul, e₁, e₂, e₃, _root_.mul_one]
      exact G.defect_eq_zero _ _
    · intro s hs₁ hs₂
      let s' : C' ⟶ (B.model ⊗ G.D) ⊗ C' := lift (toUnit _ ≫ lift 1 G.d₀) (𝟙 _)
      have hs : s = s'.left := eq_lift_left (T := C') (U := B.model ⊗ G.D) (V := C')
        (toUnit _ ≫ lift 1 G.d₀) (𝟙 _) s hs₁ hs₂
      have e₁ : s' ≫ fst _ _ ≫ fst _ _ = 1 := by
        rw [lift_fst_assoc, Category.assoc, lift_fst, comp_one]
      rw [hs, res_defect, e₁, defect_one_left B x hn]
  refine ⟨{ D := G.D ⊗ C', b := (fst _ _ ≫ G.b) * (snd _ _ ≫ h'), d₀ := lift G.d₀ c₀, d₀_b := ?_,
            smooth := inferInstance, isIntegral := inferInstance, isSeparated := inferInstance,
            quasiCompact := inferInstance, defect_eq_zero := fun {T} a d ↦ ?_ },
    ⟨(lift (𝟙 _) (toUnit _ ≫ c₀)).left, ?_⟩, ⟨(lift (toUnit _ ≫ G.d₀) (𝟙 C')).left, ?_⟩⟩
  · rw [comp_mul, lift_fst_assoc, lift_snd_assoc, G.d₀_b, hc₀, _root_.mul_one]
  · let t : T ⟶ (B.model ⊗ G.D) ⊗ C' := lift (lift a (d ≫ fst _ _)) (d ≫ snd _ _)
    have h1 : t ≫ fst _ _ ≫ fst _ _ = a := by rw [lift_fst_assoc, lift_fst]
    have h2 : t ≫ ((fst _ _ ≫ snd _ _ ≫ G.b) * (snd _ _ ≫ h')) =
        d ≫ ((fst _ _ ≫ G.b) * (snd _ _ ≫ h')) := by
      rw [comp_mul, comp_mul, lift_fst_assoc, lift_snd_assoc, lift_snd_assoc, Category.assoc,
        Category.assoc]
    have h3 := congrArg (ProEtaleHOne.res t.left) key
    rwa [res_defect, map_zero, h1, h2] at h3
  · rw [← Over.comp_left, comp_mul, lift_fst_assoc, lift_snd_assoc, Category.assoc, hc₀, comp_one,
      _root_.mul_one, Category.id_comp]
  · rw [← Over.comp_left, comp_mul, lift_fst_assoc, lift_snd_assoc, Category.assoc, G.d₀_b,
      comp_one, _root_.one_mul, Category.id_comp]
    rfl

end AdditiveFamily

namespace AdditiveFamily

variable {B : AbelianScheme (Spec (.of K))} {n : ℕ} {x : ProEtaleHOne n B.model.left}

-- The image of the generic point of a family.
private noncomputable def gen (G : AdditiveFamily B x) : B.model.left :=
  G.b.left (genericPoint G.D.left)

private lemma gen_specializes (G : AdditiveFamily B x) (y : G.D.left) : G.gen ⤳ G.b.left y :=
  ((genericPoint_spec G.D.left).specializes trivial).map G.b.left.continuous

private lemma gen_specializes_of_comp (G : AdditiveFamily B x) {Z : Scheme.{u}} (i : Z ⟶ G.D.left)
    {φ : Z ⟶ B.model.left} (hi : i ≫ G.b.left = φ) (z : Z) : G.gen ⤳ φ z := by
  subst hi
  exact G.gen_specializes (i z)

variable (B) in
-- The zero point.
private noncomputable def zeroPt : B.model.left := (η[B.model]).left (IsLocalRing.closedPoint K)

private lemma gen_specializes_zeroPt (G : AdditiveFamily B x) : G.gen ⤳ zeroPt B := by
  refine G.gen_specializes_of_comp (Z := Spec (.of K)) G.d₀.left ?_ _
  refine (congrArg (fun φ : 𝟙_ (Over (Spec (.of K))) ⟶ B.model ↦ φ.left) G.d₀_b).trans ?_
  exact Category.id_comp _

variable (B x) in
-- There is a family whose image is dense.
private theorem exists_gen_eq_genericPoint [NeZero n] [IsAlgClosed K] (hn : (n : K) ≠ 0) :
    ∃ G : AdditiveFamily B x, G.gen = genericPoint B.model.left := by
  classical
  let R := B.model.left.presheaf.stalk (zeroPt B)
  have : IsLocallyNoetherian B.model.left := LocallyOfFiniteType.isLocallyNoetherian B.model.hom
  have : IsNoetherianRing R := inferInstance
  have hpt (G : AdditiveFamily B x) :
      ∃ p : PrimeSpectrum R, B.model.left.fromSpecStalk (zeroPt B) p = G.gen := by
    have h : G.gen ∈ Set.range (B.model.left.fromSpecStalk (zeroPt B)) := by
      rw [Scheme.range_fromSpecStalk]
      exact G.gen_specializes_zeroPt
    exact h
  let P (m : ℕ) : Prop := ∃ (G : AdditiveFamily B x) (p : PrimeSpectrum R),
    B.model.left.fromSpecStalk (zeroPt B) p = G.gen ∧ p.asIdeal.height = m
  have hP : ∃ m, P m := by
    obtain ⟨G⟩ := AdditiveFamily.nonempty B x hn
    obtain ⟨p, hp⟩ := hpt G
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime
      (I := PrimeSpectrum.asIdeal p))
    exact ⟨m, G, p, hp, hm.symm⟩
  obtain ⟨G, p, hp, hpm⟩ := Nat.find_spec hP
  refine ⟨G, ?_⟩
  by_contra hne
  have hη : genericPoint B.model.left ∉ closure {G.gen} := by
    intro h
    exact hne ((specializes_iff_mem_closure.2 h).antisymm
      ((genericPoint_spec B.model.left).specializes trivial)).eq
  obtain ⟨C, h, hh, hb, y, hy⟩ := exists_pointedCurve_hom B.model.hom (η[B.model]).left
    (Over.w (η[B.model])) isClosed_closure hη
    (specializes_iff_mem_closure.1 G.gen_specializes_zeroPt)
  obtain ⟨G', ⟨i, hi⟩, ⟨j, hj⟩⟩ := exists_add_curve hn G C h hh hb
  have h₁ : G'.gen ⤳ G.gen := G'.gen_specializes_of_comp i hi _
  have h₂ : G'.gen ⤳ h y := G'.gen_specializes_of_comp j hj y
  have h₃ : ¬ G.gen ⤳ G'.gen := fun h₃ ↦ hy (specializes_iff_mem_closure.1 (h₃.trans h₂))
  obtain ⟨p', hp'⟩ := hpt G'
  have hemb := (B.model.left.fromSpecStalk (zeroPt B)).isEmbedding.isInducing
  have h₄ : p' ⤳ p := hemb.specializes_iff.1 (by rw [hp, hp']; exact h₁)
  have h₅ : ¬ p ⤳ p' := fun h₅ ↦ h₃ (by
    have := hemb.specializes_iff.2 h₅
    rwa [hp, hp'] at this)
  have h₆ : PrimeSpectrum.asIdeal p' < PrimeSpectrum.asIdeal p :=
    lt_of_le_not_ge ((PrimeSpectrum.le_iff_specializes _ _).2 h₄)
      fun h ↦ h₅ ((PrimeSpectrum.le_iff_specializes _ _).1 h)
  have h₇ := Ideal.height_strict_mono_of_isPrime h₆
  rw [hpm] at h₇
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime
      (I := PrimeSpectrum.asIdeal p'))
  rw [← hm, Nat.cast_lt] at h₇
  exact Nat.find_min hP h₇ ⟨G', p', hp', hm.symm⟩

end AdditiveFamily

section Main

variable (B : AbelianScheme (Spec (.of K))) {n : ℕ} [NeZero n] (x : ProEtaleHOne n B.model.left)

private instance instCompactSpaceModelTensor : CompactSpace (B.model ⊗ B.model).left :=
  QuasiCompact.compactSpace_of_compactSpace (pullback.fst B.model.hom B.model.hom)

private instance instIsSeparatedModelTensor : (B.model ⊗ B.model).left.IsSeparated :=
  isSeparated_of_hom (pullback.fst B.model.hom B.model.hom)

private instance instSmoothModelTensor : Smooth (B.model ⊗ B.model).hom :=
  inferInstanceAs (Smooth (pullback.fst B.model.hom B.model.hom ≫ B.model.hom))

private instance instIsIntegralModelTensor : IsIntegral (B.model ⊗ B.model).left := by
  have : IsLocallyNoetherian B.model.left := LocallyOfFiniteType.isLocallyNoetherian B.model.hom
  exact inferInstanceAs (IsIntegral (pullback B.model.hom B.model.hom))

-- Additivity in the universal case.
private theorem defect_fst_snd_eq_zero [IsAlgClosed K] (hn : (n : K) ≠ 0) :
    defect B x (fst B.model B.model) (snd B.model B.model) = 0 := by
  have : NeZero (n : K) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  obtain ⟨G, hG⟩ := AdditiveFamily.exists_gen_eq_genericPoint B x hn
  -- the function fields
  have hs : G.b.left (genericPoint G.D.left) ⤳ genericPoint B.model.left := specializes_of_eq hG
  let φ : B.model.left.functionField ⟶ G.D.left.functionField :=
    B.model.left.presheaf.stalkSpecializes hs ≫ G.b.left.stalkMap (genericPoint G.D.left)
  have hφ : Spec.map φ ≫ B.model.left.fromSpecStalk (genericPoint B.model.left) =
      G.D.left.fromSpecStalk (genericPoint G.D.left) ≫ G.b.left := by
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  let : Algebra B.model.left.functionField G.D.left.functionField := φ.hom.toAlgebra
  let j : Spec (.of B.model.left.functionField) ⟶ B.model.left :=
    B.model.left.fromSpecStalk (genericPoint B.model.left)
  let κ : Spec (.of B.model.left.functionField) ⟶ Spec (.of K) := j ≫ B.model.hom
  let z : pullback B.model.hom κ ⟶ Spec (.of B.model.left.functionField) := pullback.snd _ _
  let r : pullback B.model.hom κ ⟶ (B.model ⊗ B.model).left :=
    pullback.lift (pullback.fst _ _) (z ≫ j) (by rw [Category.assoc]; exact pullback.condition)
  have hη : (η[B.model]).left ≫ B.model.hom = 𝟙 (Spec (.of K)) := Over.w (η[B.model])
  let z₀ : Spec (.of B.model.left.functionField) ⟶ pullback B.model.hom κ :=
    pullback.lift (κ ≫ (η[B.model]).left) (𝟙 _) (by
      rw [Category.assoc, hη, Category.comp_id, Category.id_comp])
  have hz₀ : z₀ ≫ z = 𝟙 _ := pullback.lift_snd _ _ _
  have hr₁ : r ≫ pullback.fst B.model.hom B.model.hom = pullback.fst B.model.hom κ :=
    pullback.lift_fst _ _ _
  have hr₂ : r ≫ pullback.snd B.model.hom B.model.hom = z ≫ j := pullback.lift_snd _ _ _
  have : (pullback B.model.hom κ).IsSeparated := isSeparated_of_hom z
  have : CompactSpace ↥(pullback B.model.hom κ) := QuasiCompact.compactSpace_of_compactSpace z
  have hZ : ProEtaleHOne.res r (defect B x (fst _ _) (snd _ _)) = 0 := by
    refine ProEtaleHOne.eq_zero_of_fieldExtension hn hζ B.model.left.functionField
      G.D.left.functionField κ z ?_ z₀ hz₀ _ ?_ ?_
    · have : IsIntegral (pullback B.model.hom κ) :=
        GeometricallyIntegral.isIntegral_of_subsingleton z
      have := isIso_appTop_of_isIntegral_of_universallyClosed z z₀ hz₀
      exact fun r ↦ ((ConcreteCategory.isIso_iff_bijective _).1 this).2 r
    · let t : Over.mk κ ⟶ B.model ⊗ B.model := lift 1 (Over.homMk j rfl)
      have ht : z₀ ≫ r = t.left := by
        refine AdditiveFamily.eq_lift_left (T := Over.mk κ) _ _ _ ?_ ?_
        · rw [Category.assoc, hr₁]
          exact pullback.lift_fst _ _ _
        · rw [Category.assoc, hr₂, reassoc_of% hz₀]
          rfl
      rw [ProEtaleHOne.res_res, ht, res_defect, lift_fst, defect_one_left B x hn]
    · let q := pullback.fst z (Spec.map (CommRingCat.ofHom
        (algebraMap B.model.left.functionField G.D.left.functionField)))
      let q' := pullback.snd z (Spec.map (CommRingCat.ofHom
        (algebraMap B.model.left.functionField G.D.left.functionField)))
      have hq : q ≫ z ≫ j = (q' ≫ G.D.left.fromSpecStalk (genericPoint G.D.left)) ≫ G.b.left := by
        rw [Category.assoc, ← hφ]
        exact pullback.condition_assoc _
      let T : Over (Spec (.of K)) := Over.mk (q ≫ z ≫ κ)
      let a : T ⟶ B.model := Over.homMk (q ≫ pullback.fst _ _) (by
        rw [Category.assoc, pullback.condition]
        rfl)
      let d : T ⟶ G.D := Over.homMk (q' ≫ G.D.left.fromSpecStalk (genericPoint G.D.left)) (by
        rw [← Over.w G.b, ← Category.assoc, ← hq, Category.assoc, Category.assoc]
        rfl)
      have ht : q ≫ r = (lift a (d ≫ G.b)).left := by
        refine AdditiveFamily.eq_lift_left (T := T) _ _ _ ?_ ?_
        · rw [Category.assoc, hr₁]
          rfl
        · rw [Category.assoc, hr₂, hq]
          rfl
      rw [ProEtaleHOne.res_res, ht, res_defect, lift_fst, lift_snd, G.defect_eq_zero]
  -- the generic point of the product
  let P := (B.model ⊗ B.model).left
  let p₂ : P ⟶ B.model.left := pullback.snd B.model.hom B.model.hom
  have := ProEtaleHOne.isIntegrallyClosed_stalk_of_smooth (B.model ⊗ B.model).hom
  refine ProEtaleHOne.eq_zero_of_genericPoint hn hζ (B.model ⊗ B.model).hom _ ?_
  have hspec : p₂ (genericPoint P) ⤳ genericPoint B.model.left := by
    obtain ⟨q, hq⟩ := p₂.surjective (genericPoint B.model.left)
    rw [← hq]
    exact ((genericPoint_spec P).specializes trivial).map p₂.continuous
  let v : Spec (P.presheaf.stalk (genericPoint P)) ⟶ Spec (.of B.model.left.functionField) :=
    Spec.map (p₂.stalkMap (genericPoint P)) ≫
      Spec.map (B.model.left.presheaf.stalkSpecializes hspec)
  have hv : v ≫ j = P.fromSpecStalk (genericPoint P) ≫ p₂ :=
    (Category.assoc _ _ _).trans ((congrArg (Spec.map (p₂.stalkMap (genericPoint P)) ≫ ·)
      (Scheme.SpecMap_stalkSpecializes_fromSpecStalk hspec)).trans
      (Scheme.SpecMap_stalkMap_fromSpecStalk _))
  let w : Spec (P.presheaf.stalk (genericPoint P)) ⟶ pullback B.model.hom κ :=
    pullback.lift (P.fromSpecStalk (genericPoint P) ≫ pullback.fst _ _) v (by
      rw [Category.assoc, reassoc_of% hv, pullback.condition])
  have hw : w ≫ r = P.fromSpecStalk (genericPoint P) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hr₁, pullback.lift_fst]
    · rw [Category.assoc, hr₂, pullback.lift_snd_assoc, hv]
  rw [← hw, ← ProEtaleHOne.res_res, hZ, map_zero]

-- Additivity. Let `B` be an abelian variety over an algebraically closed field in which `n` is
-- invertible. The inverse image of a class of the first pro-étale cohomology of `B` with
-- coefficients in `ℤ/n` is additive in the points of `B` with values in a scheme over the field.
private theorem defect_eq_zero [IsAlgClosed K] (hn : (n : K) ≠ 0) {T : Over (Spec (.of K))}
    (a b : T ⟶ B.model) : defect B x a b = 0 := by
  have h := congrArg (ProEtaleHOne.res (lift a b).left) (defect_fst_snd_eq_zero B x hn)
  rwa [res_defect, lift_fst, lift_snd, map_zero] at h

end Main

section Trivial

variable (B : AbelianScheme (Spec (.of K))) {n : ℕ} [NeZero n]
  (x : ProEtaleHOne n B.model.left)

-- The first cohomology with coefficients in `ℤ/n` is killed by `n`.
private lemma nsmul_proEtaleHOne_eq_zero {X : Scheme.{u}} (n : ℕ) (y : ProEtaleHOne n X) :
    n • y = 0 := by
  have h (y : ProEtaleCechClass.H1 (ZMod n) (ULift.{u + 1} (ZMod n)) X) : n • y = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
  exact h y

-- The inverse image of a class under a power of a point.
private lemma res_pow [IsAlgClosed K] (hn : (n : K) ≠ 0) {T : Over (Spec (.of K))} (a : T ⟶ B.model)
    (m : ℕ) : ProEtaleHOne.res (a ^ m).left x = m • ProEtaleHOne.res a.left x := by
  induction m with
  | zero => rw [_root_.pow_zero, res_one B x hn, zero_smul]
  | succ m ih =>
    have h := defect_eq_zero B x hn (a ^ m) a
    rw [defect, sub_sub, sub_eq_zero] at h
    rw [_root_.pow_succ, h, ih, _root_.succ_nsmul]

-- Multiplication by `n` kills the first cohomology with coefficients in `ℤ/n`, over an
-- algebraically closed field.
private lemma res_multiplication_of_isAlgClosed [IsAlgClosed K] (hn : (n : K) ≠ 0) :
    ProEtaleHOne.res (B.multiplication n).left x = 0 := by
  rw [AbelianScheme.multiplication, zpow_natCast, res_pow B x hn, nsmul_proEtaleHOne_eq_zero]

-- Over a separably closed field in which `n` is invertible, multiplication by `n` on an abelian
-- variety kills its first pro-étale cohomology with coefficients in `ℤ/n`.
private theorem res_multiplication [IsSepClosed K] (hn : (n : K) ≠ 0) :
    ProEtaleHOne.res (B.multiplication n).left x = 0 := by
  have : NeZero (n : K) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  let f : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have hη : (η[B.model]).left ≫ B.model.hom = 𝟙 (Spec (.of K)) := Over.w (η[B.model])
  refine ProEtaleHOne.eq_zero_of_fieldExtension hn hζ K (AlgebraicClosure K) (𝟙 _) B.model.hom ?_
    (η[B.model]).left hη _ (ProEtaleHOne.eq_zero_of_isSepClosed K hn _) ?_
  · have := isIso_appTop_of_isIntegral_of_universallyClosed B.model.hom _ hη
    exact fun r ↦ ((ConcreteCategory.isIso_iff_bijective _).1 this).2 r
  · have h : pullback.fst B.model.hom f ≫ (B.multiplication n).left =
        ((B.baseChange f).multiplication n).left ≫ pullback.fst B.model.hom f := by
      rw [AbelianScheme.baseChange_multiplication]
      exact (pullback.lift_fst _ _ _).symm
    have hn' : (n : AlgebraicClosure K) ≠ 0 := by
      rw [← map_natCast (algebraMap K (AlgebraicClosure K))]
      exact fun h ↦ hn ((map_eq_zero _).1 h)
    have h' := res_multiplication_of_isAlgClosed (B.baseChange f)
      (ProEtaleHOne.res (pullback.fst B.model.hom f) x) hn'
    refine (ProEtaleHOne.res_res _ _ x).trans ((congrArg (fun φ ↦ ProEtaleHOne.res φ x) h).trans ?_)
    exact (ProEtaleHOne.res_res _ _ x).symm.trans h'

-- Let `B` be an abelian variety over a separably closed field in which `n` is invertible. Every
-- cocycle with values in `ℤ/n` for a weakly étale, surjective and quasi-compact morphism to `B`
-- becomes a coboundary after pullback along multiplication by `n` on `B`.
theorem trivialOn_multiplication [IsSepClosed K] (n : ℕ) (hn : (n : K) ≠ 0) {W : Scheme.{u}}
    (p : W ⟶ B.model.left) [WeaklyEtale p] [QuasiCompact p] [Surjective p]
    (c : ContCocycle p (ZMod n)) : c.TrivialOn (B.multiplication n).left := by
  have : NeZero n := ⟨fun h ↦ hn (by rw [h, Nat.cast_zero])⟩
  obtain ⟨x, hx⟩ := ProEtaleHOne.exists_of_contCocycle p c
  exact hx _ (res_multiplication B x hn)

end Trivial

end AlgebraicGeometry.AbelianVarietyTate
