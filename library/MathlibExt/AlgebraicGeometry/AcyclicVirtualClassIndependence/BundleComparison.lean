/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AcyclicVirtualClassIndependence.CylinderCycles
public import MathlibExt.AlgebraicGeometry.AcyclicVirtualClassIndependence.CylinderIdeal

/-!
# Comparing the bundle pullbacks and cone pushes

The polynomial chart gives a Cartesian square for the two cones. The same
projection is Cartesian on the inverse images of every point closure. This
identifies the two transforms with a single map on Chow groups.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AffineConeAtlas
open MathlibExt.AlgebraicGeometry.GeometricChow
open MathlibExt.AlgebraicGeometry.GeometricChowOperators
open MathlibExt.AlgebraicGeometry.POTVirtualPullback

namespace MathlibExt.AlgebraicGeometry.POTCylinder

variable {c d z z' r s : ℕ}

section Charts

variable {B R A : Type} [CommRing B] [CommRing R] [CommRing A]

private theorem polynomial_square (f : R →+* A) (c : ℕ) :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin c) f)))
      (projection c (.of A)) (projection c (.of R)) (Spec.map (CommRingCat.ofHom f)) := by
  let g := Spec.map (CommRingCat.ofHom f)
  have sq := AffineSpace.isPullback_map (n := Fin c) g
  refine sq.of_iso (AffineSpace.SpecIso (Fin c) (.of A)) (AffineSpace.SpecIso (Fin c) (.of R))
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [g, AffineSpace.map_SpecMap]
  · rw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq, AffineSpace.SpecIso_inv_over]
    rfl
  · rw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq, AffineSpace.SpecIso_inv_over]
    rfl
  · simp [g]

private def chartIso (e : A ≃+* MvPolynomial (Fin c) R) :
    Spec (.of (MvPolynomial (Fin c) R)) ≅ Spec (.of A) :=
  Scheme.Spec.mapIso e.toCommRingCatIso.op

private theorem quotient_chart (I : Ideal R) (J : Ideal A) (e : A ≃+* MvPolynomial (Fin c) R)
    (h : I.map MvPolynomial.C = J.map e.toRingHom) :
    ∃ u : (A ⧸ J) ≃+* MvPolynomial (Fin c) (R ⧸ I), ∀ x,
      u (Ideal.Quotient.mk J x) = (MvPolynomial.map (Ideal.Quotient.mk I)) (e x) := by
  let a := Ideal.quotientEquiv J (I.map MvPolynomial.C) e h
  let b := MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin c) I
  refine ⟨a.trans b.symm.toRingEquiv, fun x => ?_⟩
  rw [RingEquiv.trans_apply, show a (Ideal.Quotient.mk J x) = _ from
    Ideal.quotientEquiv_mk J _ e h x, MvPolynomial.map_eq_eval₂Hom_C_comp]
  rfl

private theorem chart [Algebra B R] [Algebra B A] (I : Ideal R) (J : Ideal A)
    (e : A ≃ₐ[B] MvPolynomial (Fin c) R)
    (h : I.map MvPolynomial.C = J.map e.toRingEquiv.toRingHom) :
    ∃ p : Spec (.of A) ⟶ Spec (.of R), Cylinder c p ∧
      p ≫ Spec.map (CommRingCat.ofHom (algebraMap B R)) =
        Spec.map (CommRingCat.ofHom (algebraMap B A)) ∧
      ∃ q : Spec (.of (A ⧸ J)) ⟶ Spec (.of (R ⧸ I)),
        IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) q p
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  obtain ⟨u, hu⟩ := quotient_chart I J e.toRingEquiv h
  let a := chartIso e.toRingEquiv
  let b := chartIso u
  let p := a.inv ≫ projection c (.of R)
  let q := b.inv ≫ projection c (.of (R ⧸ I))
  refine ⟨p, ⟨AffineSpace.SpecIso (Fin c) (.of R) ≪≫ a, ?_⟩, ?_, q, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, show a.hom ≫ p = _ from a.hom_inv_id_assoc _]
    symm
    rw [← Iso.inv_comp_eq, AffineSpace.SpecIso_inv_over]
    rfl
  · apply (cancel_epi a.hom).mp
    rw [← Category.assoc, show a.hom ≫ p = _ from a.hom_inv_id_assoc _]
    change Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ _ =
      Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (e.commutes x).symm
  · refine (polynomial_square (Ideal.Quotient.mk I) c).of_iso b a (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · change _ ≫ Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) =
        Spec.map (CommRingCat.ofHom u.toRingHom) ≫ _
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun x => (hu x).symm)
    · simp [q]
    · simp [p]
    · simp

end Charts

section Compare

variable {X Y Z U V : ComplexScheme} [IsNoetherian X.left] [IsNoetherian Y.left]
  [IsNoetherian Z.left] [IsNoetherian U.left] [IsNoetherian V.left]
  {f : Y ⟶ X} {g : Z ⟶ X} {i : U ⟶ Y} {j : V ⟶ Z}

/-- For a morphism of Noetherian complex schemes with the given Chow pullback
equivalence of relative dimension `r`, its pullback from natural degree `d` to
`z = d + r`. -/
@[expose] public def pullAt (D : ChowPullbackEquivalence X Y f r) (e : d + r = z) :
    ChowGroup X d →ₗ[ℚ] ChowGroup Y z :=
  chowCast Y e ∘ₗ chowPullbackNat X Y f r D.descent d

/-- The image of the dimension-`z` fundamental class under the residue-weighted
push for a morphism of complex schemes with Noetherian source and the given
cycle descent. -/
@[expose] public def pushed (J : ClosedCycleDescent Y i) (z : ℕ) :
    ChowGroup Y z := closedChowPush Y i J z ((rationalEquivalences U z).mkQ
      (fundamentalCycleOfDimension U.left z))

omit [_root_.AlgebraicGeometry.IsNoetherian X.left] [_root_.AlgebraicGeometry.IsNoetherian Y.left]
  [_root_.AlgebraicGeometry.IsNoetherian Z.left] in
private theorem point_square (p : Z ⟶ Y) (h : p.left ≫ f.left = g.left) (x : X.left) :
    ∃ q : pointFiber g.left x ⟶ pointFiber f.left x,
      IsPullback (fiberInclusion g.left x) q p.left (fiberInclusion f.left x) := by
  let t := pointInclusion X.left x
  let q := pullback.lift (pullback.fst g.left t ≫ p.left) (pullback.snd g.left t)
    (show _ ≫ f.left = _ ≫ t by rw [Category.assoc, h, pullback.condition])
  refine ⟨q, IsPullback.flip ?_⟩
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f.left t).flip
  rw [pullback.lift_snd, h]
  exact (IsPullback.of_hasPullback g.left t).flip

private theorem pull_sum (D : ChowPullbackEquivalence X Y f r) (e : d + r = z)
    (v : CycleGroup X.left d) :
    pullAt D e ((rationalEquivalences X d).mkQ v) =
      ∑ x ∈ (cycleFinsupp X.left v.val).support, v.val x • (rationalEquivalences Y z).mkQ
        (dimensionProjection Y.left z
          (relabel (fiberInclusion f.left x) (fundamentalCycle (pointFiber f.left x)))) := by
  subst z
  change (rationalEquivalences Y (d + r)).mkQ (flatCyclePullback f.left d r v) = _
  rw [flatCyclePullback, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, basisPullback, closed_map]
  rfl

private theorem compare [IsAffine Y.left] [IsClosedImmersion i.left] [IsClosedImmersion j.left]
    (D : ChowPullbackEquivalence X Y f r) (E : ChowPullbackEquivalence X Z g s)
    (J : ClosedCycleDescent Y i) (K : ClosedCycleDescent Z j)
    (p : Z ⟶ Y) (hp : Cylinder c p.left) (h : p.left ≫ f.left = g.left)
    (q : V.left ⟶ U.left) (sq : IsPullback j.left q p.left i.left)
    (e : d + r = z) (e' : d + s = z') (hz : z + c = z') (v : ChowGroup X d)
    (hv : pullAt D e v = pushed J z) : pullAt E e' v = pushed K z' := by
  cases hz
  obtain ⟨T, hT⟩ := chow_extension p hp z
  have hpull : T (pullAt D e v) = pullAt E e' v := by
    obtain ⟨w, rfl⟩ := (rationalEquivalences X d).mkQ_surjective v
    rw [pull_sum, pull_sum, map_sum]
    apply Finset.sum_congr rfl
    intro x _
    obtain ⟨k, hk⟩ := point_square p h x
    rw [map_smul, hT _ _ k hk]
  rw [← hpull, hv]
  change T ((rationalEquivalences Y z).mkQ
      (closedCyclePush Y i z (fundamentalCycleOfDimension U.left z))) =
    (rationalEquivalences Z (z + c)).mkQ
      (closedCyclePush Z j (z + c) (fundamentalCycleOfDimension V.left (z + c)))
  rw [closed_fundamental, closed_fundamental]
  exact hT _ _ q sq

end Compare

variable {B : Type} [CommRing B] [Algebra ℂ B] [IsNoetherianRing B]
  {P : Algebra.Extension.{0} ℂ B} {F G : ConePresentation P}
  {μ : (Fin c → B) →ₗ[B] P.Cotangent}

/-- For an acyclic stabilization of cone presentations over a Noetherian complex
algebra with finite polynomial presentation, take the two given Chow pullback equivalences
and cone push descents. In a natural degree `d` equal to both virtual dimensions,
any class pulling back to the old pushed cone class pulls back to the new one. -/
public theorem bundle_comparison
    (poly : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
    (a : AcyclicStabilization F G c μ)
    (DF : ChowPullbackEquivalence (baseScheme (B := B)) (bundleScheme F)
      (bundleMap F) F.negativeRank)
    (DG : ChowPullbackEquivalence (baseScheme (B := B)) (bundleScheme G)
      (bundleMap G) G.negativeRank)
    (JF : ClosedCycleDescent (bundleScheme F) (coneMap F))
    (JG : ClosedCycleDescent (bundleScheme G) (coneMap G))
    (e : d + F.negativeRank = F.zeroRank) (e' : d + G.negativeRank = G.zeroRank)
    (v : ChowGroup (baseScheme (B := B)) d) (hv : pullAt DF e v = pushed JF F.zeroRank) :
    pullAt DG e' v = pushed JG G.zeroRank := by
  obtain ⟨b, hb⟩ := cone_chart poly a
  obtain ⟨p, hp, h, q, sq⟩ := chart (coneIdeal F) (coneIdeal G) b hb
  let f : bundleScheme G ⟶ bundleScheme F := Over.homMk p (by
    let b₀ := (baseScheme (B := B)).hom
    let g₀ := Spec.map (CommRingCat.ofHom (algebraMap B (bundleRing F)))
    exact (Category.assoc p g₀ b₀).symm.trans (congrArg (· ≫ b₀) h))
  have : IsAffine (bundleScheme F).left := inferInstanceAs (IsAffine (Spec (.of (bundleRing F))))
  exact compare DF DG JF JG f hp h q sq e e' a.zeroRank.symm v hv

end MathlibExt.AlgebraicGeometry.POTCylinder
