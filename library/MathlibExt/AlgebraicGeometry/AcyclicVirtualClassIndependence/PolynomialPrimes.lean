/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AcyclicVirtualClassIndependence.GenericLength
public import MathlibExt.AlgebraicGeometry.GeometricChow
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Generic lifts along affine-space projections

A prime extended to the polynomial ring gives the greatest scheme point over
the original point. This description makes the lift independent of a chart.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace MathlibExt.AlgebraicGeometry.POTCylinder

variable {X Y Z W : Scheme.{0}} {c : ℕ}

/-- A morphism is a cylinder of rank `c` if its source is isomorphic over its
target to affine `c`-space over the target. -/
@[expose] public def Cylinder (c : ℕ) (p : Y ⟶ X) : Prop :=
  ∃ e : AffineSpace (Fin c) X ≅ Y, e.hom ≫ p = AffineSpace (Fin c) X ↘ X

variable {p : Y ⟶ X} {q : W ⟶ Z}

/-- Pulling back a cylinder of rank `c` gives a cylinder of the same rank. -/
public theorem Cylinder.baseChange (h : Cylinder c p) {i : Z ⟶ X} {j : W ⟶ Y}
    (sq : IsPullback j q p i) : Cylinder c q := by
  obtain ⟨e, he⟩ := h
  have sq' : IsPullback (AffineSpace.map (Fin c) i ≫ e.hom) (AffineSpace (Fin c) Z ↘ Z) p i := by
    apply (AffineSpace.isPullback_map (n := Fin c) i).of_iso (Iso.refl _) e (Iso.refl _)
      (Iso.refl _) <;> simp [he]
  exact ⟨sq'.isoIsPullback _ _ sq, sq'.isoIsPullback_hom_snd _ _ sq⟩

/-- A cylinder of finite rank is flat. -/
public theorem Cylinder.flat (h : Cylinder c p) : Flat p := by
  obtain ⟨e, he⟩ := h
  have eq : p = e.inv ≫ (AffineSpace (Fin c) X ↘ X) := by
    rw [← he, e.inv_hom_id_assoc]
  rw [eq]
  infer_instance

/-- The source of a cylinder over an integral scheme is integral by
`AlgebraicGeometry.IsIntegral.of_isIso` applied to the affine-space chart. -/
public theorem Cylinder.integral (h : Cylinder c p) [IsIntegral X] : IsIntegral Y := by
  obtain ⟨e, _⟩ := h
  exact IsIntegral.of_isIso e.hom

private theorem height_iso (e : X ≅ Y) (x : X) : Order.height (e.hom x) = Order.height x := by
  let f : X ≃o Y :=
    { e.hom.homeomorph.toEquiv with
      map_rel_iff' := fun {a b} => e.hom.isEmbedding.isInducing.specializes_iff }
  exact Order.height_orderIso f x

private theorem spec_height (R : CommRingCat.{0}) (x : Spec R) :
    (Order.height x : WithBot ℕ∞) = ringKrullDim (R ⧸ x.asIdeal) := by
  rw [← Order.height_orderIso (specOrderIsoPrimeSpectrum R), specOrderIsoPrimeSpectrum_apply,
    Order.height_toDual (α := PrimeSpectrum R) x,
    Order.coheight_eq_krullDim_Ici (α := PrimeSpectrum R) x, ringKrullDim,
    Order.krullDim_eq_of_orderIso x.asIdeal.primeSpectrumQuotientOrderIsoZeroLocus]
  rfl

private theorem height_extend (c : ℕ) (R : CommRingCat.{0}) [IsNoetherianRing R] (x : Spec R) :
    Order.height (extend c R x) = Order.height x + c := by
  rw [← WithBot.coe_inj, WithBot.coe_add, WithBot.coe_natCast, spec_height, spec_height]
  let e := MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin c) x.asIdeal
  exact e.toRingEquiv.ringKrullDim.symm.trans (by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_fin])

private theorem le_extend (c : ℕ) (R : CommRingCat.{0}) (x : Spec R)
    (y : Spec (.of (MvPolynomial (Fin c) R))) : y ≤ extend c R x ↔ projection c R y ≤ x := by
  rw [AffineSpace.spec_le_iff, AffineSpace.spec_le_iff]
  exact Ideal.map_le_iff_le_comap (f := MvPolynomial.C)

/-- Over an affine Noetherian base, each point `x` has a lift whose specializations
are exactly the points projecting to specializations of `x`. At this lift, height
increases by the rank of the cylinder and stalk length is unchanged. -/
public theorem Cylinder.lifts (h : Cylinder c p) [IsAffine X] [IsNoetherian X] :
    ∃ t : X → Y, ∀ x, p (t x) = x ∧ (∀ y, y ≤ t x ↔ p y ≤ x) ∧
      Order.height (t x) = Order.height x + c ∧ weight Y (t x) = weight X x := by
  obtain ⟨e, he⟩ := h
  let R := Γ(X, ⊤)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian
    (X := X) ⟨⊤, isAffineOpen_top X⟩
  let i := X.isoSpec.symm
  let j := (AffineSpace.isoOfIsAffine (Fin c) X).symm ≪≫ e
  have comm : j.hom ≫ p = projection c R ≫ i.hom := by
    rw [show j.hom = (AffineSpace.isoOfIsAffine (Fin c) X).inv ≫ e.hom from rfl,
      Category.assoc, he, AffineSpace.isoOfIsAffine_inv_over]
    rfl
  have ep (y) : p (j.hom y) = i.hom (projection c R y) := by
    rw [← Scheme.Hom.comp_apply, comm, Scheme.Hom.comp_apply]
  refine ⟨fun x => j.hom (extend c R (i.inv x)), fun x => ?_⟩
  obtain ⟨x, rfl⟩ := i.hom.homeomorph.surjective x
  change p (j.hom (extend c R (i.inv (i.hom x)))) = i.hom x ∧ _
  have ei : i.inv (i.hom x) = x := by rw [← Scheme.Hom.comp_apply, i.hom_inv_id]; rfl
  simp only [Scheme.Hom.homeomorph_apply, ei]
  refine ⟨by rw [ep, projection_extend], fun y => ?_, ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := j.hom.homeomorph.surjective y
    rw [Scheme.Hom.homeomorph_apply, ep]
    exact (j.hom.isEmbedding.isInducing.specializes_iff.trans (le_extend c R x y)).trans
      i.hom.isEmbedding.isInducing.specializes_iff.symm
  · rw [height_iso, height_iso, height_extend]
  · rw [weight_iso, weight_iso, weight_extend]

/-- For a cylinder with integral source and integral affine Noetherian base, the
generic point of the source has height equal to that of the generic point of the
base plus the rank. -/
public theorem Cylinder.generic_height (h : Cylinder c p) [IsAffine X] [IsNoetherian X]
    [IsIntegral X] [IsIntegral Y] :
    Order.height (genericPoint Y) = Order.height (genericPoint X) + c := by
  obtain ⟨t, ht⟩ := h.lifts
  have e : genericPoint Y = t (genericPoint X) := by
    apply Inseparable.eq
    exact (genericPoint_specializes _).antisymm
      (Scheme.le_iff_specializes.mp (((ht _).2.1 _).mpr
        (Scheme.le_iff_specializes.mpr (genericPoint_specializes _))))
  rw [e]
  exact (ht _).2.2.1

end MathlibExt.AlgebraicGeometry.POTCylinder
