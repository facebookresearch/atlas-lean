/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PullbackNaturality
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PullbackPushout
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PushoutBaer
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerGroup
public import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# Base pullback on framed Baer extension classes

For f : S' → S, the actual fibre E×_S S' has kernel M with its native restricted
S'-action. Framed equivalences therefore descend to a map on extension classes.
The actual split and binary Baer quotient maps identify pullback of zero,
negation and Baer addition, making this map additive.

Identity and composition retain the native coefficient restriction comparisons.
Coefficient pushout commutes with this base pullback through the actual universal
comparison map. No flatness or surjectivity of f, or S-algebra structure on E,
is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe v u

namespace CommAlgCat

open FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S S' : CommAlgCat.{u} k}
  {M : ModuleCat.{u} ↥S}

/-- Base pullback on the actual framed extension classes, with native restricted coefficients. -/
def exalcommPullback (f : S' ⟶ S) :
    Exalcomm S M → Exalcomm S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M) :=
  _root_.Quotient.map (fun e => e.basePullback f)
    (fun _ _ h => FramedSquareZeroExtension.Equiv.basePullback f h)

/-- The class map uses the actual compatible-pair representative. -/
@[simp]
theorem exalcommPullback_mk (f : S' ⟶ S) (e : FramedSquareZeroExtension S M) :
    exalcommPullback f (_root_.Quotient.mk' e) = _root_.Quotient.mk' (e.basePullback f) := rfl

end CommAlgCat

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S S' : CommAlgCat.{u} k}
  {M : ModuleCat.{u} ↥S} {M' : ModuleCat.{u} ↥S'}
  {f : S' ⟶ S} {α : M' ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M}

namespace BaseHom

variable {α₁ α₂ : M' ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M}
  {e₁ e₂ : FramedSquareZeroExtension S' M'}
  {e₁' e₂' : FramedSquareZeroExtension S M}

/-- The product of actual base-relative maps restricts to the binary Baer fibres. The two maps
may have different coefficient morphisms. -/
def baerFiberMap (r₁ : BaseHom f α₁ e₁ e₁') (r₂ : BaseHom f α₂ e₂ e₂') :
    ↥(e₁.baerFiber e₂) →ₐ[k] ↥(e₁'.baerFiber e₂') :=
  ((AlgHom.prodMap r₁.hom.hom r₂.hom.hom).comp (e₁.baerFiber e₂).val).codRestrict
    (e₁'.baerFiber e₂') (fun x => by
      change e₁'.proj.hom (r₁.hom x.val.1) = e₂'.proj.hom (r₂.hom x.val.2)
      rw [r₁.map_proj, r₂.map_proj]
      exact congrArg f.hom x.property)

/-- The common projection of the product map is the specified image of the source projection,
whatever the two coefficient morphisms. -/
theorem baerFiberMap_proj (r₁ : BaseHom f α₁ e₁ e₁') (r₂ : BaseHom f α₂ e₂ e₂')
    (x : ↥(e₁.baerFiber e₂)) :
    e₁'.baerFiberProj e₂' (baerFiberMap r₁ r₂ x) = f.hom (e₁.baerFiberProj e₂ x) :=
  r₁.map_proj x.val.1

/-- Kernel pairs map to the target kernel, because f preserves zero. The two coefficient
morphisms may differ. -/
def baerFiberKernelMap (r₁ : BaseHom f α₁ e₁ e₁') (r₂ : BaseHom f α₂ e₂ e₂')
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    ↥(RingHom.ker (e₁'.baerFiberProj e₂').toRingHom) :=
  ⟨baerFiberMap r₁ r₂ x.val, (baerFiberMap_proj r₁ r₂ x.val).trans
    ((congrArg f.hom x.property).trans f.hom.map_zero)⟩

/-- Each framed kernel coordinate maps through the actual restricted coefficient morphism of its
own base-relative map. -/
theorem baerFiberKernelMap_coordinates (r₁ : BaseHom f α₁ e₁ e₁')
    (r₂ : BaseHom f α₂ e₂ e₂')
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    e₁'.baerFiberKernelAddEquiv e₂' (baerFiberKernelMap r₁ r₂ x) =
      (α₁ ((e₁.baerFiberKernelAddEquiv e₂ x).1),
        α₂ ((e₁.baerFiberKernelAddEquiv e₂ x).2)) := by
  apply Prod.ext
  · exact r₁.frame ⟨x.val.val.1, baerFiberKernel_fst_mem e₁ e₂ x⟩
      (baerFiberKernel_fst_mem e₁' e₂' (baerFiberKernelMap r₁ r₂ x))
  · exact r₂.frame ⟨x.val.val.2, baerFiberKernel_snd_mem e₁ e₂ x⟩
      (baerFiberKernel_snd_mem e₁' e₂' (baerFiberKernelMap r₁ r₂ x))

/-- The sum of the target coordinates is the image of the original sum. -/
theorem baerFiberKernelMap_sum (r₁ : BaseHom f α e₁ e₁') (r₂ : BaseHom f α e₂ e₂')
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    e₁'.baerFiberKernelSum e₂' (baerFiberKernelMap r₁ r₂ x) = α (e₁.baerFiberKernelSum e₂ x) := by
  rw [e₁'.baerFiberKernelSum_apply, baerFiberKernelMap_coordinates, e₁.baerFiberKernelSum_apply]
  exact (α.hom.map_add _ _).symm

/-- The actual product map sends the source antidiagonal ideal into the target ideal. -/
theorem baerFiberMap_ideal (r₁ : BaseHom f α e₁ e₁') (r₂ : BaseHom f α e₂ e₂')
    (x : ↥(e₁.baerFiber e₂)) (hx : x ∈ e₁.baerIdeal e₂) :
    baerFiberMap r₁ r₂ x ∈ e₁'.baerIdeal e₂' := by
  obtain ⟨hx₀, hxsum⟩ := (e₁.mem_baerIdeal e₂ x).mp hx
  refine (e₁'.mem_baerIdeal e₂' (baerFiberMap r₁ r₂ x)).mpr
    ⟨(baerFiberMap_proj r₁ r₂ x).trans ((congrArg f.hom hx₀).trans f.hom.map_zero), ?_⟩
  change e₁'.baerFiberKernelSum e₂' (baerFiberKernelMap r₁ r₂ ⟨x, hx₀⟩) = 0
  rw [baerFiberKernelMap_sum, hxsum]
  exact α.hom.map_zero

/-- The product map descends through the actual binary Baer quotients. -/
def baerQuotientMap (r₁ : BaseHom f α e₁ e₁') (r₂ : BaseHom f α e₂ e₂') :
    e₁.baerQuotient e₂ ⟶ e₁'.baerQuotient e₂' :=
  CommAlgCat.ofHom (Ideal.Quotient.liftₐ (e₁.baerIdeal e₂)
    ((Ideal.Quotient.mkₐ k (e₁'.baerIdeal e₂')).comp (baerFiberMap r₁ r₂))
    (fun x hx => by
      change Ideal.Quotient.mk (e₁'.baerIdeal e₂') (baerFiberMap r₁ r₂ x) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (baerFiberMap_ideal r₁ r₂ x hx)))

@[simp]
theorem baerQuotientMap_mk (r₁ : BaseHom f α e₁ e₁') (r₂ : BaseHom f α e₂ e₂')
    (x : ↥(e₁.baerFiber e₂)) :
    (baerQuotientMap r₁ r₂).hom (Ideal.Quotient.mk (e₁.baerIdeal e₂) x) =
      Ideal.Quotient.mk (e₁'.baerIdeal e₂') (baerFiberMap r₁ r₂ x) := rfl

/-- The quotient map has the specified base projection. -/
theorem baerQuotientMap_proj (r₁ : BaseHom f α e₁ e₁') (r₂ : BaseHom f α e₂ e₂')
    (x : ↥(e₁.baerQuotient e₂)) :
    (e₁'.baerQuotientProj e₂').hom ((baerQuotientMap r₁ r₂).hom x) =
      f.hom ((e₁.baerQuotientProj e₂).hom x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (e₁.baerIdeal e₂) x
  change e₁'.baerFiberProj e₂' (baerFiberMap r₁ r₂ x) =
    f.hom (e₁.baerFiberProj e₂ x)
  exact baerFiberMap_proj r₁ r₂ x

/-- Actual base-relative framed maps induce a base-relative map of Baer representatives. -/
def baerSumRep (r₁ : BaseHom f α e₁ e₁') (r₂ : BaseHom f α e₂ e₂') :
    BaseHom f α (e₁.baerSumRep e₂) (e₁'.baerSumRep e₂') where
  hom := baerQuotientMap r₁ r₂
  comm := by
    ext x
    exact baerQuotientMap_proj r₁ r₂ x
  frame x hx := by
    obtain ⟨z, rfl⟩ := e₁.baerKernelMap_surjective e₂ x
    let z' := baerFiberKernelMap r₁ r₂ z
    have hsub :
        (⟨(baerQuotientMap r₁ r₂).hom (e₁.baerKernelMap e₂ z).val, hx⟩ :
          ↥(e₁'.baerSumRep e₂').ker) = e₁'.baerKernelMap e₂' z' := by
      apply Subtype.ext
      exact baerQuotientMap_mk r₁ r₂ z.val
    change (e₁'.baerSumRep e₂').kerIso
        ⟨(baerQuotientMap r₁ r₂).hom (e₁.baerKernelMap e₂ z).val, hx⟩ =
      coefficientSemilinear f α ((e₁.baerSumRep e₂).kerIso (e₁.baerKernelMap e₂ z))
    calc
      _ = (e₁'.baerSumRep e₂').kerIso (e₁'.baerKernelMap e₂' z') :=
        congrArg (e₁'.baerSumRep e₂').kerIso hsub
      _ = e₁'.baerFiberKernelSum e₂' z' :=
        (e₁'.baerSumRep_kerIso_map e₂' z').trans (e₁'.baerFiberKernelSum_apply e₂' z').symm
      _ = coefficientSemilinear f α (e₁.baerFiberKernelSum e₂ z) :=
        baerFiberKernelMap_sum r₁ r₂ z
      _ = coefficientSemilinear f α ((e₁.baerSumRep e₂).kerIso (e₁.baerKernelMap e₂ z)) :=
        congrArg (coefficientSemilinear f α) ((e₁.baerFiberKernelSum_apply e₂ z).trans
          (e₁.baerSumRep_kerIso_map e₂ z).symm)

/-- Negating both actual framings retains the same base-relative map. -/
def neg {e : FramedSquareZeroExtension S' M'} {e' : FramedSquareZeroExtension S M}
    (r : BaseHom f α e e') : BaseHom f α e.neg e'.neg where
  hom := r.hom
  comm := r.comm
  frame x hx := by
    let y : ↥e.ker := x
    let hy : r.hom y.val ∈ e'.ker := hx
    change -(e'.kerIso ⟨r.hom y.val, hy⟩) =
      coefficientSemilinear f α (-(e.kerIso y))
    calc
      _ = -(coefficientSemilinear f α (e.kerIso y)) :=
        congrArg (fun m : M.carrier => -m) (r.frame y hy)
      _ = _ := ((coefficientSemilinear f α).map_neg (e.kerIso y)).symm

end BaseHom

/-- The actual quotient map of the pulled-back pair factors into the original sum pullback. -/
def basePullbackBaerHom (e₁ e₂ : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    Hom ((e₁.basePullback f).baerSumRep (e₂.basePullback f))
      ((e₁.baerSumRep e₂).basePullback f) :=
  (e₁.baerSumRep e₂).basePullbackFactor f
    ((e₁.basePullbackToOriginal f).baerSumRep (e₂.basePullbackToOriginal f))

/-- Base pullback preserves Baer addition through its actual binary quotient comparison. -/
theorem basePullback_baerSumRep_equiv (e₁ e₂ : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    ((e₁.baerSumRep e₂).basePullback f).Equiv
      ((e₁.basePullback f).baerSumRep (e₂.basePullback f)) :=
  (basePullbackBaerHom e₁ e₂ f).inv.equiv

/-- The original canonical base map with both framings negated factors into the negated pullback. -/
def basePullbackNegHom (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    Hom (e.basePullback f).neg (e.neg.basePullback f) :=
  e.neg.basePullbackFactor f (e.basePullbackToOriginal f).neg

/-- Base pullback retains negation of the fixed kernel framing. -/
theorem basePullback_neg_equiv (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    (e.neg.basePullback f).Equiv (e.basePullback f).neg :=
  (basePullbackNegHom e f).inv.equiv

/-- The actual map (s',m) ↦ (f(s'),m) compares the two split extensions over f. -/
def splitBaseHom (M : ModuleCat.{u} ↥S) (f : S' ⟶ S) :
    BaseHom f (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M))
      (split S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) (split S M) := by
  let M' := (ModuleCat.restrictScalars f.hom.toRingHom).obj M
  letI : Module ↥S' M'.carrier := M'.isModule
  let a : (split S' M').E →ₐ[k] (split S M).E :=
    { toFun := fun x => (f.hom x.fst, x.snd)
      map_zero' := Prod.ext f.hom.map_zero rfl
      map_one' := Prod.ext f.hom.map_one rfl
      map_add' := fun x y => Prod.ext (f.hom.map_add x.fst y.fst) rfl
      map_mul' := by
        intro x y
        apply TrivSqZeroExt.ext
        · exact f.hom.map_mul x.fst y.fst
        · rfl
      commutes' := by
        intro r
        apply TrivSqZeroExt.ext
        · exact f.hom.commutes r
        · rfl }
  exact
    { hom := by
        letI : CommRing ↥(split S' M').E := (split S' M').E.commRing
        letI : Algebra k ↥(split S' M').E := (split S' M').E.algebra
        letI : CommRing ↥(split S M).E := (split S M).E.commRing
        letI : Algebra k ↥(split S M).E := (split S M).E.algebra
        exact CommAlgCat.ofHom (X := ↥(split S' M').E) (Y := ↥(split S M).E) a
      comm := by
        ext x
        rfl
      frame x hx := by
        change x.val.snd = x.val.snd
        rfl }

/-- The actual compatible-pair lift compares split extension and pullback of split extension. -/
def basePullbackSplitHom (M : ModuleCat.{u} ↥S) (f : S' ⟶ S) :
    Hom (split S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M))
      ((split S M).basePullback f) :=
  (split S M).basePullbackFactor f (splitBaseHom M f)

/-- Base pullback preserves the split extension with its native restricted coefficient frame. -/
theorem basePullback_split_equiv (M : ModuleCat.{u} ↥S) (f : S' ⟶ S) :
    ((split S M).basePullback f).Equiv
      (split S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) :=
  (basePullbackSplitHom M f).inv.equiv

/-- Identity pullback has its actual first-coordinate map with the native coefficient bridge. -/
def basePullbackIdentityRelative (e : FramedSquareZeroExtension S M) :
    RelativeHom (basePullbackIdentityCoefficient M).hom.hom (e.basePullback (𝟙 S)) e where
  hom := e.basePullbackFst (𝟙 S)
  comm := by
    change e.basePullbackFst (𝟙 S) ≫ e.proj = e.basePullbackProj (𝟙 S)
    rw [e.basePullback_comm, Category.comp_id]
  frame x hx := by
    change e.kerIso ⟨x.val.val.1, hx⟩ = e.kerIso (e.basePullbackKernelFst (𝟙 S) x)
    exact congrArg e.kerIso (Subtype.ext rfl)

/-- Transporting the identity-restriction coefficient gives an actual fixed-framing comparison. -/
def basePullbackIdentityClassHom (e : FramedSquareZeroExtension S M) :
    Hom ((e.basePullback (𝟙 S)).pushout (basePullbackIdentityCoefficient M).hom.hom) e :=
  (e.basePullback (𝟙 S)).pushoutDesc (basePullbackIdentityCoefficient M).hom.hom
    (basePullbackIdentityRelative e)

section Composition

variable {S'' : CommAlgCat.{u} k}

/-- Flattening the actual pair has the native inverse direct-to-iterated coefficient map. -/
def basePullbackCompositionRelative (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (g : S'' ⟶ S') :
    RelativeHom (basePullbackCompositionCoefficient M f g).inv.hom
      ((e.basePullback f).basePullback g) (e.basePullback (g ≫ f)) where
  hom := (basePullbackCompositionHom e f g).hom
  comm := (basePullbackCompositionHom e f g).comm
  frame x hx := by
    let α := (basePullbackCompositionCoefficient M f g).toLinearEquiv
    have h : α ((e.basePullback (g ≫ f)).kerIso
        ⟨(basePullbackCompositionHom e f g).hom x.val, hx⟩) =
      ((e.basePullback f).basePullback g).kerIso x :=
      (basePullbackCompositionHom e f g).frame x hx
    exact α.eq_symm_apply.mpr h

/-- The inverse native coefficient bridge gives the actual fixed-framing composition map. -/
def basePullbackCompositionClassHom (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (g : S'' ⟶ S') :
    Hom (((e.basePullback f).basePullback g).pushout
      (basePullbackCompositionCoefficient M f g).inv.hom) (e.basePullback (g ≫ f)) :=
  ((e.basePullback f).basePullback g).pushoutDesc
    (basePullbackCompositionCoefficient M f g).inv.hom (basePullbackCompositionRelative e f g)

end Composition

end CommAlgCat.FramedSquareZeroExtension

namespace CommAlgCat

open FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S S' : CommAlgCat.{u} k}
  {M N : ModuleCat.{u} ↥S}

/-- The actual split comparison proves that the zero extension class is preserved. -/
@[simp]
theorem exalcommPullback_zero (f : S' ⟶ S) :
    exalcommPullback (M := M) f 0 = 0 := by
  rw [exalcomm_zero_eq S M, exalcommPullback_mk,
    exalcomm_zero_eq S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)]
  exact _root_.Quotient.sound (basePullback_split_equiv M f)

/-- Negation of the canonical restricted kernel framing is preserved. -/
@[simp]
theorem exalcommPullback_neg (f : S' ⟶ S) (c : Exalcomm S M) :
    exalcommPullback f (-c) = -(exalcommPullback f c) := by
  refine _root_.Quotient.inductionOn c ?_
  intro e
  change (_root_.Quotient.mk' (e.neg.basePullback f) :
      Exalcomm S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) =
    _root_.Quotient.mk' (e.basePullback f).neg
  exact _root_.Quotient.sound (basePullback_neg_equiv e f)

/-- The actual binary quotient comparison preserves Baer addition under base pullback. -/
@[simp]
theorem exalcommPullback_add (f : S' ⟶ S) (c d : Exalcomm S M) :
    exalcommPullback f (c + d) = exalcommPullback f c + exalcommPullback f d := by
  refine _root_.Quotient.inductionOn₂ c d ?_
  intro e₁ e₂
  change (_root_.Quotient.mk' ((e₁.baerSumRep e₂).basePullback f) :
      Exalcomm S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) =
    _root_.Quotient.mk' ((e₁.basePullback f).baerSumRep (e₂.basePullback f))
  exact _root_.Quotient.sound (basePullback_baerSumRep_equiv e₁ e₂ f)

/-- Base pullback is additive between the actual Baer groups with restricted coefficients. -/
def exalcommPullbackHom (f : S' ⟶ S) :
    Exalcomm S M →+ Exalcomm S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M) where
  toFun := exalcommPullback f
  map_zero' := exalcommPullback_zero f
  map_add' := exalcommPullback_add f

@[simp]
theorem exalcommPullbackHom_apply (f : S' ⟶ S) (c : Exalcomm S M) :
    exalcommPullbackHom f c = exalcommPullback f c := rfl

/-- The actual coefficient quotient comparison commutes with the actual base fibre. -/
theorem exalcommPullback_pushout (f : S' ⟶ S) (φ : M.carrier →ₗ[↥S] N.carrier)
    (c : Exalcomm S M) :
    exalcommPullback f (exalcommPushout φ c) =
      exalcommPushout ((ModuleCat.restrictScalars f.hom.toRingHom).map
        (ModuleCat.ofHom (X := M) (Y := N) φ)).hom (exalcommPullback f c) := by
  refine _root_.Quotient.inductionOn c ?_
  intro e
  change (_root_.Quotient.mk' ((e.pushout φ).basePullback f) :
      Exalcomm S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj N)) =
    _root_.Quotient.mk' ((e.basePullback f).pushout
      ((ModuleCat.restrictScalars f.hom.toRingHom).map
        (ModuleCat.ofHom (X := M) (Y := N) φ)).hom)
  exact _root_.Quotient.sound (e.basePullbackPushoutHom f φ).inv.equiv

/-- Identity base pullback recovers the class after its native identity-restriction transport. -/
@[simp]
theorem exalcommPullback_id (c : Exalcomm S M) :
    exalcommPushout (basePullbackIdentityCoefficient M).hom.hom
      (exalcommPullback (𝟙 S) c) = c := by
  refine _root_.Quotient.inductionOn c ?_
  intro e
  change (_root_.Quotient.mk' ((e.basePullback (𝟙 S)).pushout
      (basePullbackIdentityCoefficient M).hom.hom) : Exalcomm S M) =
    _root_.Quotient.mk' e
  exact _root_.Quotient.sound (basePullbackIdentityClassHom e).equiv

/-- Composition retains the inverse native direct-to-iterated coefficient restriction bridge. -/
theorem exalcommPullback_comp {S'' : CommAlgCat.{u} k}
    (f : S' ⟶ S) (g : S'' ⟶ S') (c : Exalcomm S M) :
    exalcommPushout (basePullbackCompositionCoefficient M f g).inv.hom
        (exalcommPullback g (exalcommPullback f c)) = exalcommPullback (g ≫ f) c := by
  refine _root_.Quotient.inductionOn c ?_
  intro e
  change (_root_.Quotient.mk' (((e.basePullback f).basePullback g).pushout
      (basePullbackCompositionCoefficient M f g).inv.hom) :
      Exalcomm S'' ((ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M)) =
    _root_.Quotient.mk' (e.basePullback (g ≫ f))
  exact _root_.Quotient.sound (basePullbackCompositionClassHom e f g).equiv

end CommAlgCat
