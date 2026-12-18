/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PushoutNaturality
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerGroup
public import Mathlib.Algebra.Algebra.Prod

/-!
# Coefficient pushout and Baer addition

A relative framed map over an S-linear coefficient map induces a map on the actual
binary Baer fibre. The sum of its two target kernel coordinates is the image of the
original sum, so the actual antidiagonal ideal maps into the target ideal. The resulting
quotient algebra map is a relative framed map between the Baer representatives.

The coefficient pushout universal property then gives the representative comparisons
for framed equivalence, split extensions, negation and Baer addition. These descend to
extension classes and make coefficient pushout an additive homomorphism. The coefficient
map is arbitrary; no flatness or S-algebra structure on the extending algebra is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N : ModuleCat.{u} ↥S} {φ : M.carrier →ₗ[↥S] N.carrier}

namespace RelativeHom

variable {e₁ e₂ : FramedSquareZeroExtension S M}
  {e₁' e₂' : FramedSquareZeroExtension S N}

/-- The product of the two actual relative algebra maps restricts to the binary fibres. -/
def baerFiberMap (f₁ : RelativeHom φ e₁ e₁') (f₂ : RelativeHom φ e₂ e₂') :
    ↥(e₁.baerFiber e₂) →ₐ[k] ↥(e₁'.baerFiber e₂') :=
  ((AlgHom.prodMap f₁.hom.hom f₂.hom.hom).comp (e₁.baerFiber e₂).val).codRestrict
    (e₁'.baerFiber e₂') (fun x => by
      change e₁'.proj.hom (f₁.hom x.val.1) = e₂'.proj.hom (f₂.hom x.val.2)
      rw [f₁.map_proj, f₂.map_proj]
      exact x.property)

/-- The restricted product map preserves the actual common projection. -/
@[simp]
theorem baerFiberMap_proj (f₁ : RelativeHom φ e₁ e₁') (f₂ : RelativeHom φ e₂ e₂')
    (x : ↥(e₁.baerFiber e₂)) :
    e₁'.baerFiberProj e₂' (baerFiberMap f₁ f₂ x) = e₁.baerFiberProj e₂ x := by
  change e₁'.proj.hom (f₁.hom x.val.1) = e₁.proj.hom x.val.1
  exact f₁.map_proj x.val.1

/-- The actual fibre map sends each source kernel pair into the target kernel. -/
def baerFiberKernelMap (f₁ : RelativeHom φ e₁ e₁') (f₂ : RelativeHom φ e₂ e₂')
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    ↥(RingHom.ker (e₁'.baerFiberProj e₂').toRingHom) :=
  ⟨baerFiberMap f₁ f₂ x.val, (baerFiberMap_proj f₁ f₂ x.val).trans x.property⟩

/-- Both actual framed kernel coordinates are sent through the given coefficient map. -/
theorem baerFiberKernelMap_coordinates
    (f₁ : RelativeHom φ e₁ e₁') (f₂ : RelativeHom φ e₂ e₂')
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    e₁'.baerFiberKernelAddEquiv e₂' (baerFiberKernelMap f₁ f₂ x) =
      (φ ((e₁.baerFiberKernelAddEquiv e₂ x).1),
        φ ((e₁.baerFiberKernelAddEquiv e₂ x).2)) := by
  apply Prod.ext
  · exact f₁.frame
      ⟨x.val.val.1, FramedSquareZeroExtension.baerFiberKernel_fst_mem e₁ e₂ x⟩
      (FramedSquareZeroExtension.baerFiberKernel_fst_mem e₁' e₂' (baerFiberKernelMap f₁ f₂ x))
  · exact f₂.frame
      ⟨x.val.val.2, FramedSquareZeroExtension.baerFiberKernel_snd_mem e₁ e₂ x⟩
      (FramedSquareZeroExtension.baerFiberKernel_snd_mem e₁' e₂' (baerFiberKernelMap f₁ f₂ x))

/-- The target sum of framed coordinates is the image of the original sum. -/
theorem baerFiberKernelMap_sum (f₁ : RelativeHom φ e₁ e₁') (f₂ : RelativeHom φ e₂ e₂')
    (x : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
    e₁'.baerFiberKernelSum e₂' (baerFiberKernelMap f₁ f₂ x) =
      φ (e₁.baerFiberKernelSum e₂ x) := by
  rw [e₁'.baerFiberKernelSum_apply, baerFiberKernelMap_coordinates,
    e₁.baerFiberKernelSum_apply]
  exact (φ.map_add _ _).symm

/-- The actual product map carries the source antidiagonal ideal into the target ideal. -/
theorem baerFiberMap_ideal (f₁ : RelativeHom φ e₁ e₁') (f₂ : RelativeHom φ e₂ e₂')
    (x : ↥(e₁.baerFiber e₂)) (hx : x ∈ e₁.baerIdeal e₂) :
    baerFiberMap f₁ f₂ x ∈ e₁'.baerIdeal e₂' := by
  obtain ⟨hx₀, hxsum⟩ := (e₁.mem_baerIdeal e₂ x).mp hx
  refine (e₁'.mem_baerIdeal e₂' (baerFiberMap f₁ f₂ x)).mpr
    ⟨(baerFiberMap_proj f₁ f₂ x).trans hx₀, ?_⟩
  change e₁'.baerFiberKernelSum e₂' (baerFiberKernelMap f₁ f₂ ⟨x, hx₀⟩) = 0
  rw [baerFiberKernelMap_sum, hxsum, map_zero]

/-- Descend the actual fibre map through the source antidiagonal quotient. -/
def baerSumMap (f₁ : RelativeHom φ e₁ e₁') (f₂ : RelativeHom φ e₂ e₂') :
    e₁.baerQuotient e₂ ⟶ e₁'.baerQuotient e₂' :=
  CommAlgCat.ofHom (Ideal.Quotient.liftₐ (e₁.baerIdeal e₂)
    ((Ideal.Quotient.mkₐ k (e₁'.baerIdeal e₂')).comp (baerFiberMap f₁ f₂))
    (fun x hx => by
      change Ideal.Quotient.mk (e₁'.baerIdeal e₂') (baerFiberMap f₁ f₂ x) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (baerFiberMap_ideal f₁ f₂ x hx)))

/-- The quotient map acts on actual representatives by the product map. -/
@[simp]
theorem baerSumMap_mk (f₁ : RelativeHom φ e₁ e₁') (f₂ : RelativeHom φ e₂ e₂')
    (x : ↥(e₁.baerFiber e₂)) :
    (baerSumMap f₁ f₂).hom (Ideal.Quotient.mk (e₁.baerIdeal e₂) x) =
      Ideal.Quotient.mk (e₁'.baerIdeal e₂') (baerFiberMap f₁ f₂ x) := rfl

/-- The quotient map preserves the actual projection to S. -/
theorem baerSumMap_proj (f₁ : RelativeHom φ e₁ e₁') (f₂ : RelativeHom φ e₂ e₂')
    (x : ↥(e₁.baerQuotient e₂)) :
    (e₁'.baerQuotientProj e₂').hom ((baerSumMap f₁ f₂).hom x) =
      (e₁.baerQuotientProj e₂).hom x := by
  let x₀ : ↥(e₁.baerFiber e₂) ⧸ e₁.baerIdeal e₂ := x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mkₐ_surjective k (e₁.baerIdeal e₂) x₀
  let q : ↥(e₁.baerQuotient e₂) := Ideal.Quotient.mk (e₁.baerIdeal e₂) y
  let q' : ↥(e₁'.baerQuotient e₂') :=
    Ideal.Quotient.mk (e₁'.baerIdeal e₂') (baerFiberMap f₁ f₂ y)
  have hq : q = x := hy
  have hmap : (baerSumMap f₁ f₂).hom q = q' := baerSumMap_mk f₁ f₂ y
  have hproj : (e₁'.baerQuotientProj e₂').hom q' =
      e₁'.baerFiberProj e₂' (baerFiberMap f₁ f₂ y) :=
    e₁'.baerQuotientProj_mk e₂' (baerFiberMap f₁ f₂ y)
  have hsource : (e₁.baerQuotientProj e₂).hom q = e₁.baerFiberProj e₂ y :=
    e₁.baerQuotientProj_mk e₂ y
  calc
    _ = (e₁'.baerQuotientProj e₂').hom ((baerSumMap f₁ f₂).hom q) :=
      congrArg (fun z : ↥(e₁.baerQuotient e₂) =>
        (e₁'.baerQuotientProj e₂').hom ((baerSumMap f₁ f₂).hom z)) hq.symm
    _ = (e₁'.baerQuotientProj e₂').hom q' :=
      congrArg (e₁'.baerQuotientProj e₂').hom hmap
    _ = e₁'.baerFiberProj e₂' (baerFiberMap f₁ f₂ y) := hproj
    _ = e₁.baerFiberProj e₂ y := baerFiberMap_proj f₁ f₂ y
    _ = (e₁.baerQuotientProj e₂).hom q := hsource.symm
    _ = (e₁.baerQuotientProj e₂).hom x := congrArg (e₁.baerQuotientProj e₂).hom hq

/-- Relative maps over the same coefficient map induce a relative map on Baer representatives. -/
def baerSumRep (f₁ : RelativeHom φ e₁ e₁') (f₂ : RelativeHom φ e₂ e₂') :
    RelativeHom φ (e₁.baerSumRep e₂) (e₁'.baerSumRep e₂') := by
  let g : (e₁.baerSumRep e₂).E ⟶ (e₁'.baerSumRep e₂').E := baerSumMap f₁ f₂
  refine { hom := g, comm := ?_, frame := ?_ }
  ·
    ext x
    exact baerSumMap_proj f₁ f₂ x
  · intro x hx
    obtain ⟨z, rfl⟩ := e₁.baerKernelMap_surjective e₂ x
    let z' := baerFiberKernelMap f₁ f₂ z
    have hsub :
        (⟨g.hom (e₁.baerKernelMap e₂ z).val, hx⟩ :
          ↥(e₁'.baerSumRep e₂').ker) = e₁'.baerKernelMap e₂' z' := by
      apply Subtype.ext
      exact baerSumMap_mk f₁ f₂ z.val
    calc
      _ = (e₁'.baerSumRep e₂').kerIso (e₁'.baerKernelMap e₂' z') :=
        congrArg (e₁'.baerSumRep e₂').kerIso hsub
      _ = e₁'.baerFiberKernelSum e₂' z' :=
        (e₁'.baerSumRep_kerIso_map e₂' z').trans (e₁'.baerFiberKernelSum_apply e₂' z').symm
      _ = φ (e₁.baerFiberKernelSum e₂ z) := baerFiberKernelMap_sum f₁ f₂ z
      _ = φ ((e₁.baerSumRep e₂).kerIso (e₁.baerKernelMap e₂ z)) :=
        congrArg φ ((e₁.baerFiberKernelSum_apply e₂ z).trans
          (e₁.baerSumRep_kerIso_map e₂ z).symm)

/-- The relative Baer map retains the actual quotient algebra map. -/
@[simp]
theorem baerSumRep_hom (f₁ : RelativeHom φ e₁ e₁') (f₂ : RelativeHom φ e₂ e₂') :
    (f₁.baerSumRep f₂).hom = baerSumMap f₁ f₂ := by
  unfold baerSumRep
  rfl

/-- Negating both framings retains the actual algebra map and coefficient map. -/
def neg {e : FramedSquareZeroExtension S M} {f : FramedSquareZeroExtension S N}
    (h : RelativeHom φ e f) : RelativeHom φ e.neg f.neg := by
  unfold CommAlgCat.FramedSquareZeroExtension.neg CommAlgCat.FramedSquareZeroExtension.reframe
  refine { hom := h.hom, comm := h.comm, frame := ?_ }
  intro x hx
  have hf := h.frame x hx
  calc
    _ = -(f.kerIso ⟨h.hom x.val, hx⟩) := rfl
    _ = -(φ (e.kerIso x)) := congrArg Neg.neg hf
    _ = φ (-(e.kerIso x)) := (φ.map_neg (e.kerIso x)).symm

end RelativeHom

/-- The native trivial-extension map realizes the given coefficient map on split framings. -/
def splitRelativeHom (φ : M.carrier →ₗ[↥S] N.carrier) :
    RelativeHom φ (split S M) (split S N) := by
  letI : Module k M.carrier := Module.compHom M.carrier (algebraMap k ↥S)
  letI : Module k N.carrier := Module.compHom N.carrier (algebraMap k ↥S)
  letI : IsScalarTower k ↥S M.carrier := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower k ↥S N.carrier := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module (↥S)ᵐᵒᵖ M.carrier :=
    Module.compHom M.carrier (RingEquiv.toOpposite ↥S).symm.toRingHom
  letI : Module (↥S)ᵐᵒᵖ N.carrier :=
    Module.compHom N.carrier (RingEquiv.toOpposite ↥S).symm.toRingHom
  letI : IsCentralScalar ↥S M.carrier := ⟨fun _ _ => rfl⟩
  letI : IsCentralScalar ↥S N.carrier := ⟨fun _ _ => rfl⟩
  exact
    { hom := CommAlgCat.ofHom ((TrivSqZeroExt.map φ).restrictScalars k)
      comm := by
        ext x
        exact TrivSqZeroExt.fst_map φ x
      frame x hx := by
        change (TrivSqZeroExt.map φ x.val).snd = φ x.val.snd
        exact TrivSqZeroExt.snd_map φ x.val }

/-- Projection followed by the split section realizes the zero coefficient map. -/
def zeroRelativeHom (e : FramedSquareZeroExtension S M) (N : ModuleCat.{u} ↥S) :
    RelativeHom (0 : M.carrier →ₗ[↥S] N.carrier) e (split S N) where
  hom := e.proj ≫ splitSection S N
  comm := by rw [Category.assoc, split_section, Category.comp_id]
  frame x hx := by
    have hx₀ : e.proj.hom x.val = 0 := RingHom.mem_ker.mp (e.ker_eq ▸ x.property)
    have hval : (e.proj ≫ splitSection S N) x.val = 0 := by
      change (splitSection S N).hom (e.proj.hom x.val) = 0
      rw [hx₀, map_zero]
    have hz : (⟨(e.proj ≫ splitSection S N) x.val, hx⟩ : ↥(split S N).ker) = 0 :=
      Subtype.ext hval
    change (split S N).kerIso ⟨(e.proj ≫ splitSection S N) x.val, hx⟩ = 0
    rw [hz, map_zero]

/-- Framed equivalence is respected by the actual coefficient pushout. -/
theorem Equiv.pushout {e f : FramedSquareZeroExtension S M}
    (h : e.Equiv f) (φ : M.carrier →ₗ[↥S] N.carrier) :
    (e.pushout φ).Equiv (f.pushout φ) := by
  obtain ⟨g⟩ := Hom.nonempty_iff_equiv.mpr h
  exact (pushoutMap φ g).equiv

/-- The actual pushout of a split representative is a split representative. -/
theorem pushout_split_equiv (φ : M.carrier →ₗ[↥S] N.carrier) :
    ((split S M).pushout φ).Equiv (split S N) :=
  ((split S M).pushoutDesc φ (splitRelativeHom φ)).equiv

/-- The zero coefficient map sends every actual representative to a split representative. -/
theorem pushout_zero_equiv (e : FramedSquareZeroExtension S M) (N : ModuleCat.{u} ↥S) :
    (e.pushout (0 : M.carrier →ₗ[↥S] N.carrier)).Equiv (split S N) :=
  (e.pushoutDesc 0 (zeroRelativeHom e N)).equiv

/-- The actual canonical map with both framings negated descends to the required comparison. -/
theorem pushout_neg_equiv (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    (e.neg.pushout φ).Equiv (e.pushout φ).neg :=
  (e.neg.pushoutDesc φ (e.pushoutRelativeHom φ).neg).equiv

/-- The actual binary quotient map yields coefficient-pushout compatibility with Baer addition. -/
theorem pushout_baerSumRep_equiv (e₁ e₂ : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    ((e₁.baerSumRep e₂).pushout φ).Equiv ((e₁.pushout φ).baerSumRep (e₂.pushout φ)) :=
  ((e₁.baerSumRep e₂).pushoutDesc φ
    ((e₁.pushoutRelativeHom φ).baerSumRep (e₂.pushoutRelativeHom φ))).equiv

end CommAlgCat.FramedSquareZeroExtension

namespace CommAlgCat

open FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N P : ModuleCat.{u} ↥S}

/-- Coefficient pushout on the actual framed extension classes. -/
def exalcommPushout (φ : M.carrier →ₗ[↥S] N.carrier) : Exalcomm S M → Exalcomm S N :=
  _root_.Quotient.map (fun e => e.pushout φ) (fun _ _ h => h.pushout φ)

/-- The descended map uses the actual coefficient-pushout representative. -/
@[simp]
theorem exalcommPushout_mk (φ : M.carrier →ₗ[↥S] N.carrier)
    (e : FramedSquareZeroExtension S M) :
    exalcommPushout φ (_root_.Quotient.mk' e) = _root_.Quotient.mk' (e.pushout φ) := rfl

/-- The zero extension class is preserved through the actual split comparison. -/
@[simp]
theorem exalcommPushout_zero (φ : M.carrier →ₗ[↥S] N.carrier) :
    exalcommPushout φ (0 : Exalcomm S M) = 0 := by
  rw [exalcomm_zero_eq S M, exalcommPushout_mk, exalcomm_zero_eq S N]
  exact _root_.Quotient.sound (pushout_split_equiv φ)

/-- Negation of the fixed kernel framing is respected on extension classes. -/
@[simp]
theorem exalcommPushout_neg (φ : M.carrier →ₗ[↥S] N.carrier) (x : Exalcomm S M) :
    exalcommPushout φ (-x) = -(exalcommPushout φ x) := by
  refine _root_.Quotient.inductionOn x ?_
  intro e
  change exalcommPushout φ (-(_root_.Quotient.mk' e : Exalcomm S M)) =
    -(exalcommPushout φ (_root_.Quotient.mk' e : Exalcomm S M))
  simp only [exalcomm_neg_mk, exalcommPushout_mk]
  exact _root_.Quotient.sound (pushout_neg_equiv e φ)

/-- Binary Baer addition is preserved on the actual extension classes. -/
@[simp]
theorem exalcommPushout_add (φ : M.carrier →ₗ[↥S] N.carrier) (x y : Exalcomm S M) :
    exalcommPushout φ (x + y) = exalcommPushout φ x + exalcommPushout φ y := by
  refine _root_.Quotient.inductionOn₂ x y ?_
  intro e₁ e₂
  change exalcommPushout φ
      ((_root_.Quotient.mk' e₁ : Exalcomm S M) +
        (_root_.Quotient.mk' e₂ : Exalcomm S M)) =
    exalcommPushout φ (_root_.Quotient.mk' e₁ : Exalcomm S M) +
      exalcommPushout φ (_root_.Quotient.mk' e₂ : Exalcomm S M)
  simp only [exalcomm_mk_add_mk, exalcommPushout_mk]
  exact _root_.Quotient.sound (pushout_baerSumRep_equiv e₁ e₂ φ)

/-- The existing Baer abelian groups are functorial through an actual additive pushout map. -/
def exalcommPushoutHom (φ : M.carrier →ₗ[↥S] N.carrier) : Exalcomm S M →+ Exalcomm S N where
  toFun := exalcommPushout φ
  map_zero' := exalcommPushout_zero φ
  map_add' := exalcommPushout_add φ

@[simp]
theorem exalcommPushoutHom_apply (φ : M.carrier →ₗ[↥S] N.carrier) (x : Exalcomm S M) :
    exalcommPushoutHom φ x = exalcommPushout φ x := rfl

/-- The zero coefficient map splits every extension class, including nonsplit classes. -/
@[simp]
theorem exalcommPushout_zeroCoefficient (x : Exalcomm S M) :
    exalcommPushout (0 : M.carrier →ₗ[↥S] N.carrier) x = 0 := by
  refine _root_.Quotient.inductionOn x ?_
  intro e
  change exalcommPushout (0 : M.carrier →ₗ[↥S] N.carrier)
      (_root_.Quotient.mk' e : Exalcomm S M) = (0 : Exalcomm S N)
  rw [exalcommPushout_mk, exalcomm_zero_eq S N]
  exact _root_.Quotient.sound (pushout_zero_equiv e N)

/-- The negative identity coefficient map negates each framed extension class. -/
@[simp]
theorem exalcommPushout_negCoefficient (x : Exalcomm S M) :
    exalcommPushout (-(LinearMap.id : M.carrier →ₗ[↥S] M.carrier)) x = -x := by
  refine _root_.Quotient.inductionOn x ?_
  intro e
  change exalcommPushout (-(LinearMap.id : M.carrier →ₗ[↥S] M.carrier))
      (_root_.Quotient.mk' e : Exalcomm S M) = -(_root_.Quotient.mk' e : Exalcomm S M)
  rw [exalcommPushout_mk, exalcomm_neg_mk]
  change _root_.Quotient.mk' (e.pushout (LinearEquiv.neg ↥S).toLinearMap) =
    _root_.Quotient.mk' (e.reframe (LinearEquiv.neg ↥S))
  exact _root_.Quotient.sound (pushoutReframeHom e (LinearEquiv.neg ↥S)).equiv

/-- The actual universal identity comparison fixes each extension class. -/
@[simp]
theorem exalcommPushout_id (x : Exalcomm S M) :
    exalcommPushout (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) x = x := by
  refine _root_.Quotient.inductionOn x ?_
  intro e
  change exalcommPushout (LinearMap.id : M.carrier →ₗ[↥S] M.carrier)
      (_root_.Quotient.mk' e : Exalcomm S M) = (_root_.Quotient.mk' e : Exalcomm S M)
  rw [exalcommPushout_mk]
  exact _root_.Quotient.sound (pushoutIdentityHom e).equiv

/-- The actual two-step universal comparison gives composition on extension classes. -/
theorem exalcommPushout_comp (φ : M.carrier →ₗ[↥S] N.carrier)
    (ψ : N.carrier →ₗ[↥S] P.carrier) (x : Exalcomm S M) :
    exalcommPushout ψ (exalcommPushout φ x) = exalcommPushout (ψ.comp φ) x := by
  refine _root_.Quotient.inductionOn x ?_
  intro e
  change exalcommPushout ψ
      (exalcommPushout φ (_root_.Quotient.mk' e : Exalcomm S M)) =
    exalcommPushout (ψ.comp φ) (_root_.Quotient.mk' e : Exalcomm S M)
  simp only [exalcommPushout_mk]
  exact _root_.Quotient.sound (pushoutCompositionHom e φ ψ).equiv

end CommAlgCat
