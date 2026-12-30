/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
public import MathlibExt.AlgebraicGeometry.CurveAdeles.EulerCharacteristic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian

import MathlibExt.AlgebraicGeometry.CurveAdeles.Finiteness
import MathlibExt.RingTheory.KrullDimension.DimensionOne
import MathlibExt.Topology.KrullDimensionOne
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic

/-!
# The local rings of an integral curve as subrings of its function field

Let `C` be an integral scheme over a field `k`, of Krull dimension at most one. Its local rings,
the stalk at the generic point included, are `k`-subalgebras of the function field, indexed by the
points of `C`. This file proves the finiteness properties of this family that enter the adelic
description of the cohomology of line bundles. The scheme may be singular.

The function field is given an arbitrary `k`-algebra structure, and the hypothesis `hf` of the
statements says that it is the one induced by the structure morphism of `C`.

## Main definitions

* `CurveAdeles.localRings`: the family of local rings.

## Main results

* `CurveAdeles.finite_notMem_localRings`: a rational function is regular at all but finitely many
  points.
* `CurveAdeles.finiteDimensional_quotient_localRings`: the quotient of a local ring by a nonzero
  element is finite-dimensional over `k`.
* `CurveAdeles.finiteDimensional_coker_localRings`: the adeles modulo the constant adeles and the
  families of elements of the local rings form a finite-dimensional space over `k`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

namespace CurveAdeles

/-- On an integral scheme separated over an affine scheme, if a valuation ring of the function field
dominates the local ring at `y` and contains the functions on a nonempty affine open `U`, then
`y` lies in `U`. -/
private theorem mem_of_valuationSubring {C S : Scheme.{u}} [IsIntegral C] [IsAffine S]
    (f : C ⟶ S) [IsSeparated f] (V : ValuationSubring C.functionField) (y : C)
    (hy : ∀ s : C.presheaf.stalk y, algebraMap _ C.functionField s ∈ V)
    (hy' : ∀ s : C.presheaf.stalk y, IsUnit (⟨_, hy s⟩ : V) → IsUnit s)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (hUV : ∀ a : Γ(C, U), algebraMap _ C.functionField a ∈ V) : y ∈ U := by
  let φ₁ : C.presheaf.stalk y →+* V :=
    (algebraMap (C.presheaf.stalk y) C.functionField).codRestrict V.toSubring hy
  let φ₂ : Γ(C, U) →+* V := (algebraMap Γ(C, U) C.functionField).codRestrict V.toSubring hUV
  let ι : Spec C.functionField ⟶ Spec (.of V) :=
    Spec.map (CommRingCat.ofHom (algebraMap V C.functionField))
  let g₁ : Spec (.of V) ⟶ C := Spec.map (CommRingCat.ofHom φ₁) ≫ C.fromSpecStalk y
  let g₂ : Spec (.of V) ⟶ C := Spec.map (CommRingCat.ofHom φ₂) ≫ hU.fromSpec
  have hdom : IsDominant ι := by
    have hinj : Function.Injective (algebraMap V C.functionField) := Subtype.val_injective
    have h : DenseRange (PrimeSpectrum.comap (algebraMap V C.functionField)) := by
      rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
        (RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le
    exact ⟨h⟩
  have hη : genericPoint C ∈ U :=
    ((genericPoint_spec C).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have hηy : genericPoint C ⤳ y := (genericPoint_spec C).specializes (Set.mem_univ y)
  have e₁ : ι ≫ Spec.map (CommRingCat.ofHom φ₁) = Spec.map (C.presheaf.stalkSpecializes hηy) :=
    (Spec.map_comp _ _).symm
  have e₂ : ι ≫ Spec.map (CommRingCat.ofHom φ₂) = Spec.map (C.presheaf.germ U _ hη) :=
    (Spec.map_comp _ _).symm
  have h₁ : ι ≫ g₁ = C.fromSpecStalk (genericPoint C) := by
    change ι ≫ Spec.map (CommRingCat.ofHom φ₁) ≫ C.fromSpecStalk y = _
    rw [reassoc_of% e₁, C.SpecMap_stalkSpecializes_fromSpecStalk]
  have h₂ : ι ≫ g₂ = C.fromSpecStalk (genericPoint C) := by
    change ι ≫ Spec.map (CommRingCat.ofHom φ₂) ≫ hU.fromSpec = _
    rw [reassoc_of% e₂, ← hU.fromSpecStalk_eq_fromSpecStalk hη, IsAffineOpen.fromSpecStalk]
  have : IsReduced (Spec (.of V)) := inferInstance
  have h₃ : g₁ ≫ f = g₂ ≫ f := by
    refine ext_of_isDominant (ι := ι) ?_
    rw [reassoc_of% h₁, reassoc_of% h₂]
  have h : g₁ = g₂ := ext_of_isDominant_of_isSeparated f h₃ ι (h₁.trans h₂.symm)
  have h4 : g₁ (closedPoint V) = y := by
    have : IsLocalHom φ₁ := ⟨hy'⟩
    change C.fromSpecStalk y (PrimeSpectrum.comap φ₁ (closedPoint V)) = y
    rw [IsLocalRing.comap_closedPoint]
    exact Scheme.fromSpecStalk_closedPoint
  have h5 : g₂ (closedPoint V) ∈ U := by
    have h6 : g₂ (closedPoint V) ∈ Set.range hU.fromSpec :=
      ⟨Spec.map (CommRingCat.ofHom φ₂) (closedPoint V), rfl⟩
    rwa [hU.range_fromSpec] at h6
  rw [← h4, h]
  exact h5

variable {C : Scheme.{u}} [IsIntegral C]

/-- In an integral scheme whose underlying space is Noetherian of Krull dimension at most one, a
nonempty open subset has finite complement. -/
private theorem finite_compl_opens [NoetherianSpace C] (hdim : topologicalKrullDim C ≤ 1)
    (U : C.Opens) (hU : (U : Set C).Nonempty) : ((U : Set C)ᶜ).Finite :=
  finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one hdim U.isOpen.isClosed_compl
    (Set.compl_ne_univ.mpr hU)

omit [IsIntegral C] in
private theorem krullDimLE_one_of_isAffineOpen (hdim : topologicalKrullDim C ≤ 1) {U : C.Opens}
    (hU : IsAffineOpen U) : Ring.KrullDimLE 1 Γ(C, U) := by
  rw [Ring.krullDimLE_iff, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans hdim

omit [IsIntegral C] in
private theorem krullDimLE_one_stalk_of_isAffineOpen (hdim : topologicalKrullDim C ≤ 1)
    {U : C.Opens} (hU : IsAffineOpen U) (x : U) :
    Ring.KrullDimLE 1 (C.presheaf.stalk (x : C)) := by
  have := krullDimLE_one_of_isAffineOpen hdim hU
  have := hU.isLocalization_stalk x
  rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height
    (hU.primeIdealOf x).asIdeal (C.presheaf.stalk (x : C))]
  exact (Ideal.height_le_ringKrullDim_of_ne_top
    (hU.primeIdealOf x).isPrime.ne_top).trans (Ring.krullDimLE_iff.mp inferInstance)

omit [IsIntegral C] in
-- Stalk dimension bound from the topological dimension bound.
theorem Internal.krullDimLE_one_stalk (hdim : topologicalKrullDim C ≤ 1) (x : C) :
    Ring.KrullDimLE 1 (C.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact krullDimLE_one_stalk_of_isAffineOpen hdim hU ⟨x, hxU⟩

variable {k : Type u} [Field k] [Algebra k C.functionField] {f : C ⟶ Spec (.of k)}

/-- The local rings of an integral scheme `C` over a field `k`, as `k`-subalgebras of its function
field: `localRings hf x` is the image of the stalk of the structure sheaf at `x`. The hypothesis
`hf` says that the `k`-algebra structure of the function field is induced by the structure
morphism. -/
noncomputable def localRings (hf : ∀ c : k, algebraMap k C.functionField c =
    C.germToFunctionField ⊤ (globalScalarMap f c)) (x : C) : Subalgebra k C.functionField where
  __ := (algebraMap (C.presheaf.stalk x) C.functionField).range
  algebraMap_mem' c := ⟨C.presheaf.germ ⊤ x trivial (globalScalarMap f c), by
    rw [hf c]
    exact C.algebraMap_germ_eq_germToFunctionField (U := ⊤) trivial _⟩

variable (hf : ∀ c : k, algebraMap k C.functionField c =
    C.germToFunctionField ⊤ (globalScalarMap f c))

private theorem mem_localRings_iff_of_isAffineOpen {U : C.Opens} (hU : IsAffineOpen U) (x : U)
    [Nonempty U] [IsFractionRing Γ(C, U) C.functionField] {g : C.functionField} :
    g ∈ localRings hf (x : C) ↔ g ∈ Localization.subalgebra.ofField C.functionField
      (hU.primeIdealOf x).asIdeal.primeCompl
        (hU.primeIdealOf x).asIdeal.primeCompl_le_nonZeroDivisors := by
  have := hU.isLocalization_stalk x
  have := functionField_isScalarTower C U x
  rw [KrullDimensionOne.mem_ofField_iff]
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (hU.primeIdealOf x).asIdeal.primeCompl s
    refine ⟨a, b, b.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply Γ(C, U) (C.presheaf.stalk (x : C)) C.functionField,
      IsScalarTower.algebraMap_apply Γ(C, U) (C.presheaf.stalk (x : C)) C.functionField,
      ← map_mul, IsLocalization.mk'_spec]
  · rintro ⟨a, b, hb, h⟩
    have hb0 : algebraMap Γ(C, U) C.functionField b ≠ 0 := by
      rw [Ne, IsFractionRing.to_map_eq_zero_iff]
      rintro rfl
      exact hb (zero_mem _)
    refine ⟨IsLocalization.mk' _ a (⟨b, hb⟩ : (hU.primeIdealOf x).asIdeal.primeCompl),
      mul_right_cancel₀ hb0 ?_⟩
    rw [h, IsScalarTower.algebraMap_apply Γ(C, U) (C.presheaf.stalk (x : C)) C.functionField,
      IsScalarTower.algebraMap_apply Γ(C, U) (C.presheaf.stalk (x : C)) C.functionField, ← map_mul]
    exact congrArg _
      (IsLocalization.mk'_spec _ a (⟨b, hb⟩ : (hU.primeIdealOf x).asIdeal.primeCompl))

private theorem mem_localRings_of_mem {U : C.Opens} [Nonempty U] {x : C} (hx : x ∈ U)
    (a : Γ(C, U)) : C.germToFunctionField U a ∈ localRings hf x :=
  ⟨C.presheaf.germ U x hx a, C.algebraMap_germ_eq_germToFunctionField hx a⟩

private theorem inv_mem_localRings {x : C} {s : C.presheaf.stalk x} (h : IsUnit s) :
    (algebraMap _ C.functionField s)⁻¹ ∈ localRings hf x := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨((u⁻¹ : (C.presheaf.stalk x)ˣ) : C.presheaf.stalk x), eq_inv_of_mul_eq_one_right ?_⟩
  rw [← map_mul, u.mul_inv, map_one]

private theorem mem_maximalIdeal_of_inv_notMem {x : C} {s : C.presheaf.stalk x}
    (h : (algebraMap _ C.functionField s)⁻¹ ∉ localRings hf x) :
    s ∈ maximalIdeal (C.presheaf.stalk x) :=
  fun hs ↦ h (inv_mem_localRings hf hs)

omit [Algebra k C.functionField] in
private theorem exists_eq_div (x : C) (g : C.functionField) : ∃ a b : C.presheaf.stalk x, b ≠ 0 ∧
    algebraMap _ C.functionField b ≠ 0 ∧
      g = algebraMap _ C.functionField a / algebraMap _ C.functionField b := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C.presheaf.stalk x) g
  have hb0 := nonZeroDivisors.ne_zero hb
  exact ⟨a, b, hb0, by rwa [Ne, IsFractionRing.to_map_eq_zero_iff], rfl⟩

/-- The local ring of an integral scheme over a field at its generic point is the whole function
field. -/
theorem localRings_genericPoint : localRings hf (genericPoint C) = ⊤ := by
  rw [eq_top_iff]
  rintro g -
  obtain ⟨a, b, hb, -, rfl⟩ := exists_eq_div (genericPoint C) g
  have hu : IsUnit (M := C.functionField) b := isUnit_iff_ne_zero.mpr hb
  rw [div_eq_mul_inv]
  exact mul_mem ⟨a, rfl⟩ (inv_mem_localRings hf hu)

/-- On an integral scheme over a field, every rational function is a quotient of two elements of the
local ring at a given point. -/
theorem exists_mul_eq_localRings (x : C) (g : C.functionField) :
    ∃ a b : localRings hf x, b ≠ 0 ∧ g * b = a := by
  obtain ⟨a, b, -, hb0, rfl⟩ := exists_eq_div x g
  exact ⟨⟨_, ⟨a, rfl⟩⟩, ⟨_, ⟨b, rfl⟩⟩, fun h ↦ hb0 (congrArg Subtype.val h),
    div_mul_cancel₀ _ hb0⟩

/-- On an integral scheme over a field whose underlying space is Noetherian of Krull dimension at
most one, a rational function lies in the local ring at all but finitely many points. -/
theorem finite_notMem_localRings [NoetherianSpace C] (hdim : topologicalKrullDim C ≤ 1)
    (g : C.functionField) : {x | g ∉ localRings hf x}.Finite := by
  obtain ⟨U, hU, a, rfl⟩ := C.presheaf.exists_germ_eq g
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact (finite_compl_opens hdim U ⟨_, hU⟩).subset fun x hx hxU ↦
    hx (mem_localRings_of_mem hf hxU a)

private theorem isLocalFamily_localRings [IsLocallyNoetherian C]
    (hdim : topologicalKrullDim C ≤ 1) : IsLocalFamily (localRings hf) where
  inv_one_add_mem := by
    rintro x _ ⟨s, rfl⟩ hs
    have hs' := mem_maximalIdeal_of_inv_notMem hf hs
    have hu : IsUnit (1 + s) := by
      by_contra h
      refine (maximalIdeal.isMaximal (C.presheaf.stalk x)).ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
      have := sub_mem (show 1 + s ∈ maximalIdeal _ from h) hs'
      rwa [add_sub_cancel_right] at this
    have h := inv_mem_localRings hf hu
    rwa [map_add, map_one] at h
  exists_pow_mul_mem := by
    rintro x _ ⟨s, rfl⟩ hs g
    have hsu := mem_maximalIdeal_of_inv_notMem hf hs
    have := Internal.krullDimLE_one_stalk hdim x
    obtain ⟨a, b, hb, hb0, rfl⟩ := exists_eq_div x g
    obtain ⟨N, hN⟩ := KrullDimensionOne.exists_maximalIdeal_pow_le_span_singleton hb
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
      (hN (Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow hsu n)))
    refine ⟨c * a, ?_⟩
    rw [← map_pow, hc, map_mul, map_mul]
    field_simp

/-- The `k`-algebra structure on the functions on an open subset. -/
@[instance_reducible] private noncomputable def sectionsAlgebra (f : C ⟶ Spec (.of k))
    (U : C.Opens) : Algebra k Γ(C, U) :=
  ((C.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom.comp (globalScalarMap f)).toAlgebra

include hf in
private theorem isScalarTower_sectionsAlgebra (U : C.Opens) [Nonempty U] :
    let := sectionsAlgebra f U
    IsScalarTower k Γ(C, U) C.functionField := by
  let := sectionsAlgebra f U
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  rw [hf c]
  exact (C.presheaf.germ_res_apply (homOfLE le_top : U ⟶ ⊤) _ _ _).symm

omit [IsIntegral C] [Algebra k C.functionField] in
private theorem finiteType_sectionsAlgebra [LocallyOfFiniteType f] {U : C.Opens}
    (hU : IsAffineOpen U) :
    let := sectionsAlgebra f U
    Algebra.FiniteType k Γ(C, U) := by
  let := sectionsAlgebra f U
  have h1 := f.finiteType_appLE (isAffineOpen_top _) hU (by simp)
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2
  exact h1.comp h2

/-- On an integral scheme locally of finite type over a field `k` and of Krull dimension at most
one, the quotient of a local ring by the multiples of a nonzero element is finite-dimensional over
`k`. -/
theorem finiteDimensional_quotient_localRings [LocallyOfFiniteType f]
    (hdim : topologicalKrullDim C ≤ 1) (x : C) (b : localRings hf x) (hb : b ≠ 0) :
    FiniteDimensional k (localRings hf x ⧸ LinearMap.range (LinearMap.mulLeft k b)) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let := sectionsAlgebra f U
  have := isScalarTower_sectionsAlgebra hf U
  have := finiteType_sectionsAlgebra (f := f) hU
  have := krullDimLE_one_of_isAffineOpen hdim hU
  have := functionField_isFractionRing_of_isAffineOpen C U hU
  exact KrullDimensionOne.finite_quotient_range_mulLeft (A := Γ(C, U))
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal (localRings hf x)
      (fun g ↦ mem_localRings_iff_of_isAffineOpen hf hU ⟨x, hxU⟩) b hb

private theorem primeIdealOf_ne_bot {U : C.Opens} (hU : IsAffineOpen U) [Nonempty U] (x : U)
    (hx : (x : C) ≠ genericPoint C) : (hU.primeIdealOf x).asIdeal ≠ ⊥ := by
  intro h
  apply hx
  have hη : genericPoint C ∈ U :=
    ((genericPoint_spec C).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have h1 : hU.primeIdealOf ⟨genericPoint C, hη⟩ = genericPoint (Spec Γ(C, U)) :=
    hU.primeIdealOf_genericPoint
  rw [genericPoint_eq_bot_of_affine] at h1
  have h2 : hU.primeIdealOf x = hU.primeIdealOf ⟨genericPoint C, hη⟩ := by
    rw [h1]
    exact PrimeSpectrum.ext h
  rw [← hU.fromSpec_primeIdealOf x, h2, hU.fromSpec_primeIdealOf]

/-- The stalk at a point is isomorphic to its image in the function field. -/
private noncomputable def stalkEquiv (y : C) :
    C.presheaf.stalk y ≃+* (localRings hf y).toSubring :=
  RingEquiv.ofBijective ((algebraMap (C.presheaf.stalk y) C.functionField).codRestrict
    (localRings hf y).toSubring fun s ↦ ⟨s, rfl⟩)
    ⟨fun _ _ h ↦ IsFractionRing.injective _ C.functionField (congrArg Subtype.val h),
      fun ⟨_, s, hs⟩ ↦ ⟨s, Subtype.ext hs⟩⟩

/-- Let `U` be a nonempty affine open and `t` a nonzero rational function such that every valuation
ring of the function field containing `k` and `t` contains the functions on `U`. Then at each point
outside `U`, all large powers of `t⁻¹` and no positive power of `t` lie in the local ring. -/
private theorem exists_forall_inv_pow_mem [IsLocallyNoetherian C]
    (hdim : topologicalKrullDim C ≤ 1) [IsSeparated f] {U : C.Opens} (hU : IsAffineOpen U)
    [Nonempty U] {t : C.functionField} (ht0 : t ≠ 0)
    (hint : ∀ V : ValuationSubring C.functionField, t ∈ V →
      (∀ c : k, algebraMap k C.functionField c ∈ V) →
        ∀ a : Γ(C, U), algebraMap _ C.functionField a ∈ V)
    (y : C) (hy : y ∉ U) :
    (∃ M : ℕ, ∀ l ≥ M, t⁻¹ ^ l ∈ localRings hf y) ∧ ∀ l : ℕ, 0 < l → t ^ l ∉ localRings hf y := by
  let R := (localRings hf y).toSubring
  let e := stalkEquiv hf y
  have : IsLocalRing R := e.isLocalRing
  have : IsNoetherianRing R := isNoetherianRing_of_ringEquiv _ e
  have : Ring.KrullDimLE 1 R := by
    have := Internal.krullDimLE_one_stalk hdim y
    rw [Ring.krullDimLE_iff] at this ⊢
    rwa [← ringKrullDim_eq_of_ringEquiv e]
  have : IsFractionRing R C.functionField :=
    IsFractionRing.of_ringEquiv_left (e.symm : R ≃+* C.presheaf.stalk y)
      fun r ↦ (congrArg Subtype.val (e.apply_symm_apply r)).symm
  have key : ∀ V : ValuationSubring C.functionField, R ≤ V.toSubring →
      (∀ r ∈ maximalIdeal R, (r : C.functionField) ∈ V.nonunits) → t ∉ V := by
    intro V hV hV' ht
    refine hy (mem_of_valuationSubring f V y (fun s ↦ hV (e s).2) (fun s hs ↦ ?_) U hU
      (hint V ht fun c ↦ hV ((localRings hf y).algebraMap_mem c)))
    by_contra hs'
    have h1 : e s ∈ maximalIdeal R := fun h ↦ hs' (by simpa using h)
    exact (ValuationSubring.coe_mem_nonunits_iff (a := ⟨_, hV (e s).2⟩)).mp (hV' _ h1) hs
  refine ⟨KrullDimensionOne.exists_forall_inv_pow_mem R ht0 key, fun l hl hmem ↦ ?_⟩
  obtain ⟨V, hV, hV'⟩ := Ideal.image_subset_nonunits_valuationSubring (maximalIdeal R)
    (maximalIdeal.isMaximal R).ne_top
  refine key V hV (fun r hr ↦ hV' ⟨r, hr, rfl⟩) ?_
  rcases V.mem_or_inv_mem t with h | h
  · exact h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    have : t = t ^ (m + 1) * t⁻¹ ^ m := by
      rw [pow_succ, inv_pow]
      field_simp
    rw [this]
    exact mul_mem (hV hmem) (pow_mem h _)

/-- On an affine open, a family of rational functions that are regular at almost all points is
approximated by one rational function, up to functions regular at each point. -/
private theorem exists_forall_sub_mem_localRings {U : C.Opens} (hU : IsAffineOpen U) [Nonempty U]
    [IsFractionRing Γ(C, U) C.functionField] [IsNoetherianRing Γ(C, U)]
    [Ring.KrullDimLE 1 Γ(C, U)] (α : C → C.functionField)
    (hα : {x | α x ∉ localRings hf x}.Finite) :
    ∃ g, ∀ x ∈ U, α x - g ∈ localRings hf x := by
  have hinj : Function.Injective hU.fromSpec := hU.fromSpec.isOpenEmbedding.injective
  have hmem : ∀ p : PrimeSpectrum Γ(C, U), hU.fromSpec p ∈ U := fun p ↦ by
    have : hU.fromSpec p ∈ Set.range hU.fromSpec := ⟨p, rfl⟩
    rwa [hU.range_fromSpec] at this
  have hpt : ∀ p : PrimeSpectrum Γ(C, U), hU.primeIdealOf ⟨hU.fromSpec p, hmem p⟩ = p :=
    fun p ↦ hinj (hU.fromSpec_primeIdealOf ⟨hU.fromSpec p, hmem p⟩)
  have hloc : ∀ (p : PrimeSpectrum Γ(C, U)) (g : C.functionField),
      g ∈ localRings hf (hU.fromSpec p) ↔ g ∈ Localization.subalgebra.ofField C.functionField
        p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors := by
    intro p g
    have h := mem_localRings_iff_of_isAffineOpen hf hU ⟨hU.fromSpec p, hmem p⟩ (g := g)
    simp only [hpt p] at h
    exact h
  obtain ⟨g, hg⟩ := KrullDimensionOne.exists_forall_sub_mem_ofField (A := Γ(C, U))
    (fun p ↦ α (hU.fromSpec p)) ((hα.preimage hinj.injOn).subset fun p hp hp' ↦
      hp ((hloc p _).mp hp'))
  refine ⟨g, fun y hy ↦ ?_⟩
  have h := (hloc _ _).mpr (hg (hU.primeIdealOf ⟨y, hy⟩))
  rwa [hU.fromSpec_primeIdealOf ⟨y, hy⟩] at h

open Polynomial in
/-- If a `k`-algebra `A` maps to a field `K` and `φ : k[X] → A` is integral, then a valuation ring
of `K` containing `k` and the image of `X` contains the image of `A`. -/
private theorem algebraMap_mem_valuationSubring {A K : Type*} [CommRing A] [Algebra k A] [Field K]
    [Algebra A K] [Algebra k K] [IsScalarTower k A K] {φ : k[X] →ₐ[k] A} (hφ : φ.IsIntegral)
    (V : ValuationSubring K) (hX : algebraMap A K (φ X) ∈ V) (hk : ∀ c : k, algebraMap k K c ∈ V)
    (a : A) : algebraMap A K a ∈ V := by
  have hmem : ∀ p : k[X], algebraMap A K (φ p) ∈ V := by
    intro p
    induction p using Polynomial.induction_on with
    | C c =>
      have : algebraMap A K (φ (Polynomial.C c)) = algebraMap k K c := by
        rw [← Polynomial.algebraMap_eq, φ.commutes, ← IsScalarTower.algebraMap_apply]
      exact this ▸ hk c
    | add p q hp hq =>
      rw [map_add, map_add]
      exact add_mem hp hq
    | monomial n c h =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      exact mul_mem h hX
  let ψ : k[X] →+* V := ((algebraMap A K).comp φ.toRingHom).codRestrict V.toSubring hmem
  obtain ⟨p, hp, hpa⟩ := hφ a
  have h1 : IsIntegral V (algebraMap A K a) := by
    refine ⟨p.map ψ, hp.map _, ?_⟩
    rw [eval₂_map]
    change eval₂ ((algebraMap A K).comp φ.toRingHom) _ p = 0
    rw [← hom_eval₂, hpa, map_zero]
  obtain ⟨v, hv⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  exact hv ▸ v.2

open Polynomial in
/-- If `A` is integral over the image of `φ : k[X] → A`, it is integral over the image of
`k[X ^ M]`, for every `M > 0`. -/
private theorem isIntegral_comp_expand {A : Type*} [CommRing A] [Algebra k A] {φ : k[X] →ₐ[k] A}
    (hφ : φ.IsIntegral) {M : ℕ} (hM : 0 < M) : (φ.comp (expand k M)).IsIntegral := by
  refine RingHom.IsIntegral.trans (expand k M).toRingHom φ.toRingHom (fun p ↦ ?_) hφ
  have hX : (expand k M).toRingHom.IsIntegralElem (X : k[X]) :=
    ⟨X ^ M - C X, monic_X_pow_sub_C _ hM.ne', by simp⟩
  induction p using Polynomial.induction_on with
  | C a => simpa using (expand k M).toRingHom.isIntegralElem_map (x := C a)
  | add p q hp hq => exact hp.add _ hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    exact h.mul _ hX

open Polynomial in
/-- Every point other than the generic point lies in a chart of the family of local rings. -/
private theorem exists_isChart [IsLocallyNoetherian C] [NoetherianSpace C]
    (hdim : topologicalKrullDim C ≤ 1) [IsSeparated f] [LocallyOfFiniteType f] (x : C)
    (hx : x ≠ genericPoint C) :
    ∃ (U : Set C) (t : C.functionField), x ∈ U ∧ IsChart (localRings hf) U t := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let := sectionsAlgebra f U
  have := isScalarTower_sectionsAlgebra hf U
  have := finiteType_sectionsAlgebra (f := f) hU
  have := krullDimLE_one_of_isAffineOpen hdim hU
  have : IsNoetherianRing Γ(C, U) := Algebra.FiniteType.isNoetherianRing k _
  have := functionField_isFractionRing_of_isAffineOpen C U hU
  have hKinj : Function.Injective (algebraMap Γ(C, U) C.functionField) :=
    IsFractionRing.injective _ _
  have hfield : ¬ IsField Γ(C, U) := by
    intro h
    let := h.toField
    exact primeIdealOf_ne_bot hU ⟨x, hxU⟩ hx
      ((Ideal.eq_bot_or_top _).resolve_right (hU.primeIdealOf ⟨x, hxU⟩).isPrime.ne_top)
  -- the coordinate ring is integral over a polynomial ring in one variable
  obtain ⟨φ₀, hinj₀, hint₀⟩ :=
    KrullDimensionOne.exists_injective_isIntegral_polynomial k Γ(C, U) hfield
  have ht₀ : algebraMap Γ(C, U) C.functionField (φ₀ X) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff, map_eq_zero_iff _ hinj₀]
    exact X_ne_zero
  have hcompl : ((U : Set C)ᶜ).Finite := finite_compl_opens hdim U ⟨x, hxU⟩
  have hpole := fun y (hy : y ∉ U) ↦ exists_forall_inv_pow_mem hf hdim hU ht₀
    (fun V hV hk ↦ algebraMap_mem_valuationSubring hint₀ V hV hk) y hy
  -- a power of the variable has its inverse in the local rings outside the open subset
  choose! M hM using fun y (hy : y ∉ U) ↦ (hpole y hy).1
  set M₀ := hcompl.toFinset.sup M + 1 with hM₀
  let φ : k[X] →ₐ[k] Γ(C, U) := φ₀.comp (expand k M₀)
  have hφ : φ.IsIntegral := isIntegral_comp_expand hint₀ (Nat.succ_pos _)
  have hφinj : Function.Injective φ := hinj₀.comp (expand_injective (Nat.succ_pos _))
  set t := algebraMap Γ(C, U) C.functionField (φ X) with ht
  have htpow : t = algebraMap Γ(C, U) C.functionField (φ₀ X) ^ M₀ := by
    rw [ht, ← map_pow, ← map_pow]
    simp [φ]
  have haeval : ∀ p : k[X], aeval t p = algebraMap Γ(C, U) C.functionField (φ p) := by
    intro p
    have h := aeval_algHom_apply ((IsScalarTower.toAlgHom k Γ(C, U) C.functionField).comp φ) X p
    rwa [aeval_X_left_apply] at h
  have hdvd : ∀ b : Γ(C, U), b ≠ 0 → ∃ p : k[X], p ≠ 0 ∧ b ∣ φ p := by
    intro b hb
    let := φ.toRingHom.toAlgebra
    have h1 : IsAlgebraic k[X] b := (show IsIntegral k[X] b from hφ b).isAlgebraic
    exact h1.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hb)
  refine ⟨U, t, hxU, hcompl, fun y hy ↦ mem_localRings_of_mem hf hy _, fun y hy ↦ ?_,
    exists_forall_sub_mem_localRings hf hU, ?_, ?_⟩
  · rw [htpow]
    refine ⟨?_, (hpole y hy).2 _ (Nat.succ_pos _)⟩
    rw [← inv_pow]
    exact hM y hy _ ((Finset.le_sup (f := M) (by simpa using hy)).trans (Nat.le_succ _))
  · let := φ.toRingHom.toAlgebra
    have : IsScalarTower k k[X] Γ(C, U) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
    have : Algebra.IsIntegral k[X] Γ(C, U) := ⟨hφ⟩
    have : Algebra.FiniteType k[X] Γ(C, U) :=
      Algebra.FiniteType.of_restrictScalars_finiteType k k[X] Γ(C, U)
    have : Module.Finite k[X] Γ(C, U) := Algebra.IsIntegral.finite
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k[X]) (M := Γ(C, U))
    classical
    refine ⟨s.image (algebraMap Γ(C, U) C.functionField), ?_, fun g ↦ ?_⟩
    · intro e he y hy
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp he
      exact mem_localRings_of_mem hf hy a
    · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(C, U)) g
      obtain ⟨p, hp, b', hb'⟩ := hdvd b (nonZeroDivisors.ne_zero hb)
      have h1 : a * b' ∈ Submodule.span k[X] (s : Set Γ(C, U)) := hs ▸ Submodule.mem_top
      obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp h1
      refine ⟨p, hp, fun e ↦ c (Function.invFun (algebraMap Γ(C, U) C.functionField) e), ?_⟩
      rw [Finset.sum_image hKinj.injOn, haeval, hb', map_mul]
      have hb0 : algebraMap Γ(C, U) C.functionField b ≠ 0 := by
        rw [Ne, IsFractionRing.to_map_eq_zero_iff]
        exact nonZeroDivisors.ne_zero hb
      have h2 := congrArg (algebraMap Γ(C, U) C.functionField) hc
      rw [map_sum, map_mul] at h2
      rw [mul_right_comm, mul_div_cancel₀ _ hb0, ← h2]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      beta_reduce
      rw [Function.leftInverse_invFun hKinj e, haeval, ← map_mul]
      rfl
  · intro y hy htop
    have hyη : y ≠ genericPoint C := by
      rintro rfl
      exact htop (localRings_genericPoint hf)
    set P := hU.primeIdealOf ⟨y, hy⟩ with hP
    obtain ⟨b, hbP, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (primeIdealOf_ne_bot hU ⟨y, hy⟩ hyη)
    obtain ⟨p, hp, hbp⟩ := hdvd b hb
    have hpP : φ p ∈ P.asIdeal := Ideal.mem_of_dvd _ hbp hbP
    refine ⟨p, ?_, ?_⟩
    · by_contra h0
      obtain ⟨c, rfl⟩ : ∃ c, p = Polynomial.C c := ⟨_, eq_C_of_natDegree_eq_zero (by omega)⟩
      have hc : c ≠ 0 := by
        rintro rfl
        simp at hp
      have : IsUnit (φ (Polynomial.C c)) := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).map φ
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hpP this)
    · rw [haeval, mem_localRings_iff_of_isAffineOpen hf hU ⟨y, hy⟩,
        KrullDimensionOne.mem_ofField_iff]
      rintro ⟨c, d, hd, hcd⟩
      have h0 : algebraMap Γ(C, U) C.functionField (φ p) ≠ 0 := by
        rw [Ne, IsFractionRing.to_map_eq_zero_iff, map_eq_zero_iff _ hφinj]
        exact hp
      refine hd ?_
      have h1 : d = c * φ p := by
        apply hKinj
        rw [map_mul, ← hcd]
        field_simp
      rw [h1]
      exact Ideal.mul_mem_left _ _ hpP

/-- On an integral Noetherian scheme, separated and of finite type over a field `k` and of Krull
dimension at most one, the adeles modulo the constant adeles and the families of elements of the
local rings form a finite-dimensional space over `k`. -/
theorem finiteDimensional_coker_localRings [IsNoetherian C] [IsSeparated f]
    [LocallyOfFiniteType f] (hdim : topologicalKrullDim C ≤ 1) :
    FiniteDimensional k ((adeles (localRings hf) ⧸ LinearMap.range
      (constants (finite_notMem_localRings hf hdim)).toLinearMap) ⧸
        LinearMap.range (adelicMap (finite_notMem_localRings hf hdim) 1)) :=
  (isLocalFamily_localRings hf hdim).finiteDimensional_coker _ fun x hx ↦
    exists_isChart hf hdim x fun h ↦ hx (h ▸ localRings_genericPoint hf)

end CurveAdeles
