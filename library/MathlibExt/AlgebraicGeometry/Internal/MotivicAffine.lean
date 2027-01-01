/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Affine tests for divisorial valuations

A valuation subring of the fraction field of an affine domain occurs at a codimension-one
point exactly when it consists of the fractions whose denominator can be chosen outside a
fixed prime of height one. This formulation applies to two systems of coordinates in one
field, without introducing a scheme morphism between the two affine spaces.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal

open CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {R K : Type} [CommRing R] [Field K]

/-- The given valuation subring is the localization of the specified chart at a prime divisor. -/
def AffineDivisor (i : R →+* K) (v : ValuationSubring K) : Prop :=
  ∃ p : Ideal R, p.IsPrime ∧ p.height = 1 ∧
    ∀ z : K, z ∈ v ↔ ∃ a b : R, b ∉ p ∧ z * i b = i a

/-- The regular functions of an affine chart belong to every local ring of that chart. -/
theorem AffineDivisor.mem {i : R →+* K} {v : ValuationSubring K} (h : AffineDivisor i v)
    (r : R) : i r ∈ v := by
  obtain ⟨p, hp, _, hv⟩ := h
  exact (hv _).mpr ⟨r, 1, hp.one_notMem, by rw [map_one, mul_one]⟩

/-- The residue fields with their induced base structures admit no algebra isomorphism. -/
def DistinctResidues (k : Type) [Field k] [Algebra k K] (v w : ValuationSubring K) : Prop :=
  ∀ (hv : ∀ a : k, algebraMap k K a ∈ v) (hw : ∀ a : k, algebraMap k K a ∈ w),
    letI : Algebra k v := ((algebraMap k K).codRestrict v.toSubring hv).toAlgebra
    letI : Algebra k w := ((algebraMap k K).codRestrict w.toSubring hw).toAlgebra
    ¬ Nonempty (IsLocalRing.ResidueField v ≃ₐ[k] IsLocalRing.ResidueField w)

/-- A contracted divisor whose residue field is not `k`-isomorphic to that of any extracted
divisor, for the induced `k`-algebra structures whenever defined. -/
def AffineDefect {k : Type} [Field k] [Algebra k K] (i : R →+* K) (e : K ≃ₐ[k] K) : Prop :=
  ∃ v : ValuationSubring K, AffineDivisor i v ∧
    ¬ AffineDivisor i (v.comap e.toRingEquiv.toRingHom) ∧
    ∀ w : ValuationSubring K, AffineDivisor i w →
      ¬ AffineDivisor i (w.comap e.symm.toRingEquiv.toRingHom) → DistinctResidues k v w

section Transport

variable {k L : Type} [Field k] [Field L] [Algebra k K] [Algebra k L]

/-- Pulling a valuation back is the same divisor test as changing the coordinate map. -/
theorem affineDivisor_comap (i : R →+* K) (j : K ≃ₐ[k] L) (v : ValuationSubring L) :
    AffineDivisor i (v.comap j.toRingEquiv.toRingHom) ↔
      AffineDivisor (j.toRingEquiv.toRingHom.comp i) v := by
  unfold AffineDivisor
  refine exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [j.surjective.forall]
  refine forall_congr' fun z => iff_congr Iff.rfl (exists_congr fun a => exists_congr fun b =>
    and_congr_right fun _ => ?_)
  change z * i b = i a ↔ j z * j (i b) = j (i a)
  rw [← map_mul, j.injective.eq_iff]

private def residueComap (j : K ≃ₐ[k] L) (v : ValuationSubring L)
    (h : ∀ a : k, algebraMap k L a ∈ v)
    (h' : ∀ a : k, algebraMap k K a ∈ v.comap j.toRingEquiv.toRingHom) :
    let w := v.comap j.toRingEquiv.toRingHom
    letI : Algebra k v := ((algebraMap k L).codRestrict v.toSubring h).toAlgebra
    letI : Algebra k w := ((algebraMap k K).codRestrict w.toSubring h').toAlgebra
    IsLocalRing.ResidueField w ≃ₐ[k] IsLocalRing.ResidueField v := by
  intro w
  let kv : Algebra k v := ((algebraMap k L).codRestrict v.toSubring h).toAlgebra
  let kw : Algebra k w := ((algebraMap k K).codRestrict w.toSubring h').toAlgebra
  let f : w →+* v := j.toRingEquiv.toRingHom.restrict _ v fun _ hx => hx
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ hxy => Subtype.ext (j.injective (congrArg Subtype.val hxy)), fun y => ?_⟩
    obtain ⟨x, hx⟩ := j.surjective y.1
    exact ⟨⟨x, show j x ∈ v from hx ▸ y.2⟩, Subtype.ext hx⟩
  let g : w ≃ₐ[k] v := AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective f hf)
    fun a => Subtype.ext (j.commutes a)
  refine AlgEquiv.ofRingEquiv (f := IsLocalRing.ResidueField.mapEquiv g.toRingEquiv) fun a => ?_
  rw [IsScalarTower.algebraMap_apply k w (IsLocalRing.ResidueField w),
    IsScalarTower.algebraMap_apply k v (IsLocalRing.ResidueField v)]
  simp [IsLocalRing.ResidueField.algebraMap_eq]

/-- Independent changes of ambient coordinates preserve distinctness of residue fields. -/
theorem DistinctResidues.comap {v w : ValuationSubring L} (h : DistinctResidues k v w)
    (j j' : K ≃ₐ[k] L) : DistinctResidues k (v.comap j.toRingEquiv.toRingHom)
      (w.comap j'.toRingEquiv.toRingHom) := by
  intro hkv hkw hiso
  have hvk : ∀ a : k, algebraMap k L a ∈ v := fun a => by
    rw [← j.commutes]; exact hkv a
  have hwk : ∀ a : k, algebraMap k L a ∈ w := fun a => by
    rw [← j'.commutes]; exact hkw a
  apply h hvk hwk
  let kv : Algebra k v := ((algebraMap k L).codRestrict v.toSubring hvk).toAlgebra
  let kw : Algebra k w := ((algebraMap k L).codRestrict w.toSubring hwk).toAlgebra
  let kv' : Algebra k (v.comap j.toRingEquiv.toRingHom) :=
    ((algebraMap k K).codRestrict (v.comap j.toRingEquiv.toRingHom).toSubring hkv).toAlgebra
  let kw' : Algebra k (w.comap j'.toRingEquiv.toRingHom) :=
    ((algebraMap k K).codRestrict (w.comap j'.toRingEquiv.toRingHom).toSubring hkw).toAlgebra
  obtain ⟨u⟩ := hiso
  exact ⟨((residueComap j v hvk hkv).symm.trans u).trans (residueComap j' w hwk hkw)⟩

/-- Pullback along an algebra isomorphism and its inverse fixes the valuation ring. -/
theorem comap_symm_cancel (j : K ≃ₐ[k] L) (v : ValuationSubring K) :
    (v.comap j.symm.toRingEquiv.toRingHom).comap j.toRingEquiv.toRingHom = v :=
  congrArg v.comap j.toRingEquiv.symm_toRingHom_comp_toRingHom

private theorem comap_conj (j : K ≃ₐ[k] L) (e : L ≃ₐ[k] L) (v : ValuationSubring L) :
    (v.comap j.toRingEquiv.toRingHom).comap ((j.trans e).trans j.symm).toRingEquiv.toRingHom =
    (v.comap e.toRingEquiv.toRingHom).comap j.toRingEquiv.toRingHom := by
  ext x
  change j (j.symm (e (j x))) ∈ v ↔ e (j x) ∈ v
  rw [j.apply_symm_apply]

/-- A change of ambient field transports the residue obstruction by conjugation. -/
theorem AffineDefect.transport (i : R →+* K) (j : K ≃ₐ[k] L) (e : L ≃ₐ[k] L)
    (h : AffineDefect (j.toRingEquiv.toRingHom.comp i) e) :
    AffineDefect i ((j.trans e).trans j.symm) := by
  obtain ⟨v, hv, hne, ht⟩ := h
  refine ⟨v.comap j.toRingEquiv.toRingHom, (affineDivisor_comap i j v).mpr hv, ?_, ?_⟩
  · rw [comap_conj, affineDivisor_comap]
    exact hne
  intro w
  obtain ⟨w', rfl⟩ : ∃ w' : ValuationSubring L, w'.comap j.toRingEquiv.toRingHom = w := by
    exact ⟨w.comap j.symm.toRingEquiv.toRingHom, comap_symm_cancel j w⟩
  intro hw hwne
  have hw' := (affineDivisor_comap i j w').mp hw
  have hn : ¬ AffineDivisor (j.toRingEquiv.toRingHom.comp i)
      (w'.comap e.symm.toRingEquiv.toRingHom) := by
    rw [← affineDivisor_comap, ← comap_conj]
    exact hwne
  exact (ht w' hw' hn).comap j j

end Transport

/-- The image of the local ring consists of fractions with denominator outside the prime. -/
theorem local_range (p : Ideal R) [p.IsPrime] (A : Type) [CommRing A] [Algebra R A]
    [IsLocalization.AtPrime A p] (i : R →+* K) (j : A →+* K)
    (h : ∀ r, j (algebraMap R A r) = i r) (z : K) :
    z ∈ j.range ↔ ∃ a b : R, b ∉ p ∧ z * i b = i a := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj p.primeCompl x
    refine ⟨a, b, b.2, ?_⟩
    rw [← h, ← h, ← map_mul]
    exact congrArg j hx
  · rintro ⟨a, b, hb, hz⟩
    let t : p.primeCompl := ⟨b, hb⟩
    refine ⟨IsLocalization.mk' A a t, ?_⟩
    have hn : i b ≠ 0 := by
      rw [← h]
      exact ((IsLocalization.map_units A t).map j).ne_zero
    apply mul_right_cancel₀ hn
    rw [hz, ← h, ← h, ← map_mul]
    exact congrArg j (IsLocalization.mk'_spec A a t)

/-- The affine denominator test for a stalk in the function field. -/
theorem affine_stalk (R : CommRingCat.{0}) [IsDomain R] (p : Spec R)
    (z : (Spec R).functionField) :
    z ∈ (algebraMap ((Spec R).presheaf.stalk p) (Spec R).functionField).range ↔
      ∃ a b : R, b ∉ (show PrimeSpectrum R from p).asIdeal ∧
        z * algebraMap R (Spec R).functionField b = algebraMap R (Spec R).functionField a := by
  let x : PrimeSpectrum R := p
  let : Algebra R ((Spec R).presheaf.stalk p) := StructureSheaf.stalkAlgebra R x
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk p) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R x
  apply local_range x.asIdeal ((Spec R).presheaf.stalk p)
  intro r
  exact congrArg (fun f => f.hom r) (StructureSheaf.toStalk_stalkSpecializes
    (R := R) (x := genericPoint (Spec R)) (y := x) (genericPoint_specializes p))

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal
