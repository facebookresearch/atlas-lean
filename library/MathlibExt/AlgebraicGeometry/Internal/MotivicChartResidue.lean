/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicLocal
public import MathlibExt.AlgebraicGeometry.Internal.MotivicRatioChart
public import Mathlib.RingTheory.Localization.AsSubring

/-!
# Residue fields of prime divisors on an affine chart

We use one common fraction field for different affine models. The prime of a chart identifies
both the units of its valuation ring and the residue field, including its base field structure.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal

variable {R K k : Type} [CommRing R] [IsDomain R] [Field K] [Field k]
    [Algebra R K] [IsFractionRing R K] {p : Ideal R} [p.IsPrime] {V : ValuationSubring K}

/-- The valuation ring is precisely the affine local ring at `p`. -/
def LocalAt (p : Ideal R) (V : ValuationSubring K) : Prop :=
  ∀ z : K, z ∈ V ↔ ∃ a b : R, b ∉ p ∧ z * algebraMap R K b = algebraMap R K a

/-- The residue field of a valuation with any induced base algebra structure has type `L`. -/
def ResidueIs (k : Type) [Field k] [Algebra k K] (V : ValuationSubring K)
    (L : Type) [Field L] [Algebra k L] : Prop :=
  ∀ h : ∀ a : k, algebraMap k K a ∈ V,
    letI : Algebra k V := ((algebraMap k K).codRestrict V.toSubring h).toAlgebra
    Nonempty (IsLocalRing.ResidueField V ≃ₐ[k] L)

omit [IsDomain R] [IsFractionRing R K] in
/-- A valuation given by a localization at a height-one prime is divisorial. -/
private theorem LocalAt.divisor (h : LocalAt p V) (hp : p.height = 1) :
    AffineDivisor (algebraMap R K) V := ⟨p, inferInstance, hp, h⟩

/-- The fraction field contains a valuation ring for each prime with a valuation localization. -/
private theorem exists_localAt (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] [ValuationRing (Localization.AtPrime p)] :
    ∃ V : ValuationSubring K, LocalAt p V := by
  let A := Localization.AtPrime p
  let j := Localization.mapToFractionRing K p.primeCompl A p.primeCompl_le_nonZeroDivisors
  let alg : Algebra A K := j.toRingHom.toAlgebra
  have tower : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  have frac : IsFractionRing A K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl A K
  have hval (z : K) : z ∈ j.toRingHom.range ∨ z⁻¹ ∈ j.toRingHom.range := by
    rcases ValuationRing.isInteger_or_isInteger A z with ⟨a, he⟩ | ⟨a, he⟩
    · exact Or.inl ⟨a, he⟩
    · exact Or.inr ⟨a, he⟩
  exact ⟨ValuationSubring.ofSubring _ hval,
    local_range p A (algebraMap R K) j.toRingHom j.commutes⟩

omit [IsDomain R] in
/-- A chart function is a unit at `p` exactly when it is outside `p`. -/
theorem LocalAt.unit_iff (h : LocalAt p V) (a : R) :
    UnitAt V (algebraMap R K a) ↔ a ∉ p := by
  have hne (r : R) (hr : r ∉ p) : algebraMap R K r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr fun e => hr (e.symm ▸ p.zero_mem)
  constructor
  · rintro ⟨ha, _, ha'⟩ hpa
    obtain ⟨b, c, hc, he⟩ := (h _).mp ha'
    have hc' : c = a * b := by
      apply IsFractionRing.injective R K
      rw [map_mul, ← he, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    exact hc (hc'.symm ▸ p.mul_mem_right b hpa)
  · intro ha
    have h1 : (1 : R) ∉ p := Ideal.IsPrime.one_notMem inferInstance
    exact ⟨hne a ha, (h _).mpr ⟨a, 1, h1, by rw [map_one, mul_one]⟩,
      (h _).mpr ⟨1, a, ha, by rw [map_one, inv_mul_cancel₀ (hne a ha)]⟩⟩

omit [IsDomain R] in
/-- The residue of the embedded local ring agrees with the residue at its centre over `k`. -/
theorem LocalAt.residue (k : Type) [Field k] [Algebra k R] [Algebra k K] [IsScalarTower k R K]
    (h : LocalAt p V) : ResidueIs k V p.ResidueField := by
  intro hV
  let α : Algebra k V := ((algebraMap k K).codRestrict V.toSubring hV).toAlgebra
  have hm (r : R) : algebraMap R K r ∈ V := (h _).mpr
    ⟨r, 1, Ideal.IsPrime.one_notMem inferInstance, by rw [map_one, mul_one]⟩
  let β : Algebra R V := ((algebraMap R K).codRestrict V.toSubring hm).toAlgebra
  have htt : IsScalarTower k R V := IsScalarTower.of_algebraMap_eq fun a =>
    Subtype.ext (IsScalarTower.algebraMap_apply k R K a)
  have hl : IsLocalization.AtPrime V p := by
    refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
    · intro b
      exact unitAt_iff.mp ((h.unit_iff b).mpr b.2)
    · intro z
      obtain ⟨a, b, hb, he⟩ := (h z).mp z.2
      exact ⟨⟨a, b, hb⟩, Subtype.ext he⟩
    · intro a b hab
      have he : a = b := IsFractionRing.injective R K (congrArg Subtype.val hab)
      exact ⟨1, by rw [he]⟩
  let e := (IsLocalization.algEquiv p.primeCompl V (Localization.AtPrime p)).restrictScalars k
  refine ⟨AlgEquiv.ofRingEquiv (f := IsLocalRing.ResidueField.mapEquiv e.toRingEquiv) fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply k V (IsLocalRing.ResidueField V),
    IsScalarTower.algebraMap_apply k (Localization.AtPrime p) p.ResidueField]
  simp [IsLocalRing.ResidueField.algebraMap_eq]

section Compare

variable {L M : Type} [Field L] [Field M] [Algebra k K] [Algebra k L] [Algebra k M]
    {W : ValuationSubring K}

/-- Transport a residue description along an isomorphism of its model field. -/
private theorem ResidueIs.trans (h : ResidueIs k V L) (e : L ≃ₐ[k] M) : ResidueIs k V M := by
  intro hV
  let alg := ((algebraMap k K).codRestrict V.toSubring hV).toAlgebra
  obtain ⟨i⟩ := h hV
  exact ⟨i.trans e⟩

/-- Given `ResidueIs k V L` and `ResidueIs k W M` with `L` and `M` not isomorphic over `k`,
the residue fields are not isomorphic over `k` whenever both valuation rings contain its image. -/
theorem ResidueIs.distinct (h : ResidueIs k V L) (h' : ResidueIs k W M)
    (hne : ¬ Nonempty (L ≃ₐ[k] M)) : DistinctResidues k V W := by
  intro hv hw he
  let algV := ((algebraMap k K).codRestrict V.toSubring hv).toAlgebra
  let algW := ((algebraMap k K).codRestrict W.toSubring hw).toAlgebra
  obtain ⟨i⟩ := h hv
  obtain ⟨j⟩ := h' hw
  obtain ⟨e⟩ := he
  exact hne ⟨(i.symm.trans e).trans j⟩

end Compare

section Exceptional

open Polynomial

variable {f g : R} [IsGCDMonoid R] [IsNoetherianRing R]

/-- The total ring of fractions of the affine line over the subscheme defined by `p`. -/
abbrev RuledField (p : Ideal R) := FractionRing ((R ⧸ p)[X])

/-- For relatively prime `f,g` with `f ≠ 0` in a Noetherian GCD domain, a prime satisfying
`GenericComponent f g p` gives a ratio-chart divisor of residue type `RuledField p`. The two unit
tests are reduction modulo `p` on coefficients and on polynomials in the ratio. -/
theorem exists_ratio_divisor (k K : Type) [Field k] [Field K] [Algebra k R]
    [Algebra R K] [IsFractionRing R K] [Algebra k K] [IsScalarTower k R K]
    (h : IsRelPrime f g) (hf : f ≠ 0) (hp : GenericComponent f g p) :
    let i := algebraMap R K
    let l := i g / i f
    ∃ V : ValuationSubring K,
      AffineDivisor (algebraMap (ratioChart K f g) K) V ∧
      ResidueIs k V (RuledField p) ∧
      (∀ a : R, UnitAt V (i a) ↔ a ∉ p) ∧
      (∀ t : R[X], UnitAt V (aeval l t) ↔ t.map (Ideal.Quotient.mk p) ≠ 0) := by
  intro i l
  let A := ratioChart K f g
  let Q := p.map (algebraMap R A)
  obtain ⟨hQ, ht, hdvr, ⟨e⟩, hmem⟩ := ratioChart_component K h hf hp
  obtain ⟨V, hv⟩ := exists_localAt K Q
  have hev (t : R[X]) : UnitAt V (aeval l t) ↔ t.map (Ideal.Quotient.mk p) ≠ 0 := by
    change UnitAt V (algebraMap A K (ratioEval K f g t)) ↔ _
    rw [hv.unit_iff, hmem]
  refine ⟨V, hv.divisor ht, (hv.residue k).trans (e.restrictScalars k), ?_, hev⟩
  intro a
  simpa only [aeval_C, map_C, C_eq_zero, ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hev (C a)

/-- For relatively prime `f,g` with `f ≠ 0` in a Noetherian GCD domain, if `(f,g)` is prime, every
ratio-chart divisor on `f = 0` has residue type `RuledField (Ideal.span {f,g})`. -/
theorem ratio_divisor_residue (k : Type) [Field k] [Algebra k R] [Algebra k K]
    [IsScalarTower k R K] (h : IsRelPrime f g) (hf : f ≠ 0)
    [(Ideal.span {f, g}).IsPrime]
    (hv : AffineDivisor (algebraMap (ratioChart K f g) K) V)
    (hn : ¬ UnitAt V (algebraMap R K f)) : ResidueIs k V (RuledField (Ideal.span {f, g})) := by
  let A := ratioChart K f g
  let i := algebraMap R A
  let p := Ideal.span ({f, g} : Set R)
  let Q := p.map i
  have hp : GenericComponent f g p := ⟨le_rfl, fun a ha =>
    ⟨1, Ideal.IsPrime.one_notMem inferInstance, by rw [one_mul]; exact ha⟩⟩
  obtain ⟨hQ, ht, _, ⟨e⟩, _⟩ := ratioChart_component K h hf hp
  obtain ⟨P, hP, ht', hV⟩ := hv
  have hV' : LocalAt P V := hV
  have hfp : i f ∈ P := by
    by_contra hh
    exact hn ((hV'.unit_iff (i f)).mpr hh)
  have hgp : i g ∈ P := by
    have hdiv : i g = i f * ratioEval K f g X := by
      apply Subtype.ext
      change algebraMap R K g = algebraMap R K f * aeval (algebraMap R K g / algebraMap R K f) X
      rw [aeval_X, mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf)]
    rw [hdiv]
    exact P.mul_mem_right _ hfp
  have hle : Q ≤ P := by
    rw [show Q = _ from rfl, Ideal.map_le_iff_le_comap, show p = _ from rfl,
      Ideal.span_le, Set.pair_subset_iff]
    exact ⟨hfp, hgp⟩
  have heq : Q = P := hle.eq_or_lt.resolve_right fun hlt => by
    have hi := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [show Q.height = 1 from ht, ht'] at hi
    exact absurd hi (by norm_num)
  have hloc : LocalAt Q V := heq.symm ▸ hV'
  exact (hloc.residue k).trans (e.restrictScalars k)

end Exceptional

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal
