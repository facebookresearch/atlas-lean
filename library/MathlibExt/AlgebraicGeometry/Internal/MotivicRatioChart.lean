/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# A chart of a blow-up in codimension two

For relatively prime `f,g` with `f ≠ 0` in a GCD domain, adjoin `g/f` in the fraction field. Modulo
an ideal containing `f,g`, the ratio becomes an indeterminate. In the Noetherian case we study the
divisor over a prime generically reduced component.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal

open Polynomial

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {f g : R}

/-- The affine chart with coordinate `g / f` in the fraction field `K`. -/
def ratioChart (K : Type*) [Field K] [Algebra R K] (f g : R) : Subalgebra R K :=
  (aeval (algebraMap R K g / algebraMap R K f) : R[X] →ₐ[R] K).range

private theorem ratio_relation [IsGCDMonoid R] (h : IsRelPrime f g) (hf : f ≠ 0)
    {p : R[X]} (hp : aeval (algebraMap R K g / algebraMap R K f) p = 0) :
    C f * X - C g ∣ p := by
  have hprim : (C f * X - C g).IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro d hd
    have hcoeff := (C_dvd_iff_dvd_coeff _ _).mp hd
    apply h
    · simpa using hcoeff 1
    · simpa using hcoeff 0
  apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := K)
  have hf' : algebraMap R K f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hf
  have he : (C f * X - C g).map (algebraMap R K) = C (algebraMap R K f) *
      (X - C (algebraMap R K g / algebraMap R K f)) := by
    rw [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, map_C, mul_sub, ← C_mul,
      mul_div_cancel₀ _ hf']
  rw [he]
  have hdvd : X - C (algebraMap R K g / algebraMap R K f) ∣ p.map (algebraMap R K) := by
    rwa [dvd_iff_isRoot, IsRoot.def, eval_map_algebraMap]
  have hu : C (algebraMap R K f) ∣ (1 : K[X]) := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hf')).dvd
  simpa only [one_mul] using mul_dvd_mul hu hdvd

/-- Evaluation at `g/f` with values in its affine chart. -/
def ratioEval (K : Type*) [Field K] [Algebra R K] (f g : R) : R[X] →ₐ[R] ratioChart K f g :=
  (aeval (algebraMap R K g / algebraMap R K f) : R[X] →ₐ[R] K).rangeRestrict

omit [IsDomain R] [IsFractionRing R K] in
/-- Every element of the affine modification is a polynomial in the ratio. -/
private theorem ratioEval_surjective (K : Type*) [Field K] [Algebra R K] (f g : R) :
    Function.Surjective (ratioEval K f g) :=
  (aeval (algebraMap R K g / algebraMap R K f) : R[X] →ₐ[R] K).rangeRestrict_surjective

/-- For relatively prime `f,g` with `f ≠ 0` in a GCD domain, reduction modulo an ideal `p`
containing both gives the polynomial ring over `R ⧸ p`, with the ratio as indeterminate. -/
private theorem ratioChart_reduction [IsGCDMonoid R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (h : IsRelPrime f g) (hf : f ≠ 0)
    {p : Ideal R} (hp : Ideal.span {f, g} ≤ p) :
    ∃ π : ratioChart K f g →ₐ[R] (R ⧸ p)[X], Function.Surjective π ∧
      RingHom.ker π = p.map (algebraMap R (ratioChart K f g)) ∧
      ∀ t : R[X], π (ratioEval K f g t) = t.map (Ideal.Quotient.mk p) := by
  let ev := ratioEval K f g
  let red := Polynomial.mapAlgHom (Ideal.Quotient.mkₐ R p)
  have he : RingHom.ker ev.toRingHom ≤ RingHom.ker red.toRingHom := by
    intro t ht
    have hzero : aeval (algebraMap R K g / algebraMap R K f) t = 0 :=
      congrArg Subtype.val (show ev t = 0 from ht)
    obtain ⟨u, rfl⟩ := ratio_relation h hf hzero
    change ((C f * X - C g) * u).map (Ideal.Quotient.mk p) = 0
    have h₁ : Ideal.Quotient.mk p f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hp (Ideal.subset_span (by simp)))
    have h₂ : Ideal.Quotient.mk p g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hp (Ideal.subset_span (by simp)))
    simp [h₁, h₂]
  let π := ev.liftOfSurjective (ratioEval_surjective K f g) red he
  have hπ (t : R[X]) : π (ev t) = t.map (Ideal.Quotient.mk p) :=
    AlgHom.liftOfSurjective_apply _ _ _ _ t
  refine ⟨π, ?_, ?_, hπ⟩
  · intro y
    obtain ⟨t, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective y
    exact ⟨ev t, hπ t⟩
  · have hcom : (RingHom.ker π).comap ev.toRingHom = p.map C := by
      have hker : RingHom.ker (mapRingHom (Ideal.Quotient.mk p)) = p.map C := by
        rw [ker_mapRingHom, Ideal.mk_ker]
      rw [← hker]
      ext t
      change π (ev t) = 0 ↔ t.map (Ideal.Quotient.mk p) = 0
      rw [hπ]
    rw [← Ideal.map_comap_of_surjective ev.toRingHom (ratioEval_surjective K f g)
      (RingHom.ker π), hcom, Ideal.map_map]
    have hC : ev.toRingHom.comp C = algebraMap R (ratioChart K f g) :=
      RingHom.ext fun a => ev.commutes a
    rw [hC]

/-- The ideal `(f,g)` is contained in `p` and agrees with `p` after clearing factors outside `p`;
for prime `p` this expresses generic reducedness. -/
def GenericComponent (f g : R) (p : Ideal R) : Prop :=
  Ideal.span {f, g} ≤ p ∧ ∀ a ∈ p, ∃ b ∉ p, b * a ∈ Ideal.span {f, g}

omit [IsDomain R] in
private theorem ratio_local_principal (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (hf : f ≠ 0) {p : Ideal R} (hp : GenericComponent f g p)
    (Q : Ideal (ratioChart K f g)) [Q.IsPrime]
    (hQ : Q = p.map (algebraMap R (ratioChart K f g))) (hunder : Q.under R = p) :
    let A := ratioChart K f g
    let L := Localization.AtPrime Q
    IsLocalRing.maximalIdeal L = Ideal.span {algebraMap A L (algebraMap R A f)} := by
  intro A L
  let i := algebraMap R A
  let j := algebraMap A L
  have hfg : i f ∣ i g := by
    refine ⟨ratioEval K f g X, Subtype.ext ?_⟩
    change algebraMap R K g = algebraMap R K f *
      aeval (algebraMap R K g / algebraMap R K f) X
    rw [aeval_X, mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf)]
  have hI : (Ideal.span {f, g}).map i = Ideal.span {i f} := by
    rw [Ideal.map_span, Set.image_pair, Ideal.span_pair_eq_span_left_iff_dvd]
    exact hfg
  have hle : Q ≤ (Ideal.map j (Ideal.span {i f})).comap j := by
    refine hQ.le.trans (Ideal.map_le_iff_le_comap.mpr ?_)
    intro a ha
    obtain ⟨b, hb, he⟩ := hp.2 a ha
    have hb' : i b ∉ Q := fun h => hb (hunder ▸ (show b ∈ Q.under R from h))
    have hm : i b * i a ∈ Ideal.span {i f} := by
      rw [← map_mul, ← hI]
      exact Ideal.mem_map_of_mem i he
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl L _ _).mpr
      ⟨i b, hb', hm⟩
  have hrev : Ideal.span {i f} ≤ Q := by
    rw [← hI, hQ]
    exact Ideal.map_mono hp.1
  have hm : Q.map j = Ideal.map j (Ideal.span {i f}) :=
    le_antisymm (Ideal.map_le_iff_le_comap.mpr hle) (Ideal.map_mono hrev)
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q L, hm, Ideal.map_span, Set.image_singleton]

/-- For relatively prime `f,g` with `f ≠ 0` in a Noetherian GCD domain, a prime `p` satisfying
`GenericComponent f g p` gives a height-one chart prime with DVR local ring and residue field
isomorphic to `FractionRing ((R ⧸ p)[X])`. -/
theorem ratioChart_component [IsGCDMonoid R] [IsNoetherianRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (h : IsRelPrime f g) (hf : f ≠ 0) {p : Ideal R} [p.IsPrime]
    (hp : GenericComponent f g p) :
    let A := ratioChart K f g
    let Q := p.map (algebraMap R A)
    ∃ _ : Q.IsPrime, Q.height = 1 ∧ IsDiscreteValuationRing (Localization.AtPrime Q) ∧
      Nonempty (Q.ResidueField ≃ₐ[R] FractionRing ((R ⧸ p)[X])) ∧
      ∀ t : R[X], ratioEval K f g t ∈ Q ↔ t.map (Ideal.Quotient.mk p) = 0 := by
  intro A Q
  obtain ⟨π, hπ, hker, hev⟩ := ratioChart_reduction K h hf hp.1
  have hQ : Q.IsPrime := (show RingHom.ker π = Q from hker) ▸ RingHom.ker_isPrime π
  have ht (t : R[X]) : ratioEval K f g t ∈ Q ↔ t.map (Ideal.Quotient.mk p) = 0 := by
    rw [← show RingHom.ker π = Q from hker, RingHom.mem_ker, hev]
  have hunder : Q.under R = p := by
    ext r
    change algebraMap R A r ∈ Q ↔ _
    rw [← show ratioEval K f g (C r) = algebraMap R A r from (ratioEval K f g).commutes r,
      ht, map_C, C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
  have hnoe : IsNoetherianRing A := isNoetherianRing_of_surjective R[X] A
    (ratioEval K f g).toRingHom (ratioEval_surjective K f g)
  let L := Localization.AtPrime Q
  have hm := ratio_local_principal K hf hp Q rfl hunder
  have hne : algebraMap R A f ≠ 0 := fun hc => hf ((IsFractionRing.injective R K)
    ((congrArg (fun a : A => a.val) hc).trans (map_zero (algebraMap R K)).symm))
  have hL : ¬ IsField L := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hm, Ideal.span_singleton_eq_bot]
    exact (map_ne_zero_iff _ (IsLocalization.injective L Q.primeCompl_le_nonZeroDivisors)).2 hne
  have hdvr : IsDiscreteValuationRing L := by
    apply ((IsDiscreteValuationRing.TFAE L hL).out 1 5).mpr
    exact ⟨_, hm⟩
  refine ⟨hQ, ?_, hdvr, ?_, ht⟩
  · exact WithBot.coe_injective <| (IsLocalization.AtPrime.ringKrullDim_eq_height Q L).symm.trans
      (IsDiscreteValuationRing.ringKrullDim_eq_one L)
  · let e : (A ⧸ Q) ≃ₐ[R] (R ⧸ p)[X] := (Ideal.quotientEquivAlgOfEq R hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := π) hπ)
    exact ⟨IsFractionRing.algEquivOfAlgEquiv e⟩

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal
