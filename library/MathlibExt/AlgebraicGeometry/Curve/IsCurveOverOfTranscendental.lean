/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_AlgebraicCurve_Divisor_degree_eq_sum.lean`,
`P2M/Sol/S_AlgebraicCurve_Divisor_degree_eq_sum.lean`,
`Theorems/Thm_AlgebraicCurve_Place_finite_residueField_of_finiteDimensional.lean`,
`P2M/Sol/S_AlgebraicCurve_Place_finite_residueField_of_finiteDimensional.lean`,
`Theorems/Thm_AlgebraicCurve_hasPrincipalDivisors_of_finiteDimensional_of_isSeparable.lean`,
`P2M/Sol/S_AlgebraicCurve_hasPrincipalDivisors_of_finiteDimensional_of_isSeparable.lean`,
`Theorems/Thm_AlgebraicCurve_finite_setOf_ord_ne_zero_of_finiteDimensional.lean`,
`P2M/Sol/S_AlgebraicCurve_finite_setOf_ord_ne_zero_of_finiteDimensional.lean`,
`P2M/Sol/S_AlgebraicCurve_kaehlerRankOne_of_transcendental.lean`,
`Theorems/Thm_AlgebraicCurve_instIsCurveOverRatFunc.lean`,
`Theorems/Thm_AlgebraicCurve_isCurveOver_of_transcendental.lean`,
`P2M/Sol/S_AlgebraicCurve_isCurveOver_of_transcendental.lean`,
`Theorems/Thm_AlgebraicCurve_exists_separating_transcendental_of_perfectField.lean`,
`P2M/Sol/S_AlgebraicCurve_IsCurveOver_exists_separating_transcendental.lean`,
`Theorems/Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField.lean`
and
`P2M/Sol/S_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import MathlibExt.AlgebraicGeometry.Curve.DivisorPushPull
public import MathlibExt.AlgebraicGeometry.Curve.IsCurveOver
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Norm.Transitivity
import MathlibExt.AlgebraicGeometry.Curve.FundamentalIdentityFiber
import MathlibExt.AlgebraicGeometry.Curve.RatFuncPlaces
import MathlibExt.AlgebraicGeometry.Curve.RatFuncPrincipalDivisors
import MathlibExt.RingTheory.DiscreteValuationRing.FiniteResidueFieldExtension

/-!
# Curve function fields from a transcendental element

Let `F / K` be a field extension and `x : F` transcendental over `K` with `F` finite over `K(x)`.
If `F / K(x)` is separable, or if `K` is perfect, then `F` is the function field of a curve over
`K` in the sense of `AlgebraicCurve.IsCurveOver`: every nonzero function has a principal divisor
of degree zero, every residue field has finite degree over `K`, and the Kähler differentials of
`F / K` are free of rank one.

## Main statements

* `AlgebraicCurve.Place.finite_residueField_restrict`
* `AlgebraicCurve.hasPrincipalDivisors_of_finiteDimensional_of_isSeparable`
* `AlgebraicCurve.instIsCurveOverRatFunc`
* `AlgebraicCurve.exists_ratFunc_algebra_of_transcendental`
* `AlgebraicCurve.isCurveOver_of_transcendental`
* `AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField`
-/

@[expose] public section

noncomputable section

open IntermediateField Polynomial Module IsLocalRing

namespace AlgebraicCurve

private theorem Place.ord_finsetProd {K F : Type*} [Field K] [Field F] [Algebra K F]
    {ι : Type*} (v : Place K F) (s : Finset ι) (g : ι → F) (hg : ∀ i ∈ s, g i ≠ 0) :
    v.ord (∏ i ∈ s, g i) = ∑ i ∈ s, v.ord (g i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      v.ord_mul (hg i (Finset.mem_cons_self i s))
        (Finset.prod_ne_zero_iff.mpr fun j hj => hg j (Finset.mem_cons_of_mem hj)),
      ih fun j hj => hg j (Finset.mem_cons_of_mem hj)]

section Restrict

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
  [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F']

/-- **Residue fields in a finite extension.** In a finite extension `F' / F`, the residue field of
a place of `F'` has finite degree over the residue field of its restriction to `F`. -/
theorem Place.finite_residueField_restrict (w : Place K F') :
    Module.Finite (w.restrict F).ResidueField w.ResidueField := by
  rw [← Module.rank_lt_aleph0_iff]
  refine lt_of_le_of_lt (rank_le (n := Module.finrank F F') fun s hs => ?_)
    Cardinal.natCast_lt_aleph0
  let _ : Algebra (w.restrict F).toValuationSubring w.toValuationSubring :=
    (Place.restrictInclusion F w).toAlgebra
  have : IsLocalHom (algebraMap (w.restrict F).toValuationSubring w.toValuationSubring) :=
    Place.instIsLocalHomRestrictInclusion w
  choose x hx using residue_surjective (R := w.toValuationSubring)
  have hli := IsDiscreteValuationRing.linearIndependent_of_residue
    (O := (w.restrict F).toValuationSubring)
    (fun a b h => Subtype.ext ((algebraMap F F').injective (congrArg Subtype.val h)))
    (fun i : s => x i) (by
      convert hs using 1
      · exact funext fun i => hx i
      · refine Module.ext (funext₂ fun a b => ?_)
        obtain ⟨a, rfl⟩ := residue_surjective a
        obtain ⟨b, rfl⟩ := residue_surjective b
        rfl)
  have hli' := hli.map_injOn
    (LinearMap.mk (M₂ := F') ⟨((↑) : w.toValuationSubring → F'), fun _ _ => rfl⟩ fun a y => by
      exact (Algebra.smul_def (a : F) (y : F')).symm) Subtype.val_injective.injOn
  simpa using ((LinearIndependent.iff_fractionRing _ F).mp hli').fintype_card_le_finrank

end Restrict

section Separable

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
  [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']

private theorem degree_eq_finrank_mul {g : F}
    {D' : Divisor K F'} (hD' : ∀ w : Place K F', D' w = w.ord (algebraMap F F' g))
    {D : Divisor K F} (hD : ∀ v : Place K F, D v = v.ord g) :
    Divisor.degree D' = (Module.finrank F F' : ℤ) * Divisor.degree D := by
  classical
  suffices h : Divisor.pushforward F D' = Module.finrank F F' • D by
    rw [← Divisor.degree_pushforward (F := F), h, map_nsmul, nsmul_eq_mul]
  ext v
  have hterm : ∀ w ∈ v.fiberOver F', D' w = D v * w.ramificationIndex F := fun w hw => by
    rw [hD', w.ord_restrict, ← hD, (Place.mem_fiberOver v).mp hw, mul_comm]
  rw [Divisor.pushforward_apply, ← Finset.sum_filter, Finsupp.smul_apply, nsmul_eq_mul,
    ← Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver (K := K) (F' := F') v, Finset.sum_mul,
    Finset.sum_subset (s₂ := v.fiberOver F')
      (fun w hw => (Place.mem_fiberOver v).mpr (Finset.mem_filter.mp hw).2) fun w hw hw' => by
        rw [Finsupp.notMem_support_iff.mp fun h =>
          hw' (Finset.mem_filter.mpr ⟨h, (Place.mem_fiberOver v).mp hw⟩), zero_mul]]
  exact Finset.sum_congr rfl fun w hw => by rw [hterm w hw]; ring

private theorem degree_eq_zero_of_isGalois [IsGalois F F'] [HasPrincipalDivisors K F]
    {f : F'} (hf : f ≠ 0) {D : Divisor K F'} (hD : ∀ w : Place K F', D w = w.ord f) :
    Divisor.degree D = 0 := by
  classical
  obtain ⟨D₀, hD₀, hD₀deg⟩ := HasPrincipalDivisors.exists_divisor (K := K)
    (Algebra.norm F f) (Algebra.norm_ne_zero_iff.mpr hf)
  have hE := degree_eq_finrank_mul (D' := ∑ σ : F' ≃ₐ[F] F', σ.restrictScalars K • D)
    (fun w => ?_) hD₀
  · simpa [hD₀deg] using hE
  · rw [Algebra.norm_eq_prod_automorphisms F f,
      Place.ord_finsetProd w _ _ (fun σ _ => by simpa using hf), Finset.sum_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Divisor.smul_apply, hD, ← Place.ord_smul (σ.restrictScalars K), smul_inv_smul]
    rfl

end Separable

section RatFuncTower

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
  [IsScalarTower K (RatFunc K) E] [FiniteDimensional (RatFunc K) E]
  [Algebra.IsSeparable (RatFunc K) E]

private theorem finite_setOf_ord_ne_zero_of_finiteDimensional {f : E} (hf : f ≠ 0) :
    {w : Place K E | w.ord f ≠ 0}.Finite := by
  have key : ∀ {g : E}, g ≠ 0 → {w : Place K E | w.ord g < 0}.Finite := fun {g} hg => by
    refine ((minpoly (RatFunc K) g).support.finite_toSet.biUnion fun i hi =>
      (RationalFunctionField.finite_setOf_ord_ne_zero (Polynomial.mem_support_iff.mp hi)).biUnion
        fun v _ => Place.finite_setOf_restrict_eq (F' := E) v).subset fun w hw => ?_
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and] at hcon
    refine not_le.mpr hw (w.ord_nonneg_of_mem (w.mem_of_eval_monic_eq_zero
      ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := RatFunc K) g)).map
        (algebraMap (RatFunc K) E)) (fun i => ?_) (by simp [Polynomial.eval_map_algebraMap])))
    rw [Polynomial.coeff_map, ← w.mem_restrict_iff]
    by_cases hi : (minpoly (RatFunc K) g).coeff i = 0
    · simp [hi]
    · refine (w.restrict (RatFunc K)).mem_of_ord_nonneg hi (le_of_eq ?_)
      by_contra h0
      exact hcon i (by simpa using hi) _ (Ne.symm h0) rfl
  refine ((key hf).union (key (inv_ne_zero hf))).subset fun w hw => ?_
  simpa [Place.ord_inv] using lt_or_gt_of_ne hw

private def principalDivisorOf {f : E} (hf : f ≠ 0) : Divisor K E :=
  Finsupp.ofSupportFinite (fun w : Place K E => w.ord f)
    (finite_setOf_ord_ne_zero_of_finiteDimensional hf)

variable (K E) in
/-- **Principal divisors in finite separable extensions of the rational function field.** A
finite separable extension of `RatFunc K` has principal divisors of degree zero. -/
theorem hasPrincipalDivisors_of_finiteDimensional_of_isSeparable :
    HasPrincipalDivisors K E := by
  let L := normalClosure (RatFunc K) E (AlgebraicClosure E)
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x => Subtype.ext rfl
  have : FiniteDimensional E L := FiniteDimensional.right (RatFunc K) E L
  have : Algebra.IsSeparable E L := Algebra.isSeparable_tower_top_of_isSeparable (RatFunc K) E L
  have : HasPrincipalDivisors K (RatFunc K) := RationalFunctionField.hasPrincipalDivisors K
  refine ⟨fun f hf => ⟨principalDivisorOf hf, fun _ => rfl, ?_⟩⟩
  have hf' : algebraMap E L f ≠ 0 := by simpa using hf
  have hmul := degree_eq_finrank_mul (K := K) (D' := principalDivisorOf hf')
    (D := principalDivisorOf hf) (fun _ => rfl) fun _ => rfl
  rw [degree_eq_zero_of_isGalois (F := RatFunc K) hf' fun _ => rfl] at hmul
  exact (mul_eq_zero.mp hmul.symm).resolve_left (mod_cast (Module.finrank_pos (R := E)).ne')

variable (K) in
private def kaehlerRatFuncBasis : Basis Unit (RatFunc K) Ω[RatFunc K⁄K] :=
  haveI : Algebra.FormallyEtale K[X] (RatFunc K) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors K[X])
  ((((Basis.singleton Unit K[X]).map (KaehlerDifferential.polynomialEquiv K).symm).baseChange
    (RatFunc K))).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K K[X] (RatFunc K))

omit [FiniteDimensional (RatFunc K) E] in
private theorem kaehler_free_finrank_eq_one :
    Module.Free E Ω[E⁄K] ∧ Module.finrank E Ω[E⁄K] = 1 := by
  have : Algebra.FormallyEtale (RatFunc K) E := Algebra.FormallyEtale.of_isSeparable _ _
  let b : Basis Unit E Ω[E⁄K] := ((kaehlerRatFuncBasis K).baseChange E).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (RatFunc K) E)
  exact ⟨Module.Free.of_basis b, (Module.finrank_eq_card_basis b).trans (by simp)⟩

private theorem isCurveOver_of_ratFunc : IsCurveOver K E where
  finiteResidue v := by
    have := RationalFunctionField.finite_residueField (v.restrict (RatFunc K))
    have := Place.finite_residueField_restrict (F := RatFunc K) v
    exact Module.Finite.trans (v.restrict (RatFunc K)).ResidueField v.ResidueField
  exists_divisor := (hasPrincipalDivisors_of_finiteDimensional_of_isSeparable K E).exists_divisor
  kaehler_free_rank_one := kaehler_free_finrank_eq_one

end RatFuncTower

/-- **The rational function field is the function field of a curve.** For every field `K`,
`RatFunc K` is the function field of a curve over `K`. -/
instance instIsCurveOverRatFunc {K : Type*} [Field K] : IsCurveOver K (RatFunc K) := by
  exact isCurveOver_of_ratFunc

/-- **Function fields as finite separable extensions of the rational function field.** If
`x : F` is transcendental over `K` and `F` is finite and separable over `K(x)`, then `F` has a
`RatFunc K`-algebra structure, compatible with `K`, that sends `X` to `x`, over which `F` is
finite and separable, of the same degree as over `K(x)`. -/
theorem exists_ratFunc_algebra_of_transcendental {K F : Type*} [Field K] [Field F] [Algebra K F]
    {x : F} (htr : Transcendental K x) (hfd : FiniteDimensional K⟮x⟯ F)
    (hsep : Algebra.IsSeparable K⟮x⟯ F) :
    ∃ _ : Algebra (RatFunc K) F, IsScalarTower K (RatFunc K) F ∧
      FiniteDimensional (RatFunc K) F ∧ Algebra.IsSeparable (RatFunc K) F ∧
      algebraMap (RatFunc K) F RatFunc.X = x ∧
      Module.finrank K⟮x⟯ F = Module.finrank (RatFunc K) F := by
  let e : RatFunc K ≃ₐ[K] K⟮x⟯ := RatFunc.algEquivOfTranscendental x htr
  let : Algebra (RatFunc K) F := ((algebraMap K⟮x⟯ F).comp e.toAlgHom.toRingHom).toAlgebra
  have hsq : RingHom.comp (algebraMap (RatFunc K) F) (e.symm.toRingEquiv : K⟮x⟯ →+* RatFunc K)
      = RingHom.comp (RingEquiv.refl F : F →+* F) (algebraMap K⟮x⟯ F) := by
    refine RingHom.ext fun a => ?_
    change algebraMap K⟮x⟯ F (e (e.symm a)) = algebraMap K⟮x⟯ F a
    rw [e.apply_symm_apply]
  refine ⟨this, ?_, Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) hsq,
    Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) hsq,
    RatFunc.algEquivOfTranscendental_X x htr,
    Algebra.finrank_eq_of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) hsq⟩
  exact IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap K F a = algebraMap K⟮x⟯ F (e (algebraMap K (RatFunc K) a))
    rw [e.commutes, ← IsScalarTower.algebraMap_apply]

/-- **Curve function fields from a separating transcendental element.** If `x : F` is
transcendental over `K` and `F` is a finite separable extension of `K(x)`, then `F` is the
function field of a curve over `K`. -/
theorem isCurveOver_of_transcendental {K F : Type*} [Field K] [Field F] [Algebra K F]
    {x : F} (htr : Transcendental K x) (hfd : FiniteDimensional K⟮x⟯ F)
    (hsep : Algebra.IsSeparable K⟮x⟯ F) : IsCurveOver K F := by
  obtain ⟨_, _, _, _, -, -⟩ := exists_ratFunc_algebra_of_transcendental htr hfd hsep
  exact isCurveOver_of_ratFunc

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem exists_separating_transcendental_of_perfectField {K F : Type*} [Field K]
    [Field F] [Algebra K F] [PerfectField K] {x : F} (htr : Transcendental K x)
    (hfd : FiniteDimensional K⟮x⟯ F) :
    ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F ∧ Algebra.IsSeparable K⟮t⟯ F := by
  have := hfd
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.comp K K⟮x⟯ F
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K F
  have hx : IsTranscendenceBasis K (fun _ : Unit => x) := by
    refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨?_, ?_⟩
    · exact (algebraicIndependent_unique_type_iff (ι := Unit)).mpr htr
    · rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
      infer_instance
  have hcard : s.card = 1 := by simpa using hs.lift_cardinalMk_eq hx
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hcard
  rw [Finset.coe_singleton] at hsep
  have : Algebra.EssFiniteType K⟮t⟯ F := Algebra.EssFiniteType.of_comp K K⟮t⟯ F
  exact ⟨t, hs.1.transcendental ⟨t, Finset.mem_singleton_self t⟩,
    Algebra.finite_of_essFiniteType_of_isAlgebraic, hsep⟩

/-- **Curve function fields over a perfect field.** If `K` is perfect, `x : F` is transcendental
over `K` and `F` is finite over `K(x)`, then `F` is the function field of a curve over `K`. -/
theorem isCurveOver_of_transcendental_of_perfectField {K F : Type*} [Field K] [Field F]
    [Algebra K F] [PerfectField K] {x : F} (htr : Transcendental K x)
    (hfd : FiniteDimensional K⟮x⟯ F) : IsCurveOver K F := by
  obtain ⟨t, ht, htfd, htsep⟩ := exists_separating_transcendental_of_perfectField htr hfd
  exact isCurveOver_of_transcendental ht htfd htsep

end AlgebraicCurve
