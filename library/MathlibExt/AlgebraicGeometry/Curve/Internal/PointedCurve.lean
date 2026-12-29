/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Nullstellensatz
public import MathlibExt.AlgebraicGeometry.Curve.CurveModelExists
public import MathlibExt.AlgebraicGeometry.Curve.ExtendMap
public import MathlibExt.AlgebraicGeometry.Curve.IsCurveOverOfTranscendental
public import MathlibExt.AlgebraicGeometry.Curve.SeparatingTranscendental

/-!
# Proper curves with a rational point

A proper curve over a field `K` with a rational point is given by its function field `L`, a
transcendental element `t` of `L` such that `L` is finite and separable over `K(t)`, and a rational
point of the chart where `t` is regular (`PointedCurve`). Its scheme is the two-chart model of `L`,
which is smooth over `K` when `K` is perfect.

Over an algebraically closed field, let `X` be an integral proper scheme, `x₀` a rational point and
`Z` a proper closed subset containing `x₀`: there is a morphism from such a curve to `X` that maps
the rational point to `x₀` and is not contained in `Z` (`exists_pointedCurve_hom`).
-/

section PrimeOfLine

open Polynomial

namespace AlgebraicCurve

-- Curves through a point of an affine variety. Let `B` be a domain of finite type over an
-- algebraically closed field `K`, `m` a maximal ideal of `B` and `f` a nonzero element of `m`.
-- There is a prime ideal `p` contained in `m` and not containing `f` such that `B ⧸ p` is integral
-- over a polynomial ring in one variable over `K`.
private theorem exists_isPrime_le_of_ne_zero {K B : Type*} [Field K] [IsAlgClosed K] [CommRing B]
    [IsDomain B] [Algebra K B] [Algebra.FiniteType K B] (m : Ideal B) [m.IsMaximal] {f : B}
    (hf : f ≠ 0) (hfm : f ∈ m) :
    ∃ (p : Ideal B) (_ : p.IsPrime), p ≤ m ∧ f ∉ p ∧
      ∃ φ : K[X] →ₐ[K] (B ⧸ p), Function.Injective φ ∧ φ.toRingHom.IsIntegral := by
  classical
  obtain ⟨d, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg K B
  let := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin d) K) B := ⟨hgi⟩
  have : FaithfulSMul (MvPolynomial (Fin d) K) B := (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  have hm : (m.under (MvPolynomial (Fin d) K)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal g.toRingHom hgi m
  obtain ⟨a₀, ha₀⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := K)).1 hm
  have ha₀' (P : MvPolynomial (Fin d) K) :
      P ∈ m.under (MvPolynomial (Fin d) K) ↔ MvPolynomial.eval a₀ P = 0 := by
    rw [ha₀]
    simp
  -- a nonzero polynomial in the ideal of `f`
  obtain ⟨N, hN, hN0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem (R := MvPolynomial (Fin d) K) hf
      (Ideal.mem_span_singleton_self f) (Algebra.IsIntegral.isIntegral f))
  obtain ⟨b, hb⟩ : ∃ b, MvPolynomial.eval b N ≠ 0 := by
    by_contra! h
    exact hN0 (MvPolynomial.funext fun x ↦ by rw [h x, map_zero])
  have hNm : MvPolynomial.eval a₀ N = 0 :=
    (ha₀' N).1 ((Ideal.span_singleton_le_iff_mem _).2 hfm hN)
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ a₀ i := by
    by_contra! h
    rw [funext h] at hb
    exact hb hNm
  -- the line through `a₀` and `b`
  let l : MvPolynomial (Fin d) K →ₐ[K] K[X] :=
    MvPolynomial.aeval fun i ↦ C (a₀ i) + X * C (b i - a₀ i)
  have hl (x : K) (P : MvPolynomial (Fin d) K) :
      (l P).eval x = MvPolynomial.eval (fun i ↦ a₀ i + x * (b i - a₀ i)) P := by
    have : (Polynomial.aeval x).comp l =
        MvPolynomial.aeval (fun i ↦ a₀ i + x * (b i - a₀ i)) := by
      ext i
      simp [l]
    have h := AlgHom.congr_fun this P
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h
  let q : Ideal (MvPolynomial (Fin d) K) := RingHom.ker l
  have hq : q.IsPrime := RingHom.ker_isPrime l
  have hqm : q ≤ m.under (MvPolynomial (Fin d) K) := by
    intro P hP
    rw [ha₀']
    have h1 := hl 0 P
    rw [show l P = 0 from hP] at h1
    simpa using h1.symm
  obtain ⟨p, hpm, hp, hpq⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := q) m hqm
  have hpq' (P : MvPolynomial (Fin d) K) : g P ∈ p ↔ l P = 0 := by
    have : P ∈ q ↔ algebraMap (MvPolynomial (Fin d) K) B P ∈ p := by
      rw [hpq.over, Ideal.mem_comap]
    exact this.symm
  refine ⟨p, hp, hpm, fun hfp ↦ hb ?_, ?_⟩
  · have h1 : l N = 0 := (hpq' N).1 ((Ideal.span_singleton_le_iff_mem _).2 hfp hN)
    have h2 := hl 1 N
    rw [h1] at h2
    simpa using h2.symm
  -- the coordinate on the line
  let s : MvPolynomial (Fin d) K :=
    MvPolynomial.C (b i - a₀ i)⁻¹ * (MvPolynomial.X i - MvPolynomial.C (a₀ i))
  have hs : l s = X := by
    have : b i - a₀ i ≠ 0 := sub_ne_zero.2 hi
    simp only [s, l, map_mul, map_sub, MvPolynomial.aeval_X, MvPolynomial.algHom_C,
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, add_sub_cancel_left]
    rw [mul_comm X, ← mul_assoc, ← C_sub, ← C_mul, inv_mul_cancel₀ this, C_1, one_mul]
  have hls (Q : K[X]) : l (aeval s Q) = Q := by
    rw [← Polynomial.aeval_algHom_apply, hs, Polynomial.aeval_X_left_apply]
  let φ : K[X] →ₐ[K] (B ⧸ p) := aeval (Ideal.Quotient.mkₐ K p (g s))
  have hφ (Q : K[X]) : φ Q = Ideal.Quotient.mkₐ K p (g (aeval s Q)) := by
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
  refine ⟨φ, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro Q hQ
    rw [hφ] at hQ
    rw [← hls Q, ← hpq']
    exact Ideal.Quotient.eq_zero_iff_mem.1 hQ
  · have h1 : ((Ideal.Quotient.mk p).comp g.toRingHom).IsIntegral :=
      RingHom.IsIntegral.trans _ _ hgi (RingHom.IsIntegral.of_finite
        (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective))
    have h2 : (Ideal.Quotient.mk p).comp g.toRingHom = φ.toRingHom.comp l.toRingHom := by
      refine RingHom.ext fun P ↦ ?_
      change Ideal.Quotient.mk p (g P) = φ (l P)
      rw [hφ]
      refine Ideal.Quotient.eq.2 ?_
      rw [← map_sub, hpq', map_sub, hls, sub_self]
    rw [h2] at h1
    exact RingHom.IsIntegral.tower_top _ _ h1

end AlgebraicCurve

end PrimeOfLine

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits IntermediateField
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace AlgebraicCurve

open CurveModel

section FunctionField

variable {C : Scheme.{u}} [IsIntegral C]

-- The generic point of a chart with fraction field `L` is the generic point of the scheme.
private lemma exists_isIso_comp_fromSpecStalk {R L : Type u} [CommRing R] [IsDomain R] [Field L]
    [Algebra R L] [IsFractionRing R L] (ι : Spec (.of R) ⟶ C) [IsOpenImmersion ι] :
    ∃ e : Spec (.of L) ⟶ Spec C.functionField, IsIso e ∧
      e ≫ C.fromSpecStalk (genericPoint C) =
        Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ ι := by
  have h : ι (genericPoint (Spec (.of R))) = genericPoint C := genericPoint_eq_of_isOpenImmersion ι
  have key : ∃ e : Spec (.of L) ⟶ Spec (C.presheaf.stalk (ι (genericPoint (Spec (.of R))))),
      IsIso e ∧ e ≫ C.fromSpecStalk (ι (genericPoint (Spec (.of R)))) =
        Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ ι := by
    let : Algebra R (Spec (.of R)).functionField :=
      AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (.of R)
    have : IsFractionRing R (Spec (.of R)).functionField :=
      functionField_isFractionRing_of_affine (.of R)
    let e₁ : (Spec (.of R)).functionField ≃ₐ[R] L :=
      IsLocalization.algEquiv (nonZeroDivisors R) _ _
    let e₂ : (Spec (.of R)).functionField ≅ .of L := e₁.toRingEquiv.toCommRingCatIso
    refine ⟨Spec.map e₂.hom ≫ Spec.map (ι.stalkMap _), inferInstance, ?_⟩
    rw [Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc]
    congr 1
    rw [Spec.fromSpecStalk_eq']
    refine (Spec.map_comp _ _).symm.trans ?_
    congr 1
    ext r
    exact e₁.commutes r
  rwa [h] at key

-- Extension of maps from the generic point, given on a chart.
private theorem exists_comp_eq_of_chart {S X : Scheme.{u}} [S.IsSeparated] (c : C ⟶ S)
    (f : X ⟶ S) [IsProper f] [∀ x : C, ValuationRing (C.presheaf.stalk x)]
    {R L : Type u} [CommRing R] [IsDomain R] [Field L] [Algebra R L] [IsFractionRing R L]
    (ι : Spec (.of R) ⟶ C) [IsOpenImmersion ι] (φ : Spec (.of L) ⟶ X)
    (hφ : φ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ ι ≫ c) :
    ∃ h : C ⟶ X, Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ ι ≫ h = φ ∧ h ≫ f = c := by
  obtain ⟨e, he, hee⟩ := exists_isIso_comp_fromSpecStalk (L := L) ι
  obtain ⟨h, h₁, h₂⟩ := exists_fromSpecStalk_comp_eq c f (inv e ≫ φ) (by
    rw [Category.assoc, hφ, ← Category.assoc _ ι, ← hee, Category.assoc, IsIso.inv_hom_id_assoc])
  exact ⟨h, by rw [← Category.assoc, ← hee, Category.assoc, h₁, IsIso.hom_inv_id_assoc], h₂⟩

end FunctionField

section Stalk

variable (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L] (t : L)
  [Algebra.IsSeparable K⟮t⟯ L] [Fact (t ≠ 0)] [FiniteDimensional K⟮t⟯ L]
  [FiniteDimensional K⟮t⁻¹⟯ L] [Algebra.IsSeparable K⟮t⁻¹⟯ L]

private lemma preValuationRing_localization (R : Type u) [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) [P.IsPrime] : PreValuationRing (Localization.AtPrime P) := by
  by_cases hP : P = ⊥
  · subst hP
    have : IsFractionRing R (Localization.AtPrime (⊥ : Ideal R)) := by
      have h : nonZeroDivisors R = (⊥ : Ideal R).primeCompl := by
        ext x
        simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
      unfold IsFractionRing
      rw [h]
      infer_instance
    let := IsFractionRing.toField R (K := Localization.AtPrime (⊥ : Ideal R))
    infer_instance
  · have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hP
      (Localization.AtPrime P)
    infer_instance

private lemma preValuationRing_stalk_spec (R : Type u) [CommRing R] [IsDedekindDomain R]
    (y : PrimeSpectrum R) : PreValuationRing ((Spec (.of R)).presheaf.stalk y) := by
  have := preValuationRing_localization R y.asIdeal
  let e : Localization.AtPrime y.asIdeal ≃+* (Spec (.of R)).presheaf.stalk y :=
    (StructureSheaf.stalkIso R y).toRingEquiv
  exact Function.Surjective.preValuationRing (e.toRingHom.toMonoidHom.toMulHom) e.surjective

private lemma valuationRing_stalk_glued (x : glued K t) :
    ValuationRing ((glued K t).presheaf.stalk x) := by
  rcases mem_range_ι₀_or_mem_range_ιInf K t x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · have := preValuationRing_stalk_spec (chartRing K ({t} : Set L)) y
    let e := (asIso ((ι₀ K t).stalkMap y)).commRingCatIsoToRingEquiv.symm
    exact Function.Surjective.valuationRing e.toRingHom e.surjective
  · have := preValuationRing_stalk_spec (chartRing K ({t⁻¹} : Set L)) y
    let e := (asIso ((ιInf K t).stalkMap y)).commRingCatIsoToRingEquiv.symm
    exact Function.Surjective.valuationRing e.toRingHom e.surjective

end Stalk

-- A proper curve over a field `K` with a rational point, given by its function field `L`, a
-- transcendental element `t` of `L` such that `L` is finite and separable over `K(t)`, and a
-- rational point of the chart where `t` is regular.
structure PointedCurve (K : Type u) [Field K] where
  -- The function field.
  L : Type u
  [field : Field L]
  [algebra : Algebra K L]
  -- The coordinate.
  t : L
  transcendental : Transcendental K t
  [finite : FiniteDimensional K⟮t⟯ L]
  [separable : Algebra.IsSeparable K⟮t⟯ L]
  -- The rational point, in the chart where the coordinate is regular.
  point : chartRing K ({t} : Set L) →ₐ[K] K

namespace PointedCurve

attribute [instance] field algebra finite separable

variable {K : Type u} [Field K] (C : PointedCurve K)

-- The coordinate is not zero.
instance instFactNeZero : Fact (C.t ≠ 0) := ⟨fun h ↦ C.transcendental (h ▸ isAlgebraic_zero)⟩

/-- The function field is finite over the field generated by the inverse of the coordinate:
`finiteDimensional_adjoin_inv`. -/
instance instFiniteDimensionalInv : FiniteDimensional K⟮C.t⁻¹⟯ C.L :=
  finiteDimensional_adjoin_inv K C.t

/-- The function field is separable over the field generated by the inverse of the coordinate:
`isSeparable_adjoin_inv`. -/
instance instIsSeparableInv : Algebra.IsSeparable K⟮C.t⁻¹⟯ C.L := isSeparable_adjoin_inv K C.t

-- The scheme of a proper curve with a rational point (`PointedCurve`), that is, the two-chart model
-- of its function field.
noncomputable abbrev scheme : Scheme.{u} := glued K C.t

-- The structure morphism of the scheme of a proper curve with a rational point (`PointedCurve`).
noncomputable abbrev toBase : C.scheme ⟶ Spec (.of K) := gluedToBase K C.t

-- The rational point of the scheme of a proper curve with a rational point (`PointedCurve`).
noncomputable def base : Spec (.of K) ⟶ C.scheme :=
  Spec.map (CommRingCat.ofHom C.point.toRingHom) ≫ ι₀ K C.t

lemma base_toBase : C.base ≫ C.toBase = 𝟙 _ := by
  rw [base, Category.assoc, ι₀_gluedToBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have : C.point.toRingHom.comp (algebraMap K _) = RingHom.id K := C.point.comp_algebraMap
  rw [this, CommRingCat.ofHom_id, Spec.map_id]

end PointedCurve

section Existence

variable {K : Type u} [Field K]

-- A maximal ideal of an algebra of finite type over an algebraically closed field is the kernel of
-- a rational point.
private lemma exists_algHom_ker_eq [IsAlgClosed K] {R : Type*} [CommRing R] [Algebra K R]
    [Algebra.FiniteType K R] (M : Ideal R) [M.IsMaximal] :
    ∃ e : R →ₐ[K] K, ∀ r, e r = 0 ↔ r ∈ M := by
  let := Ideal.Quotient.field M
  have : Module.Finite K (R ⧸ M) := finite_of_finite_type_of_isJacobsonRing K _
  have h : Function.Bijective (Algebra.ofId K (R ⧸ M)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e := AlgEquiv.ofBijective (Algebra.ofId K (R ⧸ M)) h
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K M), fun r ↦ ?_⟩
  change e.symm (Ideal.Quotient.mk M r) = 0 ↔ _
  rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

-- The fraction field of a domain integral over a polynomial ring in one variable is finite over the
-- field generated by the variable.
private lemma finiteDimensional_of_isIntegral {A : Type u} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {F : Type u} [Field F] [Algebra A F] [IsFractionRing A F] [Algebra K F]
    [IsScalarTower K A F] (φ : Polynomial K →ₐ[K] A) (hφ : Function.Injective φ)
    (hφi : φ.toRingHom.IsIntegral) :
    Transcendental K (algebraMap A F (φ Polynomial.X)) ∧
      FiniteDimensional K⟮algebraMap A F (φ Polynomial.X)⟯ F := by
  set x := algebraMap A F (φ Polynomial.X) with hx
  have h1 (P : Polynomial K) : Polynomial.aeval x P = algebraMap A F (φ P) := by
    rw [hx, ← IsScalarTower.toAlgHom_apply K A F, Polynomial.aeval_algHom_apply,
      Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply]
    rfl
  refine ⟨?_, ?_⟩
  · rw [transcendental_iff]
    intro P hP
    rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A F)] at hP
    exact hφ (hP.trans (map_zero φ).symm)
  · have : Algebra.EssFiniteType A F := .of_isLocalization F (nonZeroDivisors A)
    have : Algebra.EssFiniteType K F := .comp K A F
    have : Algebra.EssFiniteType K⟮x⟯ F := .of_comp K K⟮x⟯ F
    have h2 (a : A) : IsAlgebraic K⟮x⟯ (algebraMap A F a) := by
      let := φ.toRingHom.toAlgebra
      let θ : Polynomial K →ₐ[K] K⟮x⟯ :=
        Polynomial.aeval (⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ : K⟮x⟯)
      have h3 : (algebraMap K⟮x⟯ F).comp θ.toRingHom =
          (algebraMap A F).comp (algebraMap (Polynomial K) A) := by
        refine RingHom.ext fun P ↦ ?_
        refine Eq.trans ?_ (h1 P)
        change algebraMap K⟮x⟯ F (θ P) = _
        rw [← Polynomial.aeval_algebraMap_apply]
        rfl
      exact (IsIntegral.map_of_comp_eq θ.toRingHom (algebraMap A F) h3 (hφi a)).isAlgebraic
    have : Algebra.IsAlgebraic K⟮x⟯ F := by
      refine ⟨fun y ↦ ?_⟩
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) y
      rw [div_eq_mul_inv]
      exact (h2 a).mul (h2 b).inv
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic

-- Curves through a point of an affine variety. Let `B` be a domain of finite type over an
-- algebraically closed field, `ε` a rational point and `f` a nonzero function that vanishes at `ε`.
-- There are a pointed curve and a morphism from its generic point to `Spec B`, along which `f` does
-- not vanish, that extends to a valuation ring whose centres are the two rational points.
private theorem exists_pointedCurve_algHom [IsAlgClosed K] {B : Type u} [CommRing B] [IsDomain B]
    [Algebra K B] [Algebra.FiniteType K B] (ε : B →ₐ[K] K) {f : B} (hf : f ≠ 0) (hεf : ε f = 0) :
    ∃ (C : PointedCurve K) (ψ : B →ₐ[K] C.L) (O : ValuationSubring C.L), ψ f ≠ 0 ∧
      (∀ b, ψ b ∈ O) ∧ (∀ b, ε b = 0 → ψ b ∈ O.nonunits) ∧
      (∀ r : chartRing K ({C.t} : Set C.L), (r : C.L) ∈ O) ∧
      ∀ r : chartRing K ({C.t} : Set C.L), C.point r = 0 → (r : C.L) ∈ O.nonunits := by
  have hεs : Function.Surjective ε := fun x ↦ ⟨algebraMap K B x, ε.commutes x⟩
  have hm : (RingHom.ker ε).IsMaximal := RingHom.ker_isMaximal_of_surjective ε hεs
  obtain ⟨p, hp, hpm, hfp, φ, hφ, hφi⟩ :=
    exists_isPrime_le_of_ne_zero (K := K) (RingHom.ker ε) hf hεf
  let F := FractionRing (B ⧸ p)
  obtain ⟨hx, hx'⟩ := finiteDimensional_of_isIntegral (F := F) φ hφ hφi
  have : IsCurveOver K F := isCurveOver_of_transcendental_of_perfectField hx hx'
  have : Algebra.EssFiniteType (B ⧸ p) F := .of_isLocalization F (nonZeroDivisors (B ⧸ p))
  have : Algebra.EssFiniteType K F := .comp K (B ⧸ p) F
  obtain ⟨t₀, ht₀, h₁, h₂⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  -- the valuation ring
  let ψ : B →ₐ[K] F := (IsScalarTower.toAlgHom K (B ⧸ p) F).comp (Ideal.Quotient.mkₐ K p)
  have hψ (b : B) : ψ b = 0 ↔ b ∈ p := by
    change algebraMap (B ⧸ p) F (Ideal.Quotient.mk p b) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ p) F), Ideal.Quotient.eq_zero_iff_mem]
  let I : Ideal ψ.toRingHom.range := (RingHom.ker ε).map ψ.toRingHom.rangeRestrict
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨b, hb, hb1⟩ := (Ideal.mem_map_iff_of_surjective _
      ψ.toRingHom.rangeRestrict_surjective).1 (h ▸ Submodule.mem_top (x := 1))
    have h3 : ψ (b - 1) = 0 := by
      rw [map_sub, map_one, sub_eq_zero]
      exact congrArg Subtype.val hb1
    have h4 : ε (b - 1) = 0 := hpm ((hψ _).1 h3)
    rw [map_sub, map_one, show ε b = 0 from hb, zero_sub, neg_eq_zero] at h4
    exact one_ne_zero h4
  obtain ⟨O, hO, hOI⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hψO (b : B) : ψ b ∈ O := hO ⟨b, rfl⟩
  have hψO' (b : B) (hb : ε b = 0) : ψ b ∈ O.nonunits :=
    hOI ⟨ψ.toRingHom.rangeRestrict b, Ideal.mem_map_of_mem _ hb, rfl⟩
  have hK (a : K) : algebraMap K F a ∈ O := by
    rw [← ψ.commutes]
    exact hψO _
  have hψf : ψ f ≠ 0 := fun h ↦ hfp ((hψ f).1 h)
  have hOtop : O ≠ ⊤ := by
    rintro rfl
    have h3 := hψO' f hεf
    rw [ValuationSubring.mem_nonunits_iff_or] at h3
    exact h3.elim hψf fun h ↦ h trivial
  -- the coordinate, regular at the point
  obtain ⟨t, ht, h₃, h₄, htO⟩ : ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F ∧
      Algebra.IsSeparable K⟮t⟯ F ∧ t ∈ O := by
    rcases O.mem_or_inv_mem t₀ with h | h
    · exact ⟨t₀, ht₀, h₁, h₂, h⟩
    · exact ⟨t₀⁻¹, fun h' ↦ ht₀ (IsAlgebraic.inv_iff.1 h'), finiteDimensional_adjoin_inv K t₀,
        isSeparable_adjoin_inv K t₀, h⟩
  have : (centre K t O hK htO).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime (centre_ne_bot K t O hK htO hOtop) inferInstance
  obtain ⟨e, he⟩ := exists_algHom_ker_eq (K := K) (centre K t O hK htO)
  refine ⟨{ L := F, t := t, transcendental := ht, point := e }, ψ, O, hψf, hψO, hψO', fun r ↦ ?_,
    fun r hr ↦ ?_⟩
  · exact chartRing_le_valuationSubring O hK (Set.singleton_subset_iff.2 htO) r.2
  · exact (mem_centre_iff K t O hK htO r).1 ((he r).1 hr)

end Existence

variable {K : Type u} [Field K]

-- An affine chart around a rational point, with a function that vanishes at the point and on the
-- part of a closed set in the chart.
private lemma exists_chart_of_point {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [IsIntegral X] (x₀ : Spec (.of K) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 _) {Z : Set X} (hZ : IsClosed Z)
    (hη : genericPoint X ∉ Z) (hx₀Z : x₀ (IsLocalRing.closedPoint K) ∈ Z) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra K B)
      (_ : Algebra.FiniteType K B) (j : Spec (.of B) ⟶ X) (_ : IsOpenImmersion j) (ε : B →ₐ[K] K)
      (g : B), j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K B)) ∧
      Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ j = x₀ ∧ g ≠ 0 ∧ ε g = 0 ∧
      ∀ y : PrimeSpectrum B, g ∉ y.asIdeal → j y ∉ Z := by
  obtain ⟨R, j, hj, hxj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := (⊤ : X.Opens)) (x := x₀ (IsLocalRing.closedPoint K)) trivial
  have hr : Set.range x₀ ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y (IsLocalRing.closedPoint K)]
  let l : Spec (.of K) ⟶ Spec R := IsOpenImmersion.lift j x₀ hr
  have hl : l ≫ j = x₀ := IsOpenImmersion.lift_fac _ _ _
  let : Algebra K R := (Spec.preimage (j ≫ f)).hom.toAlgebra
  have hjf : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K R)) := (Spec.map_preimage _).symm
  have hft : Algebra.FiniteType K R := by
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K R))) := by
      rw [← hjf]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  have : Nonempty (Spec R) := ⟨hxj.choose⟩
  have hint : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion j
  have hdom : IsDomain R := (affine_isIntegral_iff R).1 hint
  have hlf : (Spec.preimage l).hom.comp (algebraMap K R) = RingHom.id K := by
    have h1 : Spec.map (CommRingCat.ofHom ((Spec.preimage l).hom.comp (algebraMap K R))) =
        Spec.map (CommRingCat.ofHom (RingHom.id K)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hjf, CommRingCat.ofHom_id, Spec.map_id]
      refine Eq.trans ?_ hx₀
      rw [← hl, Category.assoc]
      congr 1
      exact Spec.map_preimage l
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  let ε : R →ₐ[K] K := { (Spec.preimage l).hom with
    commutes' := fun a ↦ RingHom.congr_fun hlf a }
  have hε : Spec.map (CommRingCat.ofHom ε.toRingHom) = l := Spec.map_preimage l
  -- the function
  have hV : IsOpen (j ⁻¹' Zᶜ) := hZ.isOpen_compl.preimage j.continuous
  have hηV : genericPoint (Spec R) ∈ j ⁻¹' Zᶜ := by
    change j (genericPoint (Spec R)) ∉ Z
    rwa [genericPoint_eq_of_isOpenImmersion j]
  obtain ⟨_, ⟨g, rfl⟩, hg, hgV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hηV hV
  refine ⟨R, inferInstance, hdom, inferInstance, hft, j, hj, ε, g, hjf, by rw [hε, hl], ?_, ?_,
    fun y hy ↦ hgV hy⟩
  · rintro rfl
    exact hg (Ideal.zero_mem _)
  · by_contra h
    refine hgV (a := l (IsLocalRing.closedPoint K)) ?_ ?_
    · rw [← hε]
      change g ∉ Ideal.comap ε.toRingHom (IsLocalRing.maximalIdeal K)
      rw [Ideal.mem_comap, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
      exact h
    · have h5 : j (l (IsLocalRing.closedPoint K)) = x₀ (IsLocalRing.closedPoint K) :=
        congrArg (fun φ : Spec (.of K) ⟶ X ↦ φ (IsLocalRing.closedPoint K)) hl
      rw [h5]
      exact hx₀Z

variable [IsAlgClosed K]

-- Curves through a point. Let `X` be an integral proper scheme over an algebraically closed field,
-- `x₀` a rational point and `Z` a proper closed subset containing `x₀`. There are a proper curve
-- with a rational point and a morphism from it to `X` that maps the rational point to `x₀` and is
-- not contained in `Z`.
theorem exists_pointedCurve_hom {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [IsProper f]
    [IsIntegral X] (x₀ : Spec (.of K) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 _) {Z : Set X} (hZ : IsClosed Z)
    (hη : genericPoint X ∉ Z) (hx₀Z : x₀ (IsLocalRing.closedPoint K) ∈ Z) :
    ∃ (C : PointedCurve K) (h : C.scheme ⟶ X), h ≫ f = C.toBase ∧ C.base ≫ h = x₀ ∧
      ∃ y, h y ∉ Z := by
  obtain ⟨B, _, _, _, _, j, _, ε, g, hj, hε, hg, hεg, hgZ⟩ :=
    exists_chart_of_point f x₀ hx₀ hZ hη hx₀Z
  obtain ⟨C, ψ, O, hψg, hψO, hψO', hCO, hCO'⟩ := exists_pointedCurve_algHom ε hg hεg
  have := valuationRing_stalk_glued K C.t
  have hψ : (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap (chartRing K ({C.t} : Set C.L)) C.L)) ≫
        ι₀ K C.t ≫ C.toBase := by
    rw [Category.assoc, hj, ι₀_gluedToBase, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact ψ.comp_algebraMap
  obtain ⟨h, h₁, h₂⟩ := exists_comp_eq_of_chart C.toBase f (ι₀ K C.t)
    (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j) hψ
  refine ⟨C, h, h₂, ?_, ?_⟩
  · -- both points are the image of the closed point of the valuation ring
    let α : chartRing K ({C.t} : Set C.L) →+* O :=
      (algebraMap (chartRing K ({C.t} : Set C.L)) C.L).codRestrict O.toSubring hCO
    let β : B →+* O := ψ.toRingHom.codRestrict O.toSubring hψO
    have hX : X.IsSeparated := ⟨by
      rw [← terminal.comp_from f]
      infer_instance⟩
    have hdom : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap O C.L))) := by
      refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap O C.L)).2 ?_⟩
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective O C.L)]
      exact bot_le
    have h₃ : Spec.map (CommRingCat.ofHom α) ≫ ι₀ K C.t ≫ h =
        Spec.map (CommRingCat.ofHom β) ≫ j := by
      refine ext_of_isDominant_of_isSeparated (terminal.from X) (Subsingleton.elim _ _)
        (Spec.map (CommRingCat.ofHom (algebraMap O C.L))) ?_
      rw [← Category.assoc, ← Category.assoc _ (Spec.map _) j, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact h₁
    let κ := IsLocalRing.ResidueField O
    let q : K →+* κ := ((IsLocalRing.residue O).comp β).comp (algebraMap K B)
    have hq₁ : (IsLocalRing.residue O).comp α = q.comp C.point.toRingHom := by
      refine RingHom.ext fun r ↦ sub_eq_zero.1 ?_
      change IsLocalRing.residue O (α r) -
        IsLocalRing.residue O (β (algebraMap K B (C.point r))) = 0
      rw [← map_sub, IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
      have h5 := hCO' (r - algebraMap K _ (C.point r)) (by
        rw [map_sub, C.point.commutes]
        exact sub_self _)
      have h6 : ((α r - β (algebraMap K B (C.point r)) : O) : C.L) =
          ((r - algebraMap K _ (C.point r) : chartRing K ({C.t} : Set C.L)) : C.L) :=
        congrArg (fun y ↦ (r : C.L) - y) (ψ.commutes (C.point r))
      rw [h6]
      exact h5
    have hq₂ : (IsLocalRing.residue O).comp β = q.comp ε.toRingHom := by
      refine RingHom.ext fun b ↦ sub_eq_zero.1 ?_
      change IsLocalRing.residue O (β b) - IsLocalRing.residue O (β (algebraMap K B (ε b))) = 0
      rw [← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        ← ValuationSubring.coe_mem_nonunits_iff]
      exact hψO' (b - algebraMap K B (ε b)) (by
        rw [map_sub, ε.commutes]
        exact sub_self _)
    have hepi : Epi (Spec.map (CommRingCat.ofHom q)) := by
      have : Surjective (Spec.map (CommRingCat.ofHom q)) :=
        ⟨Function.surjective_to_subsingleton _⟩
      exact Flat.epi_of_flat_of_surjective _
    rw [← cancel_epi (Spec.map (CommRingCat.ofHom q)), ← hε, PointedCurve.base, ← Category.assoc,
      ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    have h₄ : Spec.map (CommRingCat.ofHom ((IsLocalRing.residue O).comp α)) ≫ ι₀ K C.t ≫ h =
        Spec.map (CommRingCat.ofHom ((IsLocalRing.residue O).comp β)) ≫ j := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
        Category.assoc, Category.assoc, h₃]
    rw [hq₁, hq₂] at h₄
    rw [Category.assoc]
    exact h₄
  · refine ⟨ι₀ K C.t (Spec.map (CommRingCat.ofHom
      (algebraMap (chartRing K ({C.t} : Set C.L)) C.L)) (IsLocalRing.closedPoint C.L)), ?_⟩
    have h₃ : h (ι₀ K C.t (Spec.map (CommRingCat.ofHom
        (algebraMap (chartRing K ({C.t} : Set C.L)) C.L)) (IsLocalRing.closedPoint C.L))) =
        j (Spec.map (CommRingCat.ofHom ψ.toRingHom) (IsLocalRing.closedPoint C.L)) :=
      congrArg (fun φ : Spec (.of C.L) ⟶ X ↦ φ (IsLocalRing.closedPoint C.L)) h₁
    rw [h₃]
    refine hgZ _ ?_
    change g ∉ Ideal.comap ψ.toRingHom (IsLocalRing.maximalIdeal C.L)
    rw [Ideal.mem_comap, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    exact hψg

end AlgebraicCurve
