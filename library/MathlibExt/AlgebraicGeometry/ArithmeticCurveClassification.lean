/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ArithmeticModelCurveDegrees
public import MathlibExt.AlgebraicGeometry.OrderedAffineCover.Cech
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import MathlibExt.AlgebraicGeometry.LineBundlePullback
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.Modules.LocallyFreeOfRank
import MathlibExt.AlgebraicGeometry.Morphisms.FlatDedekind
import MathlibExt.AlgebraicGeometry.RationalFunctionModules
import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
import MathlibExt.AlgebraicGeometry.TwoChartCech
import MathlibExt.RingTheory.Ideal.IntegralKrullDim
import MathlibExt.Topology.KrullDimensionOne

/-!
# Classification of the integral curves on an arithmetic model

Let `C` be a one-dimensional integral closed subscheme, proper over `ℤ`, of an arithmetic model,
and let `L` be a line bundle on the model.

## Main result

* `arithmeticCurveClassification`: either `C` is vertical, that is, a proper curve over `𝔽_p` for a
  prime `p`, and the restriction of `L` and the structure sheaf of `C` have finite-dimensional
  cohomology in degrees `0` and `1`; or `C` is horizontal, that is, finite and flat over `ℤ`, of
  characteristic zero, with finitely many complex points.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries CurveVectorBundles
open ArithmeticModelHermitianMetrics ArithmeticModelCurveDegrees ComplexAnalytification

universe u v w

namespace WantedExt.AlgebraicGeometry.HermitianModels

/-! ### Two affine charts on an integral proper curve -/

/-- A proper morphism `g` from a noetherian irreducible scheme of dimension at most one is finite if
the image of the generic point is not a closed point. -/
private theorem isFinite_of_isProper_of_topologicalKrullDim_le_one {X S : Scheme.{u}}
    [IrreducibleSpace X] [NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1) (g : X ⟶ S)
    [IsProper g] (hg : ¬ IsClosed ({g (genericPoint X)} : Set S)) : IsFinite g := by
  have : LocallyQuasiFinite g := by
    refine LocallyQuasiFinite.of_finite_preimage_singleton _ fun y ↦ ?_
    by_cases hy : IsClosed ({y} : Set S)
    · refine finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one hX
        (hy.preimage g.continuous) fun h ↦ hg ?_
      rwa [show g (genericPoint X) = y from h.ge (Set.mem_univ _)]
    · refine (Set.finite_singleton (genericPoint X)).subset fun x hx ↦ ?_
      refine (isClosed_singleton_or_eq_genericPoint_of_topologicalKrullDim_le_one hX x).resolve_left
        fun hx' ↦ hy ?_
      simpa [show g x = y from hx] using g.isClosedMap _ hx'
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

open IsLocalRing Polynomial in
/-- Let `R` be a noetherian local domain of dimension at most one with fraction field `K`, and let
`x : K` lie in no valuation ring of `K` dominating `R`. Then `(x ^ N)⁻¹` lies in the maximal ideal
of `R` for some `N > 0`. -/
private theorem exists_inv_pow_mem {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [Field K] [Algebra R K] [IsFractionRing R K]
    (x : K) (hx : ∀ V : ValuationSubring K, (∀ r : R, algebraMap R K r ∈ V) →
      (∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R K r ∈ V.nonunits) → x ∉ V) :
    ∃ N : ℕ, 0 < N ∧ ∃ r ∈ IsLocalRing.maximalIdeal R, algebraMap R K r = (x ^ N)⁻¹ := by
  classical
  -- the maximal ideal generates the unit ideal of `R[x]`
  have h1 : (maximalIdeal R).map (algebraMap R (Algebra.adjoin R {x})) = ⊤ := by
    by_contra hne
    obtain ⟨V, hV, hVm⟩ := Ideal.image_subset_nonunits_valuationSubring
      (A := (Algebra.adjoin R {x}).toSubring)
      ((maximalIdeal R).map (algebraMap R (Algebra.adjoin R {x}))) hne
    exact hx V (fun r ↦ hV ((Algebra.adjoin R {x}).algebraMap_mem r))
      (fun r hr ↦ hVm ⟨_, Ideal.mem_map_of_mem _ hr, rfl⟩)
      (hV (Algebra.self_mem_adjoin_singleton R x))
  obtain ⟨p, hp, hpx⟩ := (Algebra.mem_ideal_map_adjoin x (maximalIdeal R)).mp
    ((Ideal.eq_top_iff_one _).mp h1)
  replace hpx : aeval x p = 1 := hpx
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_aeval_zero', ← map_one (algebraMap R K)] at hpx
    exact (maximalIdeal.isMaximal R).ne_top
      ((Ideal.eq_top_iff_one _).mpr (IsFractionRing.injective R K hpx ▸ hp 0))
  -- the reciprocal polynomial of `p`, of degree at most `d`, takes the value `x⁻¹ ^ d` at `x⁻¹`
  have hrev : aeval x⁻¹ p.reverse = x⁻¹ ^ p.natDegree := by
    let := invertibleOfNonzero hx0
    have h := eval₂_reverse_mul_pow (algebraMap R K) x p
    rw [invOf_eq_inv, ← aeval_def, ← aeval_def, hpx] at h
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left h
  have hint : IsIntegral R x⁻¹ := by
    have hu : IsUnit (1 - p.coeff 0) := (isUnit_or_isUnit_one_sub_self _).resolve_left (hp 0)
    refine ⟨C hu.unit⁻¹.1 * (X ^ p.natDegree - p.reverse),
      monic_of_natDegree_le_of_coeff_eq_one p.natDegree ?_ ?_, ?_⟩
    · exact (natDegree_C_mul_le _ _).trans
        ((natDegree_sub_le_of_le (natDegree_X_pow_le _) p.reverse_natDegree_le).trans
          (max_self _).le)
    · rw [coeff_C_mul, coeff_sub, coeff_X_pow_self, coeff_reverse, revAt_le le_rfl, Nat.sub_self]
      exact hu.val_inv_mul
    · rw [← aeval_def, map_mul, map_sub, map_pow, aeval_X, hrev, sub_self, mul_zero]
  let B := Algebra.adjoin R {x⁻¹}
  let b : B := ⟨x⁻¹, Algebra.self_mem_adjoin_singleton R x⁻¹⟩
  have hb : b ^ (p.natDegree + 1) ∈ (maximalIdeal R).map (algebraMap R B) := by
    rw [pow_succ]
    refine Ideal.mul_mem_right _ _ ((Algebra.mem_ideal_map_adjoin x⁻¹ (maximalIdeal R)).mpr
      ⟨p.reverse, fun i ↦ ?_, hrev⟩)
    rw [coeff_reverse]
    exact hp _
  -- clear the denominators of the finite `R`-module `R[x⁻¹]`
  obtain ⟨a, ha, haB⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors R)
    (P := K) (I := B.toSubmodule) hint.fg_adjoin_singleton
  obtain ⟨j, hj⟩ := Ideal.exists_radical_pow_le_of_fg (Ideal.span {a}) (IsNoetherian.noetherian _)
  have hrad : maximalIdeal R ≤ (Ideal.span {a}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun J hJ ↦ ?_
    rcases Ring.KrullDimLE.eq_bot_or_eq_top (⟨J, hJ.2⟩ : PrimeSpectrum R) with h | h
    · obtain rfl : J = ⊥ := congrArg PrimeSpectrum.asIdeal h
      exact absurd (by simpa using hJ.1) (nonZeroDivisors.ne_zero ha)
    · exact (congrArg PrimeSpectrum.asIdeal h).ge
  have hpow : (b ^ (p.natDegree + 1)) ^ (j + 1) ∈
      ((maximalIdeal R).map (algebraMap R B)) ^ (j + 1) := Ideal.pow_mem_pow hb (j + 1)
  rw [← Ideal.map_pow] at hpow
  have hmem : (b ^ (p.natDegree + 1)) ^ (j + 1) ∈ (Ideal.span {a}).map (algebraMap R B) :=
    Ideal.map_mono ((Ideal.pow_le_pow_right (Nat.le_succ j)).trans
      ((Ideal.pow_right_mono hrad j).trans hj)) hpow
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hmem
  obtain ⟨c, hc⟩ := hmem
  obtain ⟨r, hr⟩ := haB c c.2
  have hrx : algebraMap R K r = (x ^ ((p.natDegree + 1) * (j + 1)))⁻¹ := by
    refine hr.trans ?_
    rw [← inv_pow, pow_mul]
    refine Eq.trans ?_ (congrArg (Subtype.val : B → K) hc)
    rw [Algebra.smul_def, mul_comm]
    rfl
  have hN : 0 < (p.natDegree + 1) * (j + 1) := by positivity
  generalize (p.natDegree + 1) * (j + 1) = N at hrx hN
  refine ⟨N, hN, r, ?_, hrx⟩
  -- the power is not a unit of `R`, because `x` is not in a valuation ring dominating `R`
  by_contra hru
  have hru : IsUnit r := by simpa using hru
  obtain ⟨V, hV, hVloc⟩ := exists_factor_valuationRing (algebraMap R K)
  refine hx V hV (fun q hq ↦ ?_) ?_
  · exact V.mem_nonunits_iff_exists_mem_maximalIdeal.mpr
      ⟨hV q, fun h ↦ hq (hVloc.map_nonunit q h)⟩
  · have hxN : x ^ N = algebraMap R K hru.unit⁻¹.1 := by
      rw [← inv_inj, ← hrx, ← map_units_inv, inv_inv]
      rfl
    have hxV : IsIntegral V (x ^ N) := by
      rw [hxN]
      exact isIntegral_algebraMap (R := V) (x := ⟨_, hV hru.unit⁻¹.1⟩)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hxV.of_pow hN)
    exact hy ▸ y.2

/-- The generic point of an integral scheme lies in the principal open of every nonzero function. -/
private theorem genericPoint_mem_basicOpen {X : Scheme.{u}} [IsIntegral X] {U : X.Opens}
    {f : Γ(X, U)} (hf : f ≠ 0) : genericPoint X ∈ X.basicOpen f := by
  have : Nonempty (X.basicOpen f) := ((Opens.ne_bot_iff_nonempty _).mp fun h ↦
    hf ((basicOpen_eq_bot_iff f).mp h)).to_subtype
  exact RationalFunctionModules.genericPoint_mem _

/-- Let `U` be an affine open of a separated integral `k`-scheme such that `Γ(X, U)` is integral
over `k[x]`. Then `x` lies in no valuation ring of the function field dominating the local ring of a
point outside `U`. -/
private theorem germToFunctionField_not_mem {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (π : X ⟶ Spec (.of k)) [IsSeparated π] {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (x : Γ(X, U))
    (hx : letI := π.sectionsAlgebra U; Algebra.IsIntegral (Algebra.adjoin k {x}) Γ(X, U))
    {z : X} (hz : z ∉ U) (V : ValuationSubring X.functionField)
    (hV : ∀ r : X.presheaf.stalk z, algebraMap _ X.functionField r ∈ V)
    (hVm : ∀ r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z),
      algebraMap _ X.functionField r ∈ V.nonunits) :
    X.germToFunctionField U x ∉ V := by
  intro hxV
  let := π.sectionsAlgebra U
  let φ : Γ(X, U) →+* X.functionField := (X.germToFunctionField U).hom
  -- constants lie in `V`
  have hk (c : k) : φ (algebraMap k Γ(X, U) c) ∈ V := by
    let := π.sectionsAlgebra ⊤
    have : φ (algebraMap k Γ(X, U) c) = algebraMap (X.presheaf.stalk z) X.functionField
        (X.presheaf.germ ⊤ z (Opens.mem_top z) (algebraMap k Γ(X, ⊤) c)) := by
      have : Nonempty (⊤ : X.Opens) := ⟨⟨z, trivial⟩⟩
      rw [Scheme.algebraMap_germ_eq_germToFunctionField]
      refine (congrArg φ ((π.sectionsRestrictAlgHom (le_top : U ≤ ⊤)).commutes c)).symm.trans ?_
      exact X.presheaf.germ_res_apply (homOfLE le_top) _ _ _
    exact this ▸ hV _
  have hadj (a : Algebra.adjoin k {x}) : φ a ∈ V := by
    obtain ⟨a, ha⟩ := a
    induction ha using Algebra.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff] at ha; subst ha; exact hxV
    | algebraMap c => exact hk c
    | add a b _ _ ha hb => exact (map_add φ a b).symm ▸ add_mem ha hb
    | mul a b _ _ ha hb => exact (map_mul φ a b).symm ▸ mul_mem ha hb
  have hall (a : Γ(X, U)) : φ a ∈ V := by
    let ψ : Algebra.adjoin k {x} →+* V :=
      (φ.comp (Algebra.adjoin k {x}).val.toRingHom).codRestrict V.toSubring hadj
    have hint : IsIntegral V (φ a) :=
      (hx.isIntegral a).map_of_comp_eq ψ φ (RingHom.ext fun _ ↦ rfl)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact hy ▸ y.2
  let α : Γ(X, U) ⟶ .of V := CommRingCat.ofHom (φ.codRestrict V.toSubring hall)
  let β : X.presheaf.stalk z ⟶ .of V :=
    CommRingCat.ofHom ((algebraMap (X.presheaf.stalk z) X.functionField).codRestrict V.toSubring hV)
  let j : CommRingCat.of V ⟶ X.functionField := CommRingCat.ofHom V.subtype
  have hdom : IsDominant (Spec.map j) := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr ?_⟩
    exact ((RingHom.injective_iff_ker_eq_bot _).mp V.subtype_injective).le.trans bot_le
  have hη : genericPoint X ∈ U := RationalFunctionModules.genericPoint_mem U
  have hab : Spec.map j ≫ Spec.map β ≫ X.fromSpecStalk z =
      Spec.map j ≫ Spec.map α ≫ hU.fromSpec := by
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    have h1 : β ≫ j = X.presheaf.stalkSpecializes
      ((genericPoint_spec X).specializes (Set.mem_univ z)) := rfl
    have h2 : α ≫ j = X.presheaf.germ U _ hη := rfl
    rw [h1, h2, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      ← hU.fromSpecStalk_eq_fromSpecStalk hη, IsAffineOpen.fromSpecStalk]
  have heq : Spec.map β ≫ X.fromSpecStalk z = Spec.map α ≫ hU.fromSpec := by
    refine ext_of_isDominant_of_isSeparated π ?_ (Spec.map j) hab
    refine ext_of_isDominant (Spec.map j) ?_
    simpa using congrArg (· ≫ π) hab
  have hloc : IsLocalHom β.hom := by
    refine ⟨fun r hr ↦ of_not_not fun hr' ↦ ?_⟩
    exact V.mem_nonunits_iff_exists_mem_maximalIdeal.mp (hVm r hr') |>.elim fun _ h ↦ h hr
  let p : Spec (.of V) := IsLocalRing.closedPoint V
  have h3 : X.fromSpecStalk z (Spec.map β p) = z := by
    have : Spec.map β p = IsLocalRing.closedPoint (X.presheaf.stalk z) :=
      IsLocalRing.comap_closedPoint β.hom
    rw [this, Scheme.fromSpecStalk_closedPoint]
  rw [← Scheme.Hom.comp_apply, heq, Scheme.Hom.comp_apply] at h3
  apply hz
  rw [← h3, ← SetLike.mem_coe, ← hU.range_fromSpec]
  exact Set.mem_range_self _

private theorem topologicalKrullDim_eq_krullDim (X : Scheme.{u}) :
    topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))

private theorem finiteType_sections {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    [LocallyOfFiniteType π] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := π.sectionsAlgebra U
    Algebra.FiniteType k Γ(X, U) :=
  (π.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
    (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).surjective)

/-- An integral scheme of dimension one locally of finite type over `k` has a nonempty affine open
`U` with a transcendental function `x` such that `Γ(X, U)` is integral over `k[x]`. -/
private theorem exists_affineOpen_transcendental {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π] (hX : topologicalKrullDim X = 1) :
    ∃ (U : X.Opens) (x : Γ(X, U)), IsAffineOpen U ∧ Nonempty U ∧
      (letI := π.sectionsAlgebra U
       Algebra.IsIntegral (Algebra.adjoin k {x}) Γ(X, U) ∧ Transcendental k x) := by
  -- an affine open neighbourhood of a point other than the generic one
  obtain ⟨c, hc⟩ : ∃ c : X, c ≠ genericPoint X := by
    by_contra! h
    have : Subsingleton X := ⟨fun a b ↦ (h a).trans (h b).symm⟩
    rw [topologicalKrullDim_eq_krullDim] at hX
    exact absurd hX (Order.krullDim_nonpos_of_subsingleton.trans_lt zero_lt_one).ne
  obtain ⟨_, ⟨U, hU, rfl⟩, hcU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ c) isOpen_univ
  have hU : IsAffineOpen U := hU
  have hne : Nonempty U := ⟨⟨c, hcU⟩⟩
  let := π.sectionsAlgebra U
  have hft : Algebra.FiniteType k Γ(X, U) := finiteType_sections π hU
  have hnf : ¬ IsField Γ(X, U) := by
    intro hf
    let := hf.toField
    have hsub : Subsingleton (PrimeSpectrum Γ(X, U)) := inferInstance
    obtain ⟨p, hp⟩ : c ∈ Set.range hU.fromSpec := hU.range_fromSpec ▸ hcU
    obtain ⟨q, hq⟩ : genericPoint X ∈ Set.range hU.fromSpec :=
      hU.range_fromSpec ▸ RationalFunctionModules.genericPoint_mem U
    exact hc (hp.symm.trans ((congrArg hU.fromSpec (hsub.elim p q)).trans hq))
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg k Γ(X, U)
  have hdim : ringKrullDim Γ(X, U) = s := by
    let := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin s) k) Γ(X, U) := ⟨hgint⟩
    rw [ringKrullDim_eq_of_integral_of_injective (A := MvPolynomial (Fin s) k) hginj,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  have hs1 : s ≤ 1 := by
    have := (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := Γ(X, U))).symm.trans_le
      (hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans_eq hX)
    rw [hdim] at this
    exact_mod_cast this
  have hs0 : s ≠ 0 := by
    rintro rfl
    let := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin 0) k) Γ(X, U) := ⟨hgint⟩
    exact hnf (isField_of_isIntegral_of_isField' (R := MvPolynomial (Fin 0) k)
      ((MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toMulEquiv.isField (Field.toIsField k)))
  obtain rfl : s = 1 := by omega
  refine ⟨U, g (MvPolynomial.X 0), hU, hne, ?_, ?_⟩
  · have hmem (p : MvPolynomial (Fin 1) k) :
        g p ∈ Algebra.adjoin k {g (MvPolynomial.X 0)} := by
      have : Algebra.adjoin k {g (MvPolynomial.X 0)} = (⊤ : Subalgebra k _).map g := by
        rw [← MvPolynomial.adjoin_range_X, AlgHom.map_adjoin, Set.range_unique,
          Set.image_singleton]
        rfl
      exact this ▸ ⟨p, trivial, rfl⟩
    let g' : MvPolynomial (Fin 1) k →ₐ[k] Algebra.adjoin k {g (MvPolynomial.X 0)} :=
      g.codRestrict _ hmem
    exact ⟨RingHom.IsIntegral.tower_top g'.toRingHom
      (algebraMap (Algebra.adjoin k {g (MvPolynomial.X 0)}) Γ(X, U)) hgint⟩
  · exact fun h ↦ MvPolynomial.transcendental_X k 0 ((isAlgebraic_algHom_iff g hginj).mp h)

-- On an integral scheme, realization of a rational function regular on the nonempty open `V`.
public theorem Internal.exists_germToFunctionField_eq {X : Scheme.{u}} [IsIntegral X] (V : X.Opens)
    [Nonempty V] (g : X.functionField)
    (hg : ∀ x ∈ V, g ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)) :
    ∃ s : Γ(X, V), X.germToFunctionField V s = g := by
  have hloc (x : V) : ∃ (W : X.Opens) (_ : x.1 ∈ W) (_ : W ≤ V) (s : Γ(X, W))
      (h : genericPoint X ∈ W), X.presheaf.germ W _ h s = g := by
    obtain ⟨r, hr⟩ := hg x x.2
    obtain ⟨W, hxW, s, rfl⟩ := X.presheaf.exists_germ_eq r
    have : Nonempty W := ⟨⟨x, hxW⟩⟩
    have : Nonempty (W ⊓ V : X.Opens) := ⟨⟨x, hxW, x.2⟩⟩
    refine ⟨W ⊓ V, ⟨hxW, x.2⟩, inf_le_right, X.presheaf.map (homOfLE inf_le_left).op s,
      RationalFunctionModules.genericPoint_mem _, ?_⟩
    rw [X.presheaf.germ_res_apply, ← hr]
    exact (X.algebraMap_germ_eq_germToFunctionField hxW s).symm
  choose W hxW hWV s hηW hs using hloc
  obtain ⟨σ, hσ, -⟩ := X.sheaf.existsUnique_gluing' W V (fun x ↦ homOfLE (hWV x))
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) s (by
      intro x y
      have h : genericPoint X ∈ W x ⊓ W y := ⟨hηW x, hηW y⟩
      apply germ_injective_of_isIntegral X _ h
      exact ((X.presheaf.germ_res_apply (homOfLE inf_le_left) _ h (s x)).trans (hs x)).trans
        ((X.presheaf.germ_res_apply (homOfLE inf_le_right) _ h (s y)).trans (hs y)).symm)
  refine ⟨σ, ?_⟩
  obtain ⟨x⟩ := ‹Nonempty V›
  rw [← hs x, ← hσ x]
  exact (X.presheaf.germ_res_apply (homOfLE (hWV x)) _ (hηW x) σ).symm

/-- Let `X` be proper over `k` and `X = U ∪ V`, with `t` on `U` invertible only inside `V`, and `s`
on `V` inverse to `t` on `U ∩ V`. Then a morphism from `V` to an affine `k`-scheme, given by a ring
map whose image contains `s`, satisfies the existence part of the valuative criterion. -/
private theorem existence_toSpecΓ_SpecMap {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) [IsProper π] {U V : X.Opens} (hUV : U ⊔ V = ⊤) (t : Γ(X, U))
    (s : Γ(X, V)) (ht : X.basicOpen t ≤ V)
    (hts : X.presheaf.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op t *
      X.presheaf.map (homOfLE inf_le_right : U ⊓ V ⟶ V).op s = 1)
    {P : CommRingCat.{u}} (e : P ⟶ Γ(X, V)) (c : .of k ⟶ P) (T : P) (hT : e T = s)
    (hc : V.toSpecΓ ≫ Spec.map e ≫ Spec.map c = V.ι ≫ π) :
    ValuativeCriterion.Existence (V.toSpecΓ ≫ Spec.map e) := by
  rintro ⟨R, K, i₁, i₂, ⟨w⟩⟩
  let j : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hj : IsDominant j := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr ?_⟩
    exact ((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)).le.trans bot_le
  -- the valuative criterion for `X`
  have hsq : CommSq (i₁ ≫ V.ι) j π (i₂ ≫ Spec.map c) := ⟨by
    rw [Category.assoc, ← hc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ Spec.map c) (by simpa using w)⟩
  have hex : ValuativeCriterion.Existence π := by
    have : UniversallyClosed π := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at this
    exact this.1
  obtain ⟨l, hl₁, hl₂⟩ := (hex ⟨R, K, i₁ ≫ V.ι, i₂ ≫ Spec.map c, hsq⟩).exists_lift
  replace hl₁ : j ≫ l = i₁ ≫ V.ι := hl₁
  let p : Spec (.of R) := IsLocalRing.closedPoint R
  -- the closed point lands in `V`
  have hp : l p ∈ V := by
    by_contra hpV
    have hpU : l p ∈ U := (hUV.ge (Opens.mem_top (l p))).resolve_right hpV
    have hU : Set.range l ⊆ Set.range U.ι := by
      have : l ⁻¹ᵁ U = ⊤ := IsLocalRing.closed_point_mem_iff.mp hpU
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact this.ge (Opens.mem_top x)
    have hW : Set.range (i₁ ≫ V.ι) ⊆ Set.range (U ⊓ V).ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      refine ⟨?_, ?_⟩
      · rw [← hl₁, Scheme.Hom.comp_apply, ← U.range_ι]
        exact hU ⟨_, rfl⟩
      · rw [Scheme.Hom.comp_apply, ← V.range_ι]
        exact ⟨_, rfl⟩
    let lU := IsOpenImmersion.lift U.ι l hU
    let m := IsOpenImmersion.lift (U ⊓ V).ι (i₁ ≫ V.ι) hW
    let φ : Γ(X, U) ⟶ .of R := Spec.preimage (lU ≫ U.toSpecΓ)
    let θ : Γ(X, V) ⟶ .of K := Spec.preimage (i₁ ≫ V.toSpecΓ)
    let ψ : P ⟶ .of R := Spec.preimage i₂
    let μ : Γ(X, U ⊓ V) ⟶ .of K := Spec.preimage (m ≫ (U ⊓ V).toSpecΓ)
    have h1 : e ≫ θ = ψ ≫ CommRingCat.ofHom (algebraMap R K) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc]
      exact w
    have h2 : φ ≫ CommRingCat.ofHom (algebraMap R K) =
        X.presheaf.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op ≫ μ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc,
        Scheme.Opens.toSpecΓ_SpecMap_presheaf_map _ _ inf_le_left, ← Category.assoc,
        ← Category.assoc]
      congr 1
      rw [← cancel_mono U.ι, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac,
        Scheme.homOfLE_ι, IsOpenImmersion.lift_fac]
      exact hl₁
    have h3 : θ = X.presheaf.map (homOfLE inf_le_right : U ⊓ V ⟶ V).op ≫ μ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc,
        Scheme.Opens.toSpecΓ_SpecMap_presheaf_map _ _ inf_le_right, ← Category.assoc]
      congr 1
      rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac]
    have h4 : φ t * ψ T = 1 := by
      apply IsFractionRing.injective R K
      have h5 : algebraMap R K (φ t) = μ (X.presheaf.map (homOfLE inf_le_left).op t) :=
        ConcreteCategory.congr_hom h2 t
      have h6 : algebraMap R K (ψ T) = μ (X.presheaf.map (homOfLE inf_le_right).op s) := by
        refine (ConcreteCategory.congr_hom h1 T).symm.trans ?_
        change θ (e T) = _
        rw [hT]
        exact ConcreteCategory.congr_hom h3 s
      rw [map_mul, h5, h6, ← map_mul, hts, map_one, map_one]
    refine hpV (ht ?_)
    have h7 : lU p ∈ U.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen t := by
      change (lU ≫ U.toSpecΓ) p ∈ PrimeSpectrum.basicOpen t
      rw [← Spec.map_preimage (lU ≫ U.toSpecΓ)]
      change φ t ∉ IsLocalRing.maximalIdeal R
      exact fun h ↦ h (IsUnit.of_mul_eq_one _ h4)
    rw [Scheme.Opens.toSpecΓ_preimage_basicOpen] at h7
    have h8 : U.ι (lU p) = l p := by
      rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]
    exact h8 ▸ h7
  have hrange : Set.range l ⊆ Set.range V.ι := by
    have : l ⁻¹ᵁ V = ⊤ := IsLocalRing.closed_point_mem_iff.mp hp
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact this.ge (Opens.mem_top x)
  refine ⟨⟨⟨IsOpenImmersion.lift V.ι l hrange, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono V.ι, Category.assoc, IsOpenImmersion.lift_fac]
    exact hl₁
  · refine ext_of_isDominant j ?_
    rw [← Category.assoc]
    refine Eq.trans ?_ w
    congr 1
    rw [← cancel_mono V.ι, Category.assoc, IsOpenImmersion.lift_fac]
    exact hl₁

/-- If `Γ(X, U)` is integral over `k[x]`, then a negative power of `x` vanishes at a given point
outside `U`. -/
private theorem exists_inv_pow_mem_stalk {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] (π : X ⟶ Spec (.of k)) [IsSeparated π] (hX : topologicalKrullDim X ≤ 1)
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) (x : Γ(X, U))
    (hx : letI := π.sectionsAlgebra U; Algebra.IsIntegral (Algebra.adjoin k {x}) Γ(X, U))
    {z : X} (hz : z ∉ U) :
    ∃ N : ℕ, 0 < N ∧ ∃ r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z),
      algebraMap (X.presheaf.stalk z) X.functionField r = (X.germToFunctionField U x ^ N)⁻¹ := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk z) := by
    refine krullDimLE_of_coheight_le ?_
    rw [topologicalKrullDim_eq_krullDim] at hX
    exact_mod_cast (Order.coheight_le_krullDim z).trans hX
  exact exists_inv_pow_mem _ fun V hV hVm ↦ germToFunctionField_not_mem π hU x hx hz V hV hVm

/-- Let `X` be an integral proper curve over `k` and `X = U ∪ V`, with `t` on `U` invertible only
inside `V` and `s` on `V` inverse to `t` on `U ∩ V`. If `s` is transcendental over `k`, then `V` is
affine and `Γ(X, V)` is finite over `k[s]`. -/
private theorem isAffineOpen_and_finite {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsNoetherian X] (π : X ⟶ Spec (.of k)) [IsProper π] (hX : topologicalKrullDim X ≤ 1)
    {U V : X.Opens} [Nonempty V] (hUV : U ⊔ V = ⊤) (t : Γ(X, U))
    (s : Γ(X, V)) (ht : X.basicOpen t ≤ V)
    (hts : X.presheaf.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op t *
      X.presheaf.map (homOfLE inf_le_right : U ⊓ V ⟶ V).op s = 1)
    (hs : letI := π.sectionsAlgebra V; Transcendental k s) :
    IsAffineOpen V ∧
      (letI := π.sectionsAlgebra V; Module.Finite (Algebra.adjoin k {s}) Γ(X, V)) := by
  let := π.sectionsAlgebra V
  let e : CommRingCat.of (Polynomial k) ⟶ Γ(X, V) :=
    CommRingCat.ofHom (Polynomial.aeval s).toRingHom
  let c : CommRingCat.of k ⟶ .of (Polynomial k) := CommRingCat.ofHom Polynomial.C
  have hc : V.toSpecΓ ≫ Spec.map e ≫ Spec.map c = V.ι ≫ π := by
    have hV : V ≤ π ⁻¹ᵁ ⊤ := le_top
    have hce : c ≫ e = (Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ V hV :=
      CommRingCat.hom_ext (RingHom.ext fun r ↦ Polynomial.aeval_C s r)
    rw [← Spec.map_comp, hce, Spec.map_comp, ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_appLE,
      Scheme.Opens.toSpecΓ_top, Category.assoc, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id, Scheme.Hom.resLE_comp_ι]
  have hex := existence_toSpecΓ_SpecMap π hUV t s ht hts e c Polynomial.X (Polynomial.aeval_X s) hc
  set σ := V.toSpecΓ ≫ Spec.map e with hσ
  have hσc : σ ≫ Spec.map c = V.ι ≫ π := by rw [hσ, Category.assoc, hc]
  have : NoetherianSpace V := V.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsProper σ := by
    have h1 : IsSeparated (σ ≫ Spec.map c) := hσc ▸ inferInstance
    have h2 : LocallyOfFiniteType (σ ≫ Spec.map c) := hσc ▸ inferInstance
    have := IsSeparated.of_comp σ (Spec.map c)
    have := locallyOfFiniteType_of_comp σ (Spec.map c)
    have := UniversallyClosed.of_valuativeCriterion σ hex
    exact {}
  have hfin : IsFinite σ := by
    refine isFinite_of_isProper_of_topologicalKrullDim_le_one
      (V.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hX) σ fun hcl ↦ ?_
    -- a closed point of the affine line is a zero of some nonzero polynomial
    obtain ⟨q, hq, hq0⟩ : ∃ q ∈ (σ (genericPoint V) : PrimeSpectrum (Polynomial k)).asIdeal,
        q ≠ 0 := by
      refine Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦ Polynomial.not_isField k ?_
      have := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hcl
      rw [h] at this
      exact Ring.isField_iff_maximal_bot.mpr this
    refine hs ⟨q, hq0, of_not_not fun hqs ↦ ?_⟩
    have hη : V.ι (genericPoint V) ∈ X.basicOpen (e q) := by
      rw [genericPoint_eq_of_isOpenImmersion]
      exact genericPoint_mem_basicOpen hqs
    have h1 : genericPoint V ∈ V.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen (e q) := by
      rw [Scheme.Opens.toSpecΓ_preimage_basicOpen]
      exact hη
    exact h1 hq
  have hV : IsAffineOpen V := isAffine_of_isAffineHom σ
  refine ⟨hV, ?_⟩
  have he : e.hom.Finite := by
    have h1 : e = (Scheme.ΓSpecIso _).inv ≫ σ.appTop ≫ V.topIso.hom := by
      rw [hσ, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rw [h1, CommRingCat.hom_comp, CommRingCat.hom_comp]
    refine (RingHom.Finite.comp ?_ (Scheme.Hom.finite_appTop σ)).comp ?_
    · exact RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).surjective
    · exact RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).surjective
  let e' : Polynomial k →ₐ[k] Algebra.adjoin k {s} := (Polynomial.aeval s).codRestrict _
    fun q ↦ q.aeval_mem_adjoin_singleton k s
  exact RingHom.finite_algebraMap.mp (RingHom.Finite.of_comp_finite (f := e'.toRingHom)
    (g := algebraMap (Algebra.adjoin k {s}) Γ(X, V)) he)

/-- If a finitely generated algebra is integral over `k[x]`, it is finite over `k[x ^ N]`. -/
private theorem finite_adjoin_pow {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (x : A) [Algebra.IsIntegral (Algebra.adjoin k {x}) A] {N : ℕ}
    (hN : 0 < N) : Module.Finite (Algebra.adjoin k {x ^ N}) A := by
  have : Algebra.IsIntegral (Algebra.adjoin k {x ^ N}) A := by
    let C := integralClosure (Algebra.adjoin k {x ^ N}) A
    have hx : x ∈ C := by
      refine IsIntegral.of_pow hN ?_
      exact isIntegral_algebraMap (R := Algebra.adjoin k {x ^ N})
        (x := ⟨x ^ N, Algebra.self_mem_adjoin_singleton k _⟩)
    have hle : Algebra.adjoin k {x} ≤ C.restrictScalars k :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)
    refine ⟨fun a ↦ isIntegral_trans (A := C) a ?_⟩
    exact (Algebra.IsIntegral.isIntegral (R := Algebra.adjoin k {x}) a).map_of_comp_eq
      (Subalgebra.inclusion hle).toRingHom (RingHom.id A) rfl
  have : Algebra.FiniteType (Algebra.adjoin k {x ^ N}) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ A
  exact Algebra.IsIntegral.finite

/-- **Two affine charts on an integral proper curve.** Let `X` be an integral scheme of dimension
one, proper over a field `k`. Then `X` is the union of two affine opens `U` and `V`, with
`t ∈ Γ(X, U)` and `s ∈ Γ(X, V)`, such that

* the principal open of `t` and the principal open of `s` are both `U ∩ V`,
* `t s = 1` on `U ∩ V`,
* `Γ(X, U)` is a finite `k[t]`-module and `Γ(X, V)` is a finite `k[s]`-module. -/
public theorem exists_affineCharts {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (π : X ⟶ Spec (.of k)) [IsProper π] (hX : topologicalKrullDim X = 1) :
    ∃ (U V : X.Opens) (t : Γ(X, U)) (s : Γ(X, V)),
      IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ ∧
      X.basicOpen t = U ⊓ V ∧ X.basicOpen s = U ⊓ V ∧
      X.presheaf.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op t *
        X.presheaf.map (homOfLE inf_le_right : U ⊓ V ⟶ V).op s = 1 ∧
      (letI := π.sectionsAlgebra U; Module.Finite (Algebra.adjoin k {t}) Γ(X, U)) ∧
      (letI := π.sectionsAlgebra V; Module.Finite (Algebra.adjoin k {s}) Γ(X, V)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace X := (quasiCompact_iff_compactSpace π).mp inferInstance
  have : IsNoetherian X := {}
  have hfinite {Z : Set X} (hZ : IsClosed Z) (hη : genericPoint X ∉ Z) : Z.Finite :=
    finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one hX.le hZ
      fun h ↦ hη (h ▸ Set.mem_univ _)
  obtain ⟨U, x, hU, hne, hint, htr⟩ := exists_affineOpen_transcendental π hX
  let := π.sectionsAlgebra U
  have hηU : genericPoint X ∈ U := RationalFunctionModules.genericPoint_mem U
  let ξ : X.functionField := X.germToFunctionField U x
  -- a power of `ξ⁻¹` vanishes at every point outside `U`
  have hUfin : ((U : Set X)ᶜ).Finite := hfinite U.isOpen.isClosed_compl fun h ↦ h hηU
  obtain ⟨N, hN, hNz⟩ : ∃ N : ℕ, 0 < N ∧ ∀ z ∉ U,
      ∃ r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z),
        algebraMap (X.presheaf.stalk z) X.functionField r = (ξ ^ N)⁻¹ := by
    choose! n hn0 r hr hr' using fun z (hz : z ∉ U) ↦
      exists_inv_pow_mem_stalk π hX.le hU x hint hz
    refine ⟨∏ z ∈ hUfin.toFinset, n z, Finset.prod_pos fun z hz ↦ hn0 z (by simpa using hz),
      fun z hz ↦ ?_⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n (show z ∈ hUfin.toFinset by simpa using hz)
    refine ⟨r z ^ c, Ideal.pow_mem_of_mem _ (hr z hz) c (Nat.pos_of_ne_zero ?_), ?_⟩
    · rintro rfl
      rw [mul_zero] at hc
      exact (Finset.prod_pos fun z hz ↦ hn0 z (by simpa using hz)).ne' hc
    · rw [map_pow, hr' z hz, hc, pow_mul, inv_pow]
  let t : Γ(X, U) := x ^ N
  have ht : X.germToFunctionField U t = ξ ^ N := map_pow (X.germToFunctionField U).hom x N
  have hx0 : x ≠ 0 := fun h ↦ htr (h ▸ isAlgebraic_zero)
  have hηt : genericPoint X ∈ X.basicOpen t := genericPoint_mem_basicOpen (pow_ne_zero N hx0)
  have ht0 : ξ ^ N ≠ 0 := pow_ne_zero N fun h ↦
    hx0 (X.germToFunctionField_injective U (h.trans (map_zero _).symm))
  -- the second chart is the complement of the zeros of `t` on `U`
  have hS : IsClosed ((U : Set X) \ X.basicOpen t) := by
    have hfin : ((X.basicOpen t : Set X)ᶜ).Finite :=
      hfinite (X.basicOpen t).isOpen.isClosed_compl fun h ↦ h hηt
    rw [← Set.biUnion_of_singleton ((U : Set X) \ X.basicOpen t)]
    exact (hfin.subset fun y (hy : y ∈ (U : Set X) \ X.basicOpen t) ↦ hy.2).isClosed_biUnion
      fun y hy ↦ (isClosed_singleton_or_eq_genericPoint_of_topologicalKrullDim_le_one
        hX.le y).resolve_right fun h ↦ hy.2 (h ▸ hηt)
  let V : X.Opens := ⟨((U : Set X) \ X.basicOpen t)ᶜ, hS.isOpen_compl⟩
  have hηV : genericPoint X ∈ V := fun h ↦ h.2 hηt
  have hηW : genericPoint X ∈ U ⊓ V := ⟨hηU, hηV⟩
  have : Nonempty V := ⟨⟨_, hηV⟩⟩
  have hDt : X.basicOpen t = U ⊓ V := by
    ext y
    exact ⟨fun hy ↦ ⟨X.basicOpen_le t hy, fun h ↦ h.2 hy⟩,
      fun hy ↦ by_contra fun h ↦ hy.2 ⟨hy.1, h⟩⟩
  have hUV : U ⊔ V = ⊤ := by
    refine top_le_iff.mp fun y _ ↦ ?_
    by_cases hy : y ∈ U
    · exact Or.inl hy
    · exact Or.inr fun h ↦ hy h.1
  obtain ⟨s, hs⟩ : ∃ s : Γ(X, V), X.germToFunctionField V s = (ξ ^ N)⁻¹ := by
    refine Internal.exists_germToFunctionField_eq V _ fun y hy ↦ ?_
    by_cases hyU : y ∈ U
    · have hyt : y ∈ X.basicOpen t := by_contra fun h ↦ hy ⟨hyU, h⟩
      have hu : IsUnit (X.presheaf.germ U y hyU t) := (X.mem_basicOpen t y hyU).mp hyt
      refine ⟨hu.unit⁻¹.1, ?_⟩
      rw [map_units_inv, IsUnit.unit_spec, X.algebraMap_germ_eq_germToFunctionField hyU, ht]
    · obtain ⟨r, -, hr⟩ := hNz y hyU
      exact ⟨r, hr⟩
  have hts : X.presheaf.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op t *
        X.presheaf.map (homOfLE inf_le_right : U ⊓ V ⟶ V).op s = 1 := by
    apply germ_injective_of_isIntegral X (genericPoint X) hηW
    rw [map_mul, X.presheaf.germ_res_apply, X.presheaf.germ_res_apply, map_one]
    exact (congrArg₂ (· * ·) ht hs).trans (mul_inv_cancel₀ ht0)
  have hDs : X.basicOpen s = U ⊓ V := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have hyV : y ∈ V := X.basicOpen_le s hy
      refine ⟨by_contra fun hyU ↦ ?_, hyV⟩
      obtain ⟨r, hr, hr'⟩ := hNz y hyU
      have hu : IsUnit (X.presheaf.germ V y hyV s) := (X.mem_basicOpen s y hyV).mp hy
      have : r = X.presheaf.germ V y hyV s := by
        apply IsFractionRing.injective (X.presheaf.stalk y) X.functionField
        rw [hr', X.algebraMap_germ_eq_germToFunctionField hyV, hs]
      exact hr (this ▸ hu)
    · refine (X.mem_basicOpen s y hy.2).mpr (IsUnit.of_mul_eq_one_right
        (X.presheaf.germ U y hy.1 t) ?_)
      rw [← X.presheaf.germ_res_apply (homOfLE inf_le_left : U ⊓ V ⟶ U) y hy t,
        ← X.presheaf.germ_res_apply (homOfLE inf_le_right : U ⊓ V ⟶ V) y hy s, ← map_mul, hts,
        map_one]
  have hst : letI := π.sectionsAlgebra V; Transcendental k s := by
    let := π.sectionsAlgebra V
    let := π.sectionsAlgebra (U ⊓ V)
    intro hsa
    have : Nonempty (U ⊓ V : X.Opens) := ⟨⟨_, hηW⟩⟩
    have h1 : IsAlgebraic k (X.presheaf.map (homOfLE inf_le_right : U ⊓ V ⟶ V).op s) :=
      hsa.algHom (π.sectionsRestrictAlgHom inf_le_right)
    let := invertibleOfLeftInverse _ _ hts
    have h2 := h1.invOf
    refine htr.pow hN ((isAlgebraic_algHom_iff (π.sectionsRestrictAlgHom inf_le_left)
      (map_injective_of_isIntegral X (homOfLE inf_le_left : U ⊓ V ⟶ U))).mp ?_)
    exact h2
  obtain ⟨hV, hVfin⟩ :=
    isAffineOpen_and_finite π hX.le hUV t s (hDt.le.trans inf_le_right) hts hst
  have := finiteType_sections π hU
  exact ⟨U, V, t, s, hU, hV, hUV, hDt, hDs, hts, finite_adjoin_pow x hN, hVfin⟩

/-! ### Finiteness of the cohomology of vector bundles on an integral proper curve -/

section Cohomology

variable {X : Scheme.{u}}

section Restriction

variable (M : X.Modules) {N : X.Modules} {U V W : X.Opens}

/-- Restriction of the sections of a sheaf of modules. -/
private abbrev res (h : V ≤ U) (x : Γ(M, U)) : Γ(M, V) := M.presheaf.map (homOfLE h).op x

/-- Restriction of regular functions. -/
private abbrev resO (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) := (X.presheaf.map (homOfLE h).op).hom

private theorem res_res (h : V ≤ U) (k : W ≤ V) (x : Γ(M, U)) :
    res M k (res M h x) = res M (k.trans h) x := by
  change (M.presheaf.map (homOfLE h).op ≫ M.presheaf.map (homOfLE k).op) x = _
  rw [← Functor.map_comp]
  rfl

private theorem res_add (h : V ≤ U) (x y : Γ(M, U)) : res M h (x + y) = res M h x + res M h y :=
  map_add _ x y

private theorem res_sub (h : V ≤ U) (x y : Γ(M, U)) : res M h (x - y) = res M h x - res M h y :=
  map_sub _ x y

private theorem res_smul (h : V ≤ U) (a : Γ(X, U)) (x : Γ(M, U)) :
    res M h (a • x) = resO h a • res M h x :=
  M.map_smul _ _ _

private theorem resO_resO (h : V ≤ U) (k : W ≤ V) (x : Γ(X, U)) :
    resO k (resO h x) = resO (k.trans h) x := by
  change (X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE k).op).hom x = _
  rw [← Functor.map_comp]
  rfl

private theorem app_res (φ : M ⟶ N) (h : V ≤ U) (x : Γ(M, U)) :
    φ.app V (res M h x) = res N h (φ.app U x) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) x

variable {M}

private theorem section_ext {ι : Type*} (V : ι → X.Opens) (hV : ∀ i, V i ≤ U) (hU : U ≤ ⨆ i, V i)
    {x y : Γ(M, U)} (h : ∀ i, res M (hV i) x = res M (hV i) y) : x = y :=
  TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ V U (fun i ↦ homOfLE (hV i)) hU x y h

private theorem exists_glue {ι : Type*} (V : ι → X.Opens) (hV : ∀ i, V i ≤ U) (hU : U ≤ ⨆ i, V i)
    (x : ∀ i, Γ(M, V i))
    (h : ∀ i j, res M (inf_le_left : V i ⊓ V j ≤ V i) (x i) =
      res M (inf_le_right : V i ⊓ V j ≤ V j) (x j)) :
    ∃ y : Γ(M, U), ∀ i, res M (hV i) y = x i := by
  obtain ⟨y, hy, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩ V U
    (fun i ↦ homOfLE (hV i)) hU x h
  exact ⟨y, hy⟩

private theorem section_ext_two (hUV : U ⊔ V = ⊤) {x y : Γ(M, ⊤)}
    (hU : res M (le_top : U ≤ ⊤) x = res M le_top y)
    (hV : res M (le_top : V ≤ ⊤) x = res M le_top y) : x = y := by
  refine section_ext (fun b : Bool ↦ cond b U V) (fun _ ↦ le_top) ?_ ?_
  · rw [iSup_bool_eq]
    exact hUV.ge
  · rintro (_ | _)
    exacts [hV, hU]

private theorem exists_glue_two (hUV : U ⊔ V = ⊤) (x : Γ(M, U)) (y : Γ(M, V))
    (h : res M (inf_le_left : U ⊓ V ≤ U) x = res M (inf_le_right : U ⊓ V ≤ V) y) :
    ∃ z : Γ(M, ⊤), res M le_top z = x ∧ res M le_top z = y := by
  obtain ⟨z, hz⟩ := exists_glue (M := M) (U := ⊤) (fun b : Bool ↦ cond b U V) (fun _ ↦ le_top)
    (by rw [iSup_bool_eq]; exact hUV.ge) (fun b ↦ match b with | true => x | false => y) (by
      rintro (_ | _) (_ | _)
      · rfl
      · change res M (inf_le_left : V ⊓ U ≤ V) y = res M (inf_le_right : V ⊓ U ≤ U) x
        rw [← res_res M (inf_le_right : U ⊓ V ≤ V) (inf_comm V U).le, ← h, res_res]
      · exact h
      · rfl)
  exact ⟨z, hz true, hz false⟩

end Restriction

section AffineOpens

/-- Restriction of sections from every affine open to a principal open of it is localization. -/
private def Localizes (E : X.Modules) : Prop :=
  ∀ (W : X.Opens), IsAffineOpen W → ∀ g : Γ(X, W),
    IsLocalizedModule.Away g (E.val.map (homOfLE (X.basicOpen_le g)).op).hom

/-- Sections of a vector bundle localize. This mirrors the private lemma `basic_restriction` in
`VectorBundleTrace`. -/
private theorem localizes_of_isVectorBundle {E : X.Modules} {r : ℕ} (hE : IsVectorBundle E r) :
    Localizes E := by
  intro U hU f
  apply Scheme.Modules.isLocalizedModule_basicOpen_of_locally E U f _ hU
  intro x
  obtain ⟨V, hxV, e, he⟩ := hE.exists_basis x
  refine ⟨V, hxV, fun W hW hWV g ↦ ?_⟩
  have hDW := X.basicOpen_le g
  obtain ⟨b, hb⟩ := he W hWV
  obtain ⟨c, hc⟩ := he (X.basicOpen g) (hDW.trans hWV)
  let : Module Γ(X, W) Γ(E, X.basicOpen g) :=
    Module.compHom _ (algebraMap Γ(X, W) Γ(X, X.basicOpen g))
  have : IsScalarTower Γ(X, W) Γ(X, X.basicOpen g) Γ(E, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := hW.isLocalization_basicOpen g
  let ρ : Γ(E, W) →ₗ[Γ(X, W)] Γ(E, X.basicOpen g) := (E.val.map (homOfLE hDW).op).hom
  let l := Finsupp.linearCombination Γ(X, W) (c : Fin r → Γ(E, X.basicOpen g))
  have : IsLocalizedModule.Away g l :=
    (isLocalizedModule_iff_isBaseChange (.powers g) Γ(X, X.basicOpen g) l).mpr
      (IsBaseChange.of_basis Γ(X, W) c)
  have eq : ρ = l ∘ₗ b.repr.toLinearMap := b.ext fun i ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, l,
      Finsupp.linearCombination_single, one_smul]
    change res E hDW (b i) = c i
    rw [hb, hc]
    exact res_res E hWV hDW (e i)
  change IsLocalizedModule.Away g ρ
  rw [eq]
  exact IsLocalizedModule.of_linearEquiv_right _ l b.repr

/-- The sections of a vector bundle over an affine open are a finite module. -/
public theorem finite_sections_of_isVectorBundle {E : X.Modules} {r : ℕ}
    (hE : IsVectorBundle E r) {U : X.Opens} (hU : IsAffineOpen U) :
    Module.Finite Γ(X, U) Γ(E, U) := by
  let t : Set Γ(X, U) := {f | Module.Finite Γ(X, X.basicOpen f) Γ(E, X.basicOpen f)}
  have ht : Ideal.span t = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨V, hxV, e, he⟩ := hE.exists_basis x
    obtain ⟨f, hfV, hxf⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    obtain ⟨b, -⟩ := he (X.basicOpen f) hfV
    exact Opens.mem_iSup.mpr ⟨⟨f, Module.Finite.of_basis b⟩, hxf⟩
  let (f : t) : Module Γ(X, U) Γ(E, X.basicOpen f.1) :=
    Module.compHom _ (algebraMap Γ(X, U) Γ(X, X.basicOpen f.1))
  have (f : t) : IsScalarTower Γ(X, U) Γ(X, X.basicOpen f.1) Γ(E, X.basicOpen f.1) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have (f : t) : IsLocalization.Away f.1 Γ(X, X.basicOpen f.1) := hU.isLocalization_basicOpen f.1
  let ρ (f : t) : Γ(E, U) →ₗ[Γ(X, U)] Γ(E, X.basicOpen f.1) :=
    (E.val.map (homOfLE (X.basicOpen_le f.1)).op).hom
  have (f : t) : IsLocalizedModule.Away f.1 (ρ f) :=
    localizes_of_isVectorBundle hE U hU f.1
  exact Module.Finite.of_localizationSpan' t ht ρ fun f ↦ f.2

private theorem Localizes.exists_res_eq {E : X.Modules} (hE : Localizes E) {W W' : X.Opens}
    (hW : IsAffineOpen W) (g : Γ(X, W)) (h : W' = X.basicOpen g) (hle : W' ≤ W) (l : Γ(E, W')) :
    ∃ (n : ℕ) (y : Γ(E, W)), res E hle y = resO hle (g ^ n) • l := by
  subst h
  have := hE W hW g
  obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalizedModule.surj (.powers g)
    (E.val.map (homOfLE (X.basicOpen_le g)).op).hom l
  exact ⟨n, y, hy.symm⟩

private theorem Localizes.exists_smul_eq_zero {E : X.Modules} (hE : Localizes E) {W W' : X.Opens}
    (hW : IsAffineOpen W) (g : Γ(X, W)) (h : W' = X.basicOpen g) (hle : W' ≤ W) (y : Γ(E, W))
    (hy : res E hle y = 0) : ∃ n : ℕ, g ^ n • y = 0 := by
  subst h
  have := hE W hW g
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers g)
    (E.val.map (homOfLE (X.basicOpen_le g)).op).hom).mp hy
  exact ⟨n, hn⟩

/-- The sequence `0 ⟶ E ⟶ A ⟶ B ⟶ C` of sheaves of modules is exact, in terms of sections: exact
over every open at `E` and `A`, and locally exact at `B`. -/
private structure ExactOnSections {E A B C : X.Modules} (i : E ⟶ A) (d₀ : A ⟶ B) (d₁ : B ⟶ C) :
    Prop where
  injective (W : X.Opens) : Function.Injective (i.app W)
  app_app (W : X.Opens) (l : Γ(E, W)) : d₀.app W (i.app W l) = 0
  exists_eq (W : X.Opens) (a : Γ(A, W)) (ha : d₀.app W a = 0) : ∃ l, i.app W l = a
  exists_local (W : X.Opens) (b : Γ(B, W)) (hb : d₁.app W b = 0) (x : X) (hx : x ∈ W) :
    ∃ (V : X.Opens) (h : V ≤ W) (a : Γ(A, V)), x ∈ V ∧ d₀.app V a = res B h b

variable {E A B C : X.Modules} {i : E ⟶ A} {d₀ : A ⟶ B} {d₁ : B ⟶ C}

/-- Over an affine open, a section of `B` killed by `d₁` is the image of a section of `A`. -/
private theorem ExactOnSections.exists_app_eq (H : ExactOnSections i d₀ d₁) (hE : Localizes E)
    {U : X.Opens} (hU : IsAffineOpen U) (z : Γ(B, U)) (hz : d₁.app U z = 0) :
    ∃ a : Γ(A, U), d₀.app U a = z := by
  -- a finite cover by principal opens on which `z` lifts
  let s : Set Γ(X, U) := {f | ∃ a : Γ(A, X.basicOpen f), d₀.app _ a = res B (X.basicOpen_le f) z}
  have hs : Ideal.span s = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨W, hWU, a, hxW, ha⟩ := H.exists_local U z hz x hx
    obtain ⟨f, hfW, hxf⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hx
    refine Opens.mem_iSup.mpr ⟨⟨f, res A hfW a, ?_⟩, hxf⟩
    rw [app_res, ha, res_res]
  obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
  choose a ha using fun f : t ↦ hts f.2
  let V (f : t) : X.Opens := X.basicOpen f.1
  have hV (f : t) : V f ≤ U := X.basicOpen_le f.1
  have hVaff (f : t) : IsAffineOpen (V f) := hU.basicOpen f.1
  have hVU : U ≤ ⨆ f, V f := (hU.self_le_iSup_basicOpen_iff).mpr ht
  have hVD (W : X.Opens) (hW : W ≤ U) (f : t) :
      W ⊓ V f = X.basicOpen (resO hW f.1) := (X.basicOpen_res f.1 (homOfLE hW).op).symm
  -- the ideal of the functions `g` such that `g • z` lifts
  let J : Ideal Γ(X, U) :=
    { carrier := {g | ∃ a : Γ(A, U), d₀.app U a = g • z}
      zero_mem' := ⟨0, by rw [map_zero, zero_smul]⟩
      add_mem' := by
        rintro g h ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by rw [map_add, ha, hb, add_smul]⟩
      smul_mem' := by
        rintro c g ⟨a, ha⟩
        exact ⟨c • a, by rw [Scheme.Modules.Hom.app_smul, ha, smul_smul, smul_eq_mul]⟩ }
  suffices hJ : J.radical = ⊤ by
    obtain ⟨a, ha⟩ := (Ideal.eq_top_iff_one J).mp (Ideal.radical_eq_top.mp hJ)
    exact ⟨a, by rw [ha, one_smul]⟩
  refine top_unique (ht.ge.trans (Ideal.span_le.mpr fun f₀ hf₀ ↦ ?_))
  lift f₀ to t using hf₀
  -- after multiplication by a power of `f₀`, the lift over `V f₀` extends to every `V k`
  have h1 (k : t) : ∀ᶠ n in Filter.atTop, ∃ b : Γ(A, V k),
      d₀.app _ b = resO (hV k) (f₀.1 ^ n) • res B (hV k) z ∧
      res A (inf_le_left : V k ⊓ V f₀ ≤ V k) b =
        resO ((inf_le_left : V k ⊓ V f₀ ≤ V k).trans (hV k)) (f₀.1 ^ n) •
          res A (inf_le_right : V k ⊓ V f₀ ≤ V f₀) (a f₀) := by
    obtain ⟨l, hl⟩ := H.exists_eq (V k ⊓ V f₀) (res A inf_le_right (a f₀) - res A inf_le_left (a k))
      (by rw [map_sub, app_res, app_res, ha, ha, res_res, res_res, sub_self])
    obtain ⟨n₀, y, hy⟩ := hE.exists_res_eq (hVaff k) (resO (hV k) f₀.1) (hVD _ (hV k) f₀)
      inf_le_left l
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    refine ⟨resO (hV k) (f₀.1 ^ n) • a k + i.app _ (resO (hV k) (f₀.1 ^ (n - n₀)) • y), ?_, ?_⟩
    · rw [map_add, H.app_app, add_zero, Scheme.Modules.Hom.app_smul, ha]
    · rw [res_add, res_smul, ← app_res, res_smul, hy, smul_smul, ← map_pow (resO (hV k)),
        resO_resO, resO_resO, resO_resO, ← map_mul, ← pow_add, Nat.sub_add_cancel hn,
        Scheme.Modules.Hom.app_smul, hl, ← smul_add, add_sub_cancel]
  obtain ⟨N, hN⟩ := (Filter.eventually_all.mpr h1).exists
  choose b hb hb' using hN
  have hb'' (k : t) (W : X.Opens) (h₁ : W ≤ V k) (h₂ : W ≤ V f₀) :
      res A h₁ (b k) = resO (h₁.trans (hV k)) (f₀.1 ^ N) • res A h₂ (a f₀) := by
    rw [← res_res A inf_le_left (le_inf h₁ h₂), hb', res_smul, resO_resO, res_res]
  -- the extensions agree on overlaps after multiplication by a further power of `f₀`
  have h2 (k l : t) : ∀ᶠ m in Filter.atTop,
      resO ((inf_le_left : V k ⊓ V l ≤ V k).trans (hV k)) (f₀.1 ^ m) •
        (res A (inf_le_left : V k ⊓ V l ≤ V k) (b k) -
          res A (inf_le_right : V k ⊓ V l ≤ V l) (b l)) = 0 := by
    have hle : V k ⊓ V l ≤ U := inf_le_left.trans (hV k)
    have hWaff : IsAffineOpen (V k ⊓ V l) := by
      rw [hVD _ (hV k) l]
      exact (hVaff k).basicOpen _
    obtain ⟨e, he⟩ := H.exists_eq (V k ⊓ V l) (res A inf_le_left (b k) - res A inf_le_right (b l))
      (by rw [map_sub, app_res, app_res, hb, hb, res_smul, res_smul, resO_resO, resO_resO, res_res,
        res_res, sub_self])
    obtain ⟨m₀, hm₀⟩ := hE.exists_smul_eq_zero hWaff (resO hle f₀.1) (hVD _ hle f₀) inf_le_left e
      (H.injective _ (by
        rw [map_zero, app_res, he, res_sub, res_res, res_res, hb'' k _ _ inf_le_right,
          hb'' l _ _ inf_le_right, sub_self]))
    filter_upwards [Filter.eventually_ge_atTop m₀] with m hm
    rw [← he, ← Scheme.Modules.Hom.app_smul, map_pow, ← Nat.sub_add_cancel hm, pow_add, mul_smul,
      hm₀, smul_zero, map_zero]
  obtain ⟨M, hM⟩ := (Filter.eventually_all.mpr fun k ↦ Filter.eventually_all.mpr (h2 k)).exists
  obtain ⟨c, hc⟩ := exists_glue V hV hVU (fun k ↦ resO (hV k) (f₀.1 ^ M) • b k) (fun k l ↦ by
    rw [res_smul, res_smul, resO_resO, resO_resO, ← sub_eq_zero, ← smul_sub]
    exact hM k l)
  refine ⟨M + N, c, section_ext V hV hVU fun k ↦ ?_⟩
  rw [← app_res, hc, Scheme.Modules.Hom.app_smul, hb, res_smul, smul_smul, ← map_mul, pow_add]

end AffineOpens

section Exact

private theorem app_injective_of_mono {M N : X.Modules} (φ : M ⟶ N) [Mono φ] (W : X.Opens) :
    Function.Injective (φ.app W) := by
  let F : X.Modules ⥤ ModuleCat.{u} Γ(X, W) := SheafOfModules.evaluation X.ringCatSheaf (op W)
  have : PreservesFiniteLimits F :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits (R := X.ringCatSheaf) (op W)
  exact (ModuleCat.mono_iff_injective (F.map φ)).mp inferInstance

private theorem exists_app_eq_of_exact {S : ShortComplex X.Modules} (hS : S.Exact) [Mono S.f]
    (W : X.Opens) (a : Γ(S.X₂, W)) (ha : S.g.app W a = 0) : ∃ l, S.f.app W l = a := by
  let F : X.Modules ⥤ ModuleCat.{u} Γ(X, W) := SheafOfModules.evaluation X.ringCatSheaf (op W)
  have : PreservesFiniteLimits F :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits (R := X.ringCatSheaf) (op W)
  exact (ShortComplex.moduleCat_exact_iff _).mp
    (hS.map_of_mono_of_preservesKernel F inferInstance inferInstance) a ha

private theorem exists_local_app_eq_of_exact {S : ShortComplex X.Modules} (hS : S.Exact)
    (W : X.Opens) (a : Γ(S.X₂, W)) (ha : S.g.app W a = 0) (x : X) (hx : x ∈ W) :
    ∃ (V : X.Opens) (h : V ≤ W) (b : Γ(S.X₁, V)), x ∈ V ∧ S.f.app V b = res S.X₂ h a := by
  let T := ShortComplex.mk (kernel.ι S.g) S.g (kernel.condition _)
  have hT : T.Exact := T.exact_of_f_is_kernel (kernelIsKernel S.g)
  have : Mono T.f := inferInstanceAs (Mono (kernel.ι S.g))
  obtain ⟨c, hc⟩ := exists_app_eq_of_exact hT W a ha
  obtain ⟨V, h, hxV, b, hb⟩ := (Scheme.Modules.Hom.epi_iff_locallySurjective
    (kernel.lift S.g S.f S.zero)).mp hS.epi_kernelLift W c x hx
  refine ⟨V, h, b, hxV, ?_⟩
  have h1 : S.f = kernel.lift S.g S.f S.zero ≫ kernel.ι S.g := (kernel.lift_ι _ _ _).symm
  rw [← hc, ← app_res]
  refine (congrArg (fun φ : S.X₁ ⟶ S.X₂ ↦ φ.app V b) h1).trans ?_
  exact congrArg ((kernel.ι S.g).app V) hb

/-- The start of an injective resolution is exact on sections. -/
private theorem exactOnSections {E : X.Modules} (I : InjectiveResolution E) :
    ExactOnSections (I.ι.f 0) (I.cocomplex.d 0 1) (I.cocomplex.d 1 2) where
  injective := app_injective_of_mono (I.ι.f 0)
  app_app W l := congrArg (fun φ : _ ⟶ I.cocomplex.X 1 ↦ φ.app W l) I.ι_f_zero_comp_complex_d
  exists_eq := exists_app_eq_of_exact (S := .mk _ _ I.ι_f_zero_comp_complex_d)
    (ShortComplex.exact_of_f_is_kernel _ I.isLimitKernelFork)
  exists_local := exists_local_app_eq_of_exact (I.exact_succ 0)

end Exact

section Cech

open TwoChartCech in
/-- With two charts as in `TwoChartCech.Sections.finite_H0_of_chartFinite`, the restrictions from
the charts generate the sections over the overlap up to a finitely generated submodule. The private
lemma `finite_H1` in `TwoChartCech` states this for the Čech `H¹`. -/
private theorem exists_fg_sup_eq_top {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R}
    (S : Sections.{u, v, w} 𝒰) (f : 𝒰.A0) (g : 𝒰.A1) (hfg : 𝒰.ρ0 f * 𝒰.ρ1 g = 1)
    (hfin : Module.Finite (Algebra.adjoin R ({f} : Set 𝒰.A0)) S.M0)
    (hloc0 : ∀ m : S.M01, ∃ n : ℕ, 𝒰.ρ0 f ^ n • m ∈ LinearMap.range S.r0)
    (hloc1 : ∀ m : S.M01, ∃ n : ℕ, 𝒰.ρ1 g ^ n • m ∈ LinearMap.range S.r1) :
    ∃ G : Submodule R S.M01, G.FG ∧ LinearMap.range S.r0 ⊔ LinearMap.range S.r1 ⊔ G = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := hfin
  have hgf : 𝒰.ρ1 g * 𝒰.ρ0 f = 1 := by rw [mul_comm, hfg]
  -- a power of `g` sends the images of the generators to restrictions from the second chart
  have h1 (e : S.M0) : ∀ᶠ n in Filter.atTop, 𝒰.ρ1 g ^ n • S.r0 e ∈ LinearMap.range S.r1 := by
    obtain ⟨n, y, hy⟩ := hloc1 (S.r0 e)
    filter_upwards [Filter.eventually_ge_atTop n] with m hm
    refine ⟨g ^ (m - n) • y, ?_⟩
    rw [S.r1_smul, hy, smul_smul, map_pow, ← pow_add, Nat.sub_add_cancel hm]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Filter.eventually_all_finset s).mpr fun e _ ↦ h1 e)
  let G : Submodule R S.M01 := Submodule.span R
    ((s ×ˢ Finset.range N).image fun x ↦ 𝒰.ρ1 g ^ x.2 • S.r0 x.1 : Finset S.M01)
  refine ⟨G, ⟨_, rfl⟩, ?_⟩
  set W := LinearMap.range S.r0 ⊔ LinearMap.range S.r1 ⊔ G with hW
  -- the elements all of whose translates by powers of `g` lie in the sum
  let T : Submodule R S.M0 :=
    { carrier := {x | ∀ n : ℕ, 𝒰.ρ1 g ^ n • S.r0 x ∈ W}
      zero_mem' := fun n ↦ by rw [map_zero, smul_zero]; exact W.zero_mem
      add_mem' := fun ha hb n ↦ by rw [map_add, smul_add]; exact W.add_mem (ha n) (hb n)
      smul_mem' := fun c x hx n ↦ by rw [map_smul, smul_comm]; exact W.smul_mem c (hx n) }
  have hTf (x : S.M0) (hx : x ∈ T) : f • x ∈ T := by
    rintro (_ | n)
    · rw [pow_zero, one_smul]
      exact Submodule.mem_sup_left (Submodule.mem_sup_left ⟨_, rfl⟩)
    · rw [S.r0_smul, smul_smul, pow_succ, mul_assoc, hgf, mul_one]
      exact hx n
  have hTa (a : Algebra.adjoin R {f}) (x : S.M0) (hx : x ∈ T) : a • x ∈ T := by
    obtain ⟨a, ha⟩ := a
    induction ha using Algebra.adjoin_induction generalizing x with
    | mem a ha => rw [Set.mem_singleton_iff] at ha; subst ha; exact hTf x hx
    | algebraMap c =>
      change algebraMap R 𝒰.A0 c • x ∈ T
      rw [algebraMap_smul]; exact T.smul_mem c hx
    | add a b _ _ ha hb =>
      change (a + b) • x ∈ T
      rw [add_smul]; exact T.add_mem (ha x hx) (hb x hx)
    | mul a b _ _ ha hb =>
      change (a * b) • x ∈ T
      rw [mul_smul]; exact ha _ (hb x hx)
  have hTs (e : S.M0) (he : e ∈ s) : e ∈ T := by
    intro n
    rcases lt_or_ge n N with hn | hn
    · exact Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(e, n), Finset.mk_mem_product he (Finset.mem_range.mpr hn), rfl⟩)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hN n hn e he))
  have hT (x : S.M0) : x ∈ T := by
    have hx : x ∈ Submodule.span (Algebra.adjoin R {f}) (s : Set S.M0) := hs ▸ trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact hTs x hx
    | zero => exact T.zero_mem
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | smul a x _ hx => exact hTa a x hx
  refine top_unique fun m _ ↦ ?_
  obtain ⟨n, x, hx⟩ := hloc0 m
  have : m = 𝒰.ρ1 g ^ n • S.r0 x := by
    rw [hx, smul_smul, ← mul_pow, hgf, one_pow, one_smul]
  exact this ▸ hT x n

private theorem finite_quotient_of_ker_le {k Z Q : Type*} [DivisionRing k] [AddCommGroup Z]
    [Module k Z] [AddCommGroup Q] [Module k Q] (B : Submodule k Z) (θ : Z →ₗ[k] Q)
    (hθ : LinearMap.ker θ ≤ B) (G : Submodule k Q) (hG : G.FG) (h : LinearMap.range θ ≤ G) :
    Module.Finite k (Z ⧸ B) := by
  have : Module.Finite k G := Module.Finite.iff_fg.mpr hG
  have : Module.Finite k (LinearMap.range θ) := Submodule.finiteDimensional_of_le h
  have : Module.Finite k (Z ⧸ LinearMap.ker θ) := Module.Finite.equiv θ.quotKerEquivRange.symm
  exact Module.Finite.of_surjective (Submodule.factor hθ) (Submodule.factor_surjective hθ)

variable {k : Type u} [Field k] (π : X ⟶ Spec (.of k))

/-- The `k`-module structure on the sections of a sheaf of modules on a `k`-scheme. -/
@[reducible] private def sectionsModule (M : X.Modules) (U : X.Opens) : Module k Γ(M, U) :=
  letI := π.sectionsAlgebra U
  Module.compHom Γ(M, U) (algebraMap k Γ(X, U))

/-- Restriction as a `k`-linear map. -/
private def resₗ (M : X.Modules) {U V : X.Opens} (h : V ≤ U) :
    letI := sectionsModule π M U; letI := sectionsModule π M V
    Γ(M, U) →ₗ[k] Γ(M, V) :=
  letI := sectionsModule π M U; letI := sectionsModule π M V
  { toFun := res M h
    map_add' := res_add M h
    map_smul' c x := (res_smul M h _ x).trans
      (letI := π.sectionsAlgebra U; letI := π.sectionsAlgebra V
        congrArg (· • res M h x) ((π.sectionsRestrictAlgHom h).commutes c)) }

/-- Restriction of global sections as a `k`-linear map. -/
private def resTopₗ (M : X.Modules) (U : X.Opens) :
    letI := sectionsModule π M U
    (sectionsFunctor π).obj M →ₗ[k] Γ(M, U) :=
  letI := sectionsModule π M U
  { toFun x := res M le_top x
    map_add' := res_add M le_top
    map_smul' _ x := res_smul M le_top _ x }

/-- A morphism on sections as a `k`-linear map. -/
private def appₗ {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) :
    letI := sectionsModule π M U; letI := sectionsModule π N U
    Γ(M, U) →ₗ[k] Γ(N, U) :=
  letI := sectionsModule π M U; letI := sectionsModule π N U
  { toFun := φ.app U
    map_add' := map_add _
    map_smul' _ x := φ.app_smul _ x }

variable (U V : X.Opens)

/-- The coordinate rings of two charts. -/
private def chartCover : TwoChartCech.Cover.{u, u} k where
  A0 := Γ(X, U)
  A1 := Γ(X, V)
  A01 := Γ(X, U ⊓ V)
  A0_algebra := π.sectionsAlgebra U
  A1_algebra := π.sectionsAlgebra V
  A01_algebra := π.sectionsAlgebra (U ⊓ V)
  ρ0 := π.sectionsRestrictAlgHom inf_le_left
  ρ1 := π.sectionsRestrictAlgHom inf_le_right

/-- The sections of a sheaf of modules over two charts. -/
private def chartSections (E : X.Modules) :
    TwoChartCech.Sections.{u, u, u} (chartCover π U V) where
  M0 := Γ(E, U)
  M1 := Γ(E, V)
  M01 := Γ(E, U ⊓ V)
  M0_module := sectionsModule π E U
  M1_module := sectionsModule π E V
  M01_module := sectionsModule π E (U ⊓ V)
  M0_moduleA := inferInstanceAs (Module Γ(X, U) Γ(E, U))
  M1_moduleA := inferInstanceAs (Module Γ(X, V) Γ(E, V))
  M01_moduleA := inferInstanceAs (Module Γ(X, U ⊓ V) Γ(E, U ⊓ V))
  M0_tower := letI : Module (chartCover π U V).A0 Γ(E, U) :=
      inferInstanceAs (Module Γ(X, U) Γ(E, U))
    letI := sectionsModule π E U
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  M1_tower := letI : Module (chartCover π U V).A1 Γ(E, V) :=
      inferInstanceAs (Module Γ(X, V) Γ(E, V))
    letI := sectionsModule π E V
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  M01_tower := letI : Module (chartCover π U V).A01 Γ(E, U ⊓ V) :=
      inferInstanceAs (Module Γ(X, U ⊓ V) Γ(E, U ⊓ V))
    letI := sectionsModule π E (U ⊓ V)
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  r0 := resₗ π E inf_le_left
  r1 := resₗ π E inf_le_right
  r0_smul (a : Γ(X, U)) (x : Γ(E, U)) := by exact res_smul E inf_le_left a x
  r1_smul (a : Γ(X, V)) (x : Γ(E, V)) := by exact res_smul E inf_le_right a x

variable {U V}

/-- Čech finiteness for the charts of `exists_affineCharts`: the global sections are
finite-dimensional, and the restrictions from the two charts generate the sections over the overlap
up to a finite-dimensional space. -/
private theorem finite_sections_and_overlap {E : X.Modules} (hE : Localizes E)
    (hEfin : ∀ W : X.Opens, IsAffineOpen W → Module.Finite Γ(X, W) Γ(E, W))
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) (t : Γ(X, U)) (s : Γ(X, V))
    (hDt : X.basicOpen t = U ⊓ V) (hDs : X.basicOpen s = U ⊓ V)
    (hts : resO (inf_le_left : U ⊓ V ≤ U) t * resO (inf_le_right : U ⊓ V ≤ V) s = 1)
    (htfin : letI := π.sectionsAlgebra U; Module.Finite (Algebra.adjoin k {t}) Γ(X, U))
    (hsfin : letI := π.sectionsAlgebra V; Module.Finite (Algebra.adjoin k {s}) Γ(X, V)) :
    letI := sectionsModule π E (U ⊓ V)
    Module.Finite k ((sectionsFunctor π).obj E) ∧ ∃ G : Submodule k Γ(E, U ⊓ V), G.FG ∧
      ∀ l, ∃ x y, ∃ g ∈ G, res E inf_le_left x + res E inf_le_right y + g = l := by
  let S := chartSections π U V E
  have hfin0 : Module.Finite (Algebra.adjoin k ({t} : Set (chartCover π U V).A0)) S.M0 := by
    have h1 : Module.Finite (Algebra.adjoin k ({t} : Set (chartCover π U V).A0))
      (chartCover π U V).A0 := htfin
    have h2 : Module.Finite (chartCover π U V).A0 S.M0 := hEfin U hU
    exact Module.Finite.trans (chartCover π U V).A0 S.M0
  have hfin1 : Module.Finite (Algebra.adjoin k ({s} : Set (chartCover π U V).A1)) S.M1 := by
    have h1 : Module.Finite (Algebra.adjoin k ({s} : Set (chartCover π U V).A1))
      (chartCover π U V).A1 := hsfin
    have h2 : Module.Finite (chartCover π U V).A1 S.M1 := hEfin V hV
    exact Module.Finite.trans (chartCover π U V).A1 S.M1
  have hloc0 (m : S.M01) : ∃ n : ℕ, (chartCover π U V).ρ0 t ^ n • m ∈ LinearMap.range S.r0 := by
    obtain ⟨n, y, hy⟩ := hE.exists_res_eq hU t hDt.symm inf_le_left m
    exact ⟨n, y, hy.trans (by rw [map_pow]; rfl)⟩
  have hloc1 (m : S.M01) : ∃ n : ℕ, (chartCover π U V).ρ1 s ^ n • m ∈ LinearMap.range S.r1 := by
    obtain ⟨n, y, hy⟩ := hE.exists_res_eq hV s hDs.symm inf_le_right m
    exact ⟨n, y, hy.trans (by rw [map_pow]; rfl)⟩
  constructor
  · have hfin : Module.Finite k S.H0 := S.finite_H0_of_chartFinite t s hts hfin0 hfin1 hloc0 hloc1
      (hE.exists_smul_eq_zero hU t hDt.symm inf_le_left)
      (hE.exists_smul_eq_zero hV s hDs.symm inf_le_right)
    let φ : (sectionsFunctor π).obj E →ₗ[k] S.H0 :=
      { toFun x := ⟨(res E (le_top : U ≤ ⊤) x, res E (le_top : V ≤ ⊤) x),
          (S.mem_H0_iff _).mpr ((res_res E _ _ x).trans (res_res E _ _ x).symm)⟩
        map_add' x y := Subtype.ext (Prod.ext (res_add E le_top x y) (res_add E le_top x y))
        map_smul' c x := Subtype.ext (Prod.ext
          (letI := sectionsModule π E U; (resTopₗ π E U).map_smul c x)
          (letI := sectionsModule π E V; (resTopₗ π E V).map_smul c x)) }
    exact Module.Finite.of_injective φ fun x y hxy ↦ section_ext_two hUV
      (congrArg (fun z ↦ z.1.1) hxy) (congrArg (fun z ↦ z.1.2) hxy)
  · obtain ⟨G, hG, hGtop⟩ := exists_fg_sup_eq_top S t s hts hfin0 hloc0 hloc1
    refine ⟨G, hG, fun l ↦ ?_⟩
    let l' : S.M01 := l
    have hl : l' ∈ LinearMap.range S.r0 ⊔ LinearMap.range S.r1 ⊔ G := hGtop ▸ Submodule.mem_top
    obtain ⟨_, hl₁, g, hg, h⟩ := Submodule.mem_sup.mp hl
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hl₁
    exact ⟨x, y, g, hg, h⟩

/-- The global sections of `B` killed by `d`. -/
private abbrev Cocycles {B C : X.Modules} (d : B ⟶ C) : Submodule k ((sectionsFunctor π).obj B) :=
  LinearMap.ker ((sectionsFunctor π).map d).hom

/-- A cocycle as a section over the whole scheme. -/
private def cocycleSection {B C : X.Modules} {d : B ⟶ C} (z : Cocycles π d) : Γ(B, ⊤) := z.1

private theorem app_cocycleSection {B C : X.Modules} {d : B ⟶ C} (z : Cocycles π d) :
    d.app ⊤ (cocycleSection π z) = 0 := z.2

variable {E A B C : X.Modules} {i : E ⟶ A} {d₀ : A ⟶ B} {d₁ : B ⟶ C}

/-- Cocycles lift linearly over an affine open. -/
private theorem ExactOnSections.exists_linear_lift (H : ExactOnSections i d₀ d₁) (hE : Localizes E)
    {W : X.Opens} (hW : IsAffineOpen W) :
    letI := sectionsModule π A W
    ∃ σ : Cocycles π d₁ →ₗ[k] Γ(A, W), ∀ z, d₀.app W (σ z) = res B le_top (cocycleSection π z) := by
  let := sectionsModule π A W
  let := sectionsModule π B W
  let δ : Γ(A, W) →ₗ[k] Γ(B, W) := appₗ π d₀ W
  let ρ : Cocycles π d₁ →ₗ[k] Γ(B, W) := (resTopₗ π B W).comp (Submodule.subtype _)
  have hρ (z) : ρ z ∈ LinearMap.range δ :=
    H.exists_app_eq hE hW (res B le_top (cocycleSection π z))
      (by rw [app_res, app_cocycleSection π z]; exact map_zero _)
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property δ.rangeRestrict
    (ρ.codRestrict (LinearMap.range δ) hρ) δ.surjective_rangeRestrict
  exact ⟨σ, fun z ↦ congrArg Subtype.val (LinearMap.congr_fun hσ z)⟩

/-- If two affine opens cover `X` and the restrictions from them generate the sections of `E` over
their intersection up to a finite-dimensional space, then the cocycles modulo a space containing all
coboundaries are finite-dimensional. -/
private theorem ExactOnSections.finite_quotient (H : ExactOnSections i d₀ d₁) (hE : Localizes E)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hG : letI := sectionsModule π E (U ⊓ V)
      ∃ G : Submodule k Γ(E, U ⊓ V), G.FG ∧
        ∀ l, ∃ x y, ∃ g ∈ G, res E inf_le_left x + res E inf_le_right y + g = l)
    (P : Submodule k (Cocycles π d₁))
    (hP : ∀ (z : Cocycles π d₁) (a : Γ(A, ⊤)), d₀.app ⊤ a = cocycleSection π z → z ∈ P) :
    Module.Finite k (Cocycles π d₁ ⧸ P) := by
  let := sectionsModule π A U
  let := sectionsModule π A V
  let := sectionsModule π A (U ⊓ V)
  let := sectionsModule π E U
  let := sectionsModule π E V
  let := sectionsModule π E (U ⊓ V)
  obtain ⟨G, hG, hGtop⟩ := hG
  obtain ⟨σU, hσU⟩ := H.exists_linear_lift π hE hU
  obtain ⟨σV, hσV⟩ := H.exists_linear_lift π hE hV
  let j : Γ(E, U ⊓ V) →ₗ[k] Γ(A, U ⊓ V) := appₗ π i (U ⊓ V)
  let T : Submodule k Γ(A, U ⊓ V) := (LinearMap.range (resₗ π E (inf_le_left : U ⊓ V ≤ U)) ⊔
    LinearMap.range (resₗ π E (inf_le_right : U ⊓ V ≤ V))).map j
  -- the Čech class of a cocycle
  let θ : Cocycles π d₁ →ₗ[k] Γ(A, U ⊓ V) :=
    (resₗ π A (inf_le_left : U ⊓ V ≤ U)).comp σU - (resₗ π A (inf_le_right : U ⊓ V ≤ V)).comp σV
  have hθ (z) : θ z = res A inf_le_left (σU z) - res A inf_le_right (σV z) := rfl
  refine finite_quotient_of_ker_le P (T.mkQ.comp θ) (fun z hz ↦ ?_) ((G.map j).map T.mkQ)
    ((hG.map _).map _) ?_
  · -- a cocycle whose Čech class vanishes is a coboundary
    have hz' : θ z ∈ T := (Submodule.Quotient.mk_eq_zero T).mp hz
    obtain ⟨l, hl, hlz⟩ := Submodule.mem_map.mp hz'
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hl
    have h : i.app (U ⊓ V) (res E inf_le_left x + res E inf_le_right y) = θ z := hlz
    obtain ⟨a, haU, haV⟩ := exists_glue_two hUV (σU z - i.app U x) (σV z + i.app V y) (by
      rw [hθ, map_add, app_res, app_res] at h
      rw [res_sub, res_add, sub_eq_iff_eq_add, add_assoc, ← sub_eq_iff_eq_add', ← h, add_comm])
    refine hP z a (section_ext_two hUV ?_ ?_)
    · rw [← app_res, haU, map_sub, H.app_app, sub_zero, hσU]
    · rw [← app_res, haV, map_add, H.app_app, add_zero, hσV]
  · -- the Čech classes come from a finite-dimensional space
    rintro _ ⟨z, rfl⟩
    obtain ⟨l, hl⟩ := H.exists_eq (U ⊓ V) (θ z) (by
      rw [hθ, map_sub, app_res, app_res, hσU, hσV, res_res, res_res, sub_self])
    obtain ⟨x, y, g, hg, rfl⟩ := hGtop l
    refine ⟨j g, Submodule.mem_map_of_mem hg, ?_⟩
    rw [LinearMap.comp_apply, ← hl]
    refine ((Submodule.Quotient.eq T).mpr ?_).symm
    refine ⟨_, Submodule.add_mem_sup ⟨x, rfl⟩ ⟨y, rfl⟩, ?_⟩
    change i.app _ _ = i.app _ _ - i.app _ _
    rw [← map_sub, add_sub_cancel_right]
    rfl

end Cech

/-- **Finiteness of the cohomology of vector bundles on integral proper curves.** Let `k` be a
field, `f : X ⟶ Spec k` an integral proper curve and `E` a vector bundle on `X`. Then `H⁰(X, E)` and
`H¹(X, E)` are finite-dimensional over `k`. -/
public theorem finiteDimensional_cohomology {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (.of k)) [IsProperCurve f] {E : X.Modules} {r : ℕ}
    (hE : IsVectorBundle E r) {i : ℕ} (hi : i ≤ 1) : FiniteDimensional k (cohomology f E i) := by
  obtain ⟨U, V, t, s, hU, hV, hUV, hDt, hDs, hts, htfin, hsfin⟩ :=
    exists_affineCharts f (IsProperCurve.topologicalKrullDim_eq_one f)
  have hloc := localizes_of_isVectorBundle hE
  obtain ⟨h0, h1⟩ := finite_sections_and_overlap f hloc
    (fun _ ↦ finite_sections_of_isVectorBundle hE) hU hV hUV t s hDt hDs hts htfin hsfin
  interval_cases i
  · exact Module.Finite.equiv ((sectionsFunctor f).rightDerivedZeroIsoSelf.app E).toLinearEquiv.symm
  · let I := injectiveResolution E
    let K := ((sectionsFunctor f).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
    let S := K.sc' 0 1 2
    have e : cohomology f E 1 ≅ S.moduleCatLeftHomologyData.H :=
      I.isoRightDerivedObj (sectionsFunctor f) 1 ≪≫
        K.homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫ S.moduleCatHomologyIso
    have : Module.Finite k S.moduleCatLeftHomologyData.H :=
      (exactOnSections I).finite_quotient f hloc hU hV hUV h1
        (LinearMap.range S.moduleCatToCycles) fun z a ha ↦ ⟨a, Subtype.ext ha⟩
    exact Module.Finite.equiv e.toLinearEquiv.symm

end Cohomology

/-! ### The classification -/

/-- A finite scheme over the complex numbers has finitely many complex points. -/
private theorem finite_complexPoints {Y : Scheme.{0}} (y : Y ⟶ Spec (.of ℂ)) [IsFinite y] :
    Finite (ComplexPoints y) := by
  have : IsAffine Y := isAffine_of_isAffineHom y
  let := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ y.appTop).hom.toAlgebra
  have : Module.Finite ℂ Γ(Y, ⊤) := (Scheme.Hom.finite_appTop y).comp
    (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).surjective)
  let F (p : ComplexPoints y) : Γ(Y, ⊤) →ₐ[ℂ] ℂ :=
    { (p.hom.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom with
      commutes' c := by
        have h : ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ y.appTop) ≫
            p.hom.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom = 𝟙 _ := by
          rw [Category.assoc, ← Scheme.Hom.comp_appTop_assoc, p.hom_comp, Scheme.Hom.id_appTop,
            Category.id_comp, Iso.inv_hom_id]
        exact ConcreteCategory.congr_hom h c }
  refine Finite.of_injective F fun p q h ↦ ComplexPoints.ext (ext_of_isAffine ?_)
  rw [← cancel_mono (Scheme.ΓSpecIso (.of ℂ)).hom]
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)

/-- If the ring of global functions on an integral scheme has characteristic zero, then the generic
point lies over the generic point of `Spec ℤ`. -/
private theorem integerMap_genericPoint (X : Scheme.{0}) [IsIntegral X] [CharZero Γ(X, ⊤)] :
    integerMap X (genericPoint X) = (⊥ : PrimeSpectrum ℤ) := by
  refine PrimeSpectrum.ext (eq_bot_iff.mpr fun n hn ↦ of_not_not fun hn0 ↦ ?_)
  have hη : genericPoint X ∈ X.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen (n : Γ(X, ⊤)) := by
    rw [Scheme.toSpecΓ_preimage_basicOpen]
    exact genericPoint_mem_basicOpen (Int.cast_ne_zero.mpr hn0)
  rw [show integerMap X = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Int.castRingHom Γ(X, ⊤))) from
    specZIsTerminal.hom_ext _ _] at hn
  exact hη hn

variable {Y : Scheme.{0}} (C : ModelCurve Y)

private theorem topologicalKrullDim_scheme : topologicalKrullDim C.scheme = 1 :=
  (topologicalKrullDim_eq_krullDim _).trans C.dimension

private theorem horizontal_of_charZero [CharZero Γ(C.scheme, ⊤)] : Horizontal C := by
  have hη := integerMap_genericPoint C.scheme
  have : IsFinite (integerMap C.scheme) := by
    refine isFinite_of_isProper_of_topologicalKrullDim_le_one
      (topologicalKrullDim_scheme C).le _ fun h ↦ Int.not_isField ?_
    rw [hη] at h
    exact Ring.isField_iff_maximal_bot.mpr ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp h)
  have : Flat (integerMap C.scheme) := by
    refine Flat.of_isFinite_of_isReduced_of_isDedekindDomain_of_dominantComponents (R := ℤ)
      (integerMap C.scheme) fun Z hZ x hx ↦ ?_
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hZ
    subst hZ
    rw [hx.eq (genericPoint_spec C.scheme), genericPoint_eq_bot_of_affine]
    exact hη
  have : IsFinite (complexScheme C.scheme).hom :=
    inferInstanceAs (IsFinite (Limits.pullback.snd (integerMap C.scheme) _))
  have := finite_complexPoints (complexScheme C.scheme).hom
  exact { }

private theorem nonempty_vertical_of_charP (p : ℕ) [Fact p.Prime] [CharP Γ(C.scheme, ⊤) p]
    {L : Y.Modules} (hL : IsLineBundle L) : Nonempty (Vertical C L p) := by
  let f : C.scheme ⟶ Spec (.of (ZMod p)) := C.scheme.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (ZMod.castHom (dvd_refl p) Γ(C.scheme, ⊤)))
  let g : Spec (.of (ZMod p)) ⟶ Spec (.of ℤ) := Spec.map (CommRingCat.ofHom (Int.castRingHom _))
  have : IsProper (f ≫ g) := by
    rw [show f ≫ g = integerMap C.scheme from specZIsTerminal.hom_ext _ _]
    infer_instance
  have : IsProperCurve f :=
    { IsProper.of_comp f g with topologicalKrullDim_eq_one := topologicalKrullDim_scheme C }
  have hline : IsLineBundle (curveLine C L) := hL.pullback C.inclusion
  have hfin {M : C.scheme.Modules} (hM : IsLineBundle M) {i : ℕ} (hi : i ≤ 1) :
      FiniteDimensional (ZMod p) (cohomology f M i) :=
    finiteDimensional_cohomology f ((isVectorBundle_one_iff M).mpr hM) hi
  exact ⟨{
    structureMap := f
    line := hline
    finiteH0 := hfin hline zero_le_one
    finiteH1 := hfin hline le_rfl
    finiteO0 := hfin (isLineBundle_structureModule _) zero_le_one
    finiteO1 := hfin (isLineBundle_structureModule _) le_rfl }⟩

/-- Every proper integral arithmetic curve is an actual vertical or finite horizontal curve. -/
public theorem arithmeticCurveClassification {Y : Scheme.{0}} (C : ModelCurve Y)
    (L : Y.Modules) (hL : IsLineBundle L) :
    (∃ (p : ℕ) (hp : Fact p.Prime), Nonempty (@Vertical Y C L p hp)) ∨ Horizontal C := by
  obtain ⟨p, hp⟩ := CharP.exists Γ(C.scheme, ⊤)
  rcases CharP.char_is_prime_or_zero Γ(C.scheme, ⊤) p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    exact Or.inl ⟨p, this, nonempty_vertical_of_charP C p hL⟩
  · have := CharP.charP_to_charZero Γ(C.scheme, ⊤)
    exact Or.inr (horizontal_of_charZero C)

end WantedExt.AlgebraicGeometry.HermitianModels
