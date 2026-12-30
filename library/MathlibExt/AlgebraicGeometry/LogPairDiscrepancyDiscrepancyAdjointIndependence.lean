/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of the local denominator argument are adapted from:

`Mathlib/RingTheory/DiscreteValuationRing/TFAE.lean` (Mathlib):
Copyright (c) 2022 Andrew Yang. All rights reserved.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import MathlibExt.AlgebraicGeometry.LogPairs

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import MathlibExt.RingTheory.IntegrallyClosed.AssociatedPrimes
import MathlibExt.RingTheory.Localization.AtPrime.DiscreteValuationRing

/-!
# Discrepancy independence of the adjoint Cartier representation

The theorem states that replacing a log pair's adjoint Cartier combination by another
representation of the same divisor preserves log discrepancy.

References: Hartshorne, *Algebraic Geometry*, II.6; Kollár--Mori,
*Birational Geometry of Algebraic Varieties*, §2.3. Native function fields,
local orders and stalk scalar maps are covered Mathlib support. General
canonical/Cartier gluing and birational normalization are shared dependencies
for these minimal log-pair interfaces, not claims of a completed MMP theory.
The earlier principalization and affine hypersurface requests remain in
their original scope.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted

open MathlibExt.AlgebraicGeometry.LogPairs
open CategoryTheory _root_.AlgebraicGeometry TopologicalSpace
open scoped BigOperators

universe u

private theorem specializes_eqToHom (X : Scheme.{u}) (x y : X) (h : x = y) :
    X.presheaf.stalkSpecializes (Inseparable.of_eq h).specializes =
      eqToHom (congrArg (fun z => X.presheaf.stalk z) h.symm) := by
  subst y
  simp

private theorem fieldIso_algebraMap (k : Type u) [Field k] (n : ℕ) (P : LogPair k n)
    (M : BirationalModel P) (p : PrimePoint M.variety)
    (a : LocalRing P.variety (M.map.left p.val)) :
    M.data.fieldIso (algebraMap (LocalRing P.variety (M.map.left p.val))
      (FunctionField P.variety) a) =
      algebraMap (LocalRing M.variety p.val) (FunctionField M.variety)
        ((M.map.left.stalkMap p.val).hom a) := by
  change M.data.fieldIso.toRingHom _ = _
  rw [M.data.fieldNormalized]
  unfold genericMap
  rw [← specializes_eqToHom P.variety.X.left _ _ M.data.generic]
  change (M.map.left.stalkMap (genericPoint M.variety.X.left))
    ((P.variety.X.left.presheaf.stalkSpecializes (Inseparable.of_eq M.data.generic).specializes)
      ((P.variety.X.left.presheaf.stalkSpecializes
        ((genericPoint_spec P.variety.X.left).specializes trivial)) a)) = _
  rw [TopCat.Presheaf.stalkSpecializes_comp_apply]
  exact M.map.left.stalkSpecializes_stalkMap_apply
    (genericPoint M.variety.X.left) p.val
    ((genericPoint_spec M.variety.X.left).specializes trivial) a

private theorem ord_fieldIso_localUnit (k : Type u) [Field k] (n : ℕ) (P : LogPair k n)
    (M : BirationalModel P) (p : PrimePoint M.variety)
    (a : LocalRing P.variety (M.map.left p.val)) (ha : IsUnit a) :
    M.variety.X.left.ord
      (M.data.fieldIso (algebraMap (LocalRing P.variety (M.map.left p.val))
        (FunctionField P.variety) a)) p.val = 0 := by
  rw [fieldIso_algebraMap]
  exact M.variety.X.left.ord_algebraMap_eq_zero_of_isUnit
    (ha.map (M.map.left.stalkMap p.val).hom)

private theorem not_mem_localization (R S K : Type*) [CommRing R] [CommRing S]
    [Field K] [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime S P] (x : K)
    (h : ∀ r : R, (∃ a : R, x * algebraMap R K r = algebraMap R K a) → r ∈ P) :
    ¬∃ a : S, algebraMap S K a = x := by
  rintro ⟨a, ha⟩
  obtain ⟨r, s, hs⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
  have heq := congrArg (algebraMap S K) (IsLocalization.mk'_spec S r s)
  rw [map_mul, hs, ha, ← IsScalarTower.algebraMap_apply R S K,
    ← IsScalarTower.algebraMap_apply R S K] at heq
  exact s.property (h s ⟨r, heq⟩)

private theorem affine_lift (k : Type u) [Field k] (n : ℕ) (V : NormalVariety k n)
    (U : V.X.left.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (f : FunctionField V)
    (h : ∀ q : PrimePoint V, q.val ∈ U → V.X.left.ord f q.val = 0) :
    ∃ a : Γ(V.X.left, U), V.X.left.germToFunctionField U a = f := by
  have : IsNoetherianRing Γ(V.X.left, U) :=
    IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : IsFractionRing Γ(V.X.left, U) (FunctionField V) :=
    functionField_isFractionRing_of_isAffineOpen V.X.left U hU
  -- `Γ(V.X.left, U)` is integrally closed because the stalks are; adapted from
  -- `MathlibExt/AlgebraicGeometry/KummerNormalizationLift.lean`.
  let y (P : Ideal Γ(V.X.left, U)) [hP : P.IsPrime] : U := hU.isoSpec.inv ⟨P, hP⟩
  let (x : U) : Algebra Γ(V.X.left, U) (LocalRing V x.val) :=
    V.X.left.presheaf.algebra_section_stalk x
  have hloc (P : Ideal Γ(V.X.left, U)) [hP : P.IsPrime] :
      IsLocalization.AtPrime (LocalRing V (y P).val) P :=
    hU.isLocalization_stalk' ⟨P, hP⟩ (y P).property
  have : IsIntegrallyClosed Γ(V.X.left, U) :=
    .of_isLocalization_maximal (Rₚ := fun P _ => LocalRing V (y P).val)
      fun P _ => V.normal (y P).val
  by_contra hf
  obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := Γ(V.X.left, U)) f
  have haK : algebraMap Γ(V.X.left, U) (FunctionField V) a ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha
  have hb : Ideal.Quotient.mk (Ideal.span {a}) b ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    rintro ⟨c, rfl⟩
    exact hf ⟨c, by rw [map_mul, mul_div_cancel_right₀ _ haK]; rfl⟩
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing Γ(V.X.left, U) _ hb
  have : P.IsPrime := hP.isPrime
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    Localization.AtPrime.isDiscreteValuationRing_of_height_eq_one P
      (IsIntegrallyClosed.height_eq_one_of_mem_associatedPrimes (nonZeroDivisors.ne_zero ha) hP)
  let S := LocalRing V (y P).val
  have : IsDiscreteValuationRing S := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) S)
  have : IsScalarTower Γ(V.X.left, U) S (FunctionField V) :=
    functionField_isScalarTower V.X.left U (y P)
  have hcodim : Order.coheight (y P).val = 1 := Scheme.coheight_eq_one_of_isDiscreteValuationRing
  have hq := h ⟨(y P).val, hcodim⟩ (y P).property
  refine not_mem_localization Γ(V.X.left, U) S (FunctionField V) P _ ?_
    ((Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr (by rw [hq]))
  rintro r ⟨c, hc⟩
  apply hle
  rw [div_mul_eq_mul_div, div_eq_iff haK, ← map_mul, ← map_mul] at hc
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton']
  exact ⟨c, by rw [mul_comm r, IsFractionRing.injective _ (FunctionField V) hc]⟩

private theorem affine_unit (k : Type u) [Field k] (n : ℕ) (V : NormalVariety k n)
    (U : V.X.left.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (f : FunctionField V) (hf : f ≠ 0)
    (h : ∀ q : PrimePoint V, q.val ∈ U → V.X.left.ord f q.val = 0) :
    ∃ a : Γ(V.X.left, U), IsUnit a ∧ V.X.left.germToFunctionField U a = f := by
  obtain ⟨a, ha⟩ := affine_lift k n V U hU f h
  obtain ⟨b, hb⟩ := affine_lift k n V U hU f⁻¹ (fun q hq => by
    rw [V.X.left.ord_inv, h q hq, neg_zero])
  have hab : a * b = 1 := V.X.left.germToFunctionField_injective U (by
    change (V.X.left.germToFunctionField U).hom (a * b) =
      (V.X.left.germToFunctionField U).hom 1
    rw [map_mul, map_one, ha, hb, mul_inv_cancel₀ hf])
  exact ⟨a, isUnit_iff_exists_inv.mpr ⟨b, hab⟩, ha⟩

theorem local_unit_of_ord_eq_zero (k : Type u) [Field k] (n : ℕ)
    (V : NormalVariety k n) (U : V.X.left.Opens) (x : V.X.left) (hx : x ∈ U)
    (f : FunctionField V) (hf : f ≠ 0)
    (h : ∀ q : PrimePoint V, q.val ∈ U → V.X.left.ord f q.val = 0) :
    ∃ a : LocalRing V x, IsUnit a ∧ algebraMap (LocalRing V x) (FunctionField V) a = f := by
  obtain ⟨A, hA, hxA, hAU⟩ := exists_isAffineOpen_mem_and_subset (U := U) (x := x) hx
  let : Nonempty A := ⟨⟨x, hxA⟩⟩
  obtain ⟨a, ha, haf⟩ := affine_unit k n V A hA f hf (fun q hq => h q (hAU hq))
  refine ⟨(V.X.left.presheaf.germ A x hxA).hom a,
    ha.map (V.X.left.presheaf.germ A x hxA).hom, ?_⟩
  exact (V.X.left.algebraMap_germ_eq_germToFunctionField hxA a).trans haf

private theorem integer_relations (k : Type u) [Field k] (n : ℕ) (P : LogPair k n)
    (M : BirationalModel P) (p : PrimePoint M.variety)
    (ι : Type) [Finite ι] (L : ι → CartierLine P.variety) (z : ι →₀ ℤ)
    (hz : Finsupp.linearCombination ℤ (fun i => (L i).divisor) z = 0) :
    Finsupp.linearCombination ℤ (fun i => pulledCartierCoefficient M (L i) p) z = 0 := by
  classical
  let := Fintype.ofFinite ι
  let x := M.map.left p.val
  let c (i : ι) := Classical.choose ((L i).covers x)
  let U : P.variety.X.left.Opens := ⨅ i, (L i).opens (c i)
  have hx : x ∈ U := by
    change x ∈ ((⨅ i, (L i).opens (c i) : P.variety.X.left.Opens) : Set P.variety.X.left)
    rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    exact fun i => Classical.choose_spec ((L i).covers x)
  let f : FunctionField P.variety := ∏ i, (L i).functions (c i) ^ z i
  have hf : f ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Units.ne_zero _)
  have hord (q : PrimePoint P.variety) (hq : q.val ∈ U) :
      P.variety.X.left.ord f q.val = 0 := by
    have hzq := congrArg (fun d : IntegerWeil P.variety => d q) hz
    have hqi (i : ι) : q.val ∈ (L i).opens (c i) :=
      (iInf_le (fun i => (L i).opens (c i)) i) hq
    have hcq (i : ι) : (L i).divisor q =
        P.variety.X.left.ord ((L i).functions (c i)) q.val :=
      (L i).toCartierAtlas.coefficient_eq q (c i) (hqi i)
    simp only [f, P.variety.X.left.ord_prod q.val Finset.univ _
      (fun i _ => zpow_ne_zero _ (Units.ne_zero _)), P.variety.X.left.ord_zpow]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype, hcq] using hzq
  obtain ⟨a, ha, haf⟩ := local_unit_of_ord_eq_zero k n P.variety U x hx f hf hord
  have hzero : M.variety.X.left.ord (M.data.fieldIso f) p.val = 0 := by
    rw [← haf]
    exact ord_fieldIso_localUnit k n P M p a ha
  have htransport : M.data.fieldIso f =
      ∏ i, M.data.fieldIso ((L i).functions (c i)) ^ z i := by simp [f]
  rw [htransport, M.variety.X.left.ord_prod p.val Finset.univ _
    (fun i _ => zpow_ne_zero _
      ((map_ne_zero M.data.fieldIso).mpr (Units.ne_zero _)))] at hzero
  simpa [M.variety.X.left.ord_zpow, pulledCartierCoefficient,
    Finsupp.linearCombination_apply, Finsupp.sum_fintype, c, x] using hzero

theorem real_relations (k : Type u) [Field k] (n : ℕ) (V : NormalVariety k n)
    (ι : Type) [Fintype ι] (a : ι → IntegerWeil V) (b : ι → ℤ)
    (h : ∀ z : ι →₀ ℤ, Finsupp.linearCombination ℤ a z = 0 →
      Finsupp.linearCombination ℤ b z = 0)
    (c : ι → ℝ) (hc : ∑ i, c i • realCast (a i) = 0) :
    ∑ i, c i * (b i : ℝ) = 0 := by
  classical
  let f := Finsupp.linearCombination ℤ a
  let g : (ι →₀ ℤ) →ₗ[ℤ] ℝ :=
    (Int.castAddHom ℝ).toIntLinearMap.comp (Finsupp.linearCombination ℤ b)
  have hker : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker g := by
    intro z hz
    have hfz : f z = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hz)
    have hgz := h z hfz
    change (Finsupp.linearCombination ℤ b z : ℝ) = 0
    rw [hgz, Int.cast_zero]
  have hsur : Function.Surjective f.rangeRestrict := by
    rintro ⟨_, z, rfl⟩
    exact ⟨z, rfl⟩
  let g' := f.rangeRestrict.liftOfSurjective hsur ⟨g, hker⟩
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible ℝ).extension_property
    (LinearMap.range f).subtype (LinearMap.range f).subtype_injective g'
  have hφa (i : ι) : φ (a i) = (b i : ℝ) := by
    have hext := congrArg (fun l => l (f.rangeRestrict (Finsupp.single i 1))) hφ
    change φ (f (Finsupp.single i 1)) =
      (f.rangeRestrict.liftOfSurjective _ ⟨g, hker⟩) (f.rangeRestrict _) at hext
    rw [LinearMap.equivOfSurjective_apply] at hext
    simpa [f, g] using hext
  let φR : RealWeil V →ₗ[ℝ] ℝ :=
    Finsupp.linearCombination ℝ (fun p => φ (Finsupp.single p 1))
  have hcast (z : IntegerWeil V) : φR (realCast z) = φ z := by
    induction z using Finsupp.induction with
    | zero => simp [realCast]
    | @single_add p r z hp hr ih =>
      have hsum : realCast (Finsupp.single p r + z) =
          realCast (Finsupp.single p r) + realCast z := by
        ext q
        by_cases hq : p = q <;> simp [realCast, hq]
      rw [hsum]
      rw [φR.map_add, φ.map_add, ih]
      congr 1
      have hsingle : realCast (Finsupp.single p r) = Finsupp.single p (r : ℝ) := by
        ext q
        by_cases hq : p = q <;> simp [realCast, hq]
      rw [hsingle]
      rw [Finsupp.linearCombination_single]
      change (r : ℝ) * φ (Finsupp.single p 1) = φ (Finsupp.single p r)
      have hsmul : Finsupp.single p r = r • Finsupp.single p (1 : ℤ) := by simp
      rw [hsmul, φ.map_smul]
      simp only [zsmul_eq_mul]
  have H := congrArg φR hc
  simpa only [map_sum, map_smul, hcast, hφa, map_zero, smul_eq_mul] using H

private theorem pulled_eq (k : Type u) [Field k] (n : ℕ) (P : LogPair k n)
    (M : BirationalModel P) (p : PrimePoint M.variety)
    (E F : CartierCombination P.variety) (hdiv : E.divisor = F.divisor) :
    pulledCombinationCoefficient M E p = pulledCombinationCoefficient M F p := by
  let L : Fin E.size ⊕ Fin F.size → CartierLine P.variety :=
    Sum.elim E.components F.components
  let c : Fin E.size ⊕ Fin F.size → ℝ :=
    Sum.elim E.coefficients (fun i => -F.coefficients i)
  have hc : ∑ i, c i • realCast (L i).divisor = 0 := by
    simp only [Fintype.sum_sum_type, c, L, Sum.elim_inl, Sum.elim_inr, neg_smul,
      Finset.sum_neg_distrib]
    change E.divisor + -F.divisor = 0
    rw [hdiv, add_neg_cancel]
  have H := real_relations k n P.variety _ (fun i => (L i).divisor)
    (fun i => pulledCartierCoefficient M (L i) p)
    (integer_relations k n P M p _ L) c hc
  simp only [Fintype.sum_sum_type, c, L, Sum.elim_inl, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib] at H
  exact sub_eq_zero.mp H

/-- The log discrepancy does not depend on the Cartier representation of $K + \Delta$: for a field
$k$ of characteristic zero, a log pair $P$ over $k$, a proper birational model `M` of $P$ and a real
Cartier combination $D$ on the variety of $P$ whose divisor is $K + \Delta$ (the canonical divisor
of $P$ plus its boundary), every prime divisor of `M` has the same log discrepancy when computed
with $D$ in place of the adjoint combination of $P$. -/
public theorem discrepancy_adjoint_independence (k : Type u) [Field k] [CharZero k]
    (n : ℕ) (P : LogPair k n) (M : BirationalModel P)
    (D : CartierCombination P.variety)
    (h : D.divisor = realCast (canonicalDivisor P.canonical) + P.boundary)
    (p : PrimePoint M.variety) :
    logDiscrepancy M p = logDiscrepancy (M.withAdjoint D h) p := by
  have hdiv : P.adjoint.divisor = D.divisor := P.normalized.trans h.symm
  change 1 + (canonicalDivisor M.data.canonical p : ℝ) -
      pulledCombinationCoefficient M P.adjoint p =
    1 + (canonicalDivisor M.data.canonical p : ℝ) -
      pulledCombinationCoefficient M D p
  congr 1
  exact pulled_eq k n P M p P.adjoint D hdiv

end WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted
