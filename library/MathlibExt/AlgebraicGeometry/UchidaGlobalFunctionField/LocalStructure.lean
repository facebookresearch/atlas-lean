/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Centralizer
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.PlacesOfClosure
public import MathlibExt.RingTheory.Valuation.InertiaRootsOfUnity
public import MathlibExt.RingTheory.Valuation.InertiaSubgroupIn

/-!
# Inertia groups in the separable closure of a global function field

Let `K` be a global function field with separable closure `K'` and `A` a nontrivial valuation
subring of `K'`. Every nonzero residue class of `A` is the residue of a root of unity whose order is
a unit of `A`, so an element of the decomposition group of `A` lies in the inertia group of `A`
exactly when it fixes every such root of unity.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve IntermediateField

-- An element is in the maximal ideal of the restricted subring exactly when its image is in that of
-- `V`.
theorem mem_nonunits_comap_iff {E E' : Type*} [Field E] [Field E'] (f : E →+* E')
    (V : ValuationSubring E') (x : E) : x ∈ (V.comap f).nonunits ↔ f x ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero_iff f f.injective]

-- Two `n`-th roots of unity in `A` with the same residue are equal when `n ≠ 0` is a unit of `A`.
theorem eq_of_pow_eq_one_of_residue_eq {E : Type*} [Field E] {A : ValuationSubring E} {n : ℕ}
    (hn : n ≠ 0) (hnA : (n : E) ∉ A.nonunits) {ζ ξ : A} (hζ : ζ ^ n = 1) (hξ : ξ ^ n = 1)
    (h : IsLocalRing.residue A ζ = IsLocalRing.residue A ξ) : ζ = ξ := by
  have hξ0 : (ξ : E) ≠ 0 := by
    intro h0
    have : (ξ : E) ^ n = 1 := by exact_mod_cast congrArg Subtype.val hξ
    rw [h0, zero_pow hn] at this
    exact zero_ne_one this
  have hinv : (ξ : E)⁻¹ ∈ A := by
    refine mem_valuationSubring_of_pow_eq_one A hn ?_
    rw [inv_pow]
    have : (ξ : E) ^ n = 1 := by exact_mod_cast congrArg Subtype.val hξ
    rw [this, inv_one]
  set e : A := ζ * ⟨(ξ : E)⁻¹, hinv⟩ with he
  have hξu : ξ * ⟨(ξ : E)⁻¹, hinv⟩ = 1 := Subtype.ext (by simp [hξ0])
  have hen : e ^ n = 1 := by
    rw [he, mul_pow, hζ, one_mul]
    have : (⟨(ξ : E)⁻¹, hinv⟩ : A) ^ n * ξ ^ n = 1 := by
      rw [← mul_pow, mul_comm, hξu, one_pow]
    rwa [hξ, mul_one] at this
  have hres : IsLocalRing.residue A e = 1 := by
    rw [he, map_mul, h, ← map_mul, hξu, map_one]
  have h1 := ValuationSubring.eq_one_of_pow_eq_one_of_residue_eq_one hnA hen hres
  calc ζ = ζ * (⟨(ξ : E)⁻¹, hinv⟩ * ξ) := by rw [mul_comm _ ξ, hξu, mul_one]
    _ = e * ξ := by rw [he, mul_assoc]
    _ = ξ := by rw [h1, one_mul]

-- Inertia is detected by roots of unity. Let `L` be an extension field of `K` and `A` a valuation
-- subring of `L` such that every nonzero residue class of `A` is the residue of some root of unity
-- of `L` whose order is a unit of `A`. An element of the decomposition group of `A` that fixes
-- every root of unity of `L` whose order is a unit of `A` lies in the inertia group of `A`.
private theorem mem_inertiaSubgroupIn_of_forall_pow_eq_one {K L : Type*} [Field K] [Field L]
    [Algebra K L] (A : ValuationSubring L)
    (hres : ∀ x : IsLocalRing.ResidueField A, x ≠ 0 → ∃ (ζ : A) (n : ℕ), n ≠ 0 ∧
      ((n : L) ∉ A.nonunits) ∧ ζ ^ n = 1 ∧ IsLocalRing.residue A ζ = x)
    {g : L ≃ₐ[K] L} (hgD : g ∈ A.decompositionSubgroup K)
    (hg : ∀ (ζ : L) (n : ℕ), n ≠ 0 → (n : L) ∉ A.nonunits → ζ ^ n = 1 → g ζ = ζ) :
    g ∈ A.inertiaSubgroupIn K := by
  refine ⟨⟨g, hgD⟩, ?_, rfl⟩
  change (MulSemiringAction.toRingAut (A.decompositionSubgroup K)
    (IsLocalRing.ResidueField A)) ⟨g, hgD⟩ = 1
  ext x
  change (⟨g, hgD⟩ : A.decompositionSubgroup K) • x = x
  rcases eq_or_ne x 0 with rfl | hx
  · exact smul_zero _
  obtain ⟨ζ, n, hn, hnA, hζ, rfl⟩ := hres x hx
  rw [← IsLocalRing.ResidueField.residue_smul]
  congr 1
  apply Subtype.ext
  exact hg ζ n hn hnA (by exact_mod_cast congrArg Subtype.val hζ)

section GlobalFunctionField

variable {F K K' : Type*} [Field F] [Finite F] [Field K] [Field K'] [Algebra (RatFunc F) K]
  [Algebra K K'] [IsSepClosure K K']

-- For a nontrivial valuation subring `A` of the separable closure of a global function field, every
-- nonzero residue class is the residue of some `ζ` with `ζ ^ n = 1` for an `n ≠ 0` that is a unit
-- of `A`.
theorem exists_pow_eq_one_residue_eq [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤)
    (x : IsLocalRing.ResidueField A) (hx : x ≠ 0) :
    ∃ (ζ : A) (n : ℕ), n ≠ 0 ∧ ((n : K') ∉ A.nonunits) ∧ ζ ^ n = 1 ∧
      IsLocalRing.residue A ζ = x := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  set L : IntermediateField K K' := K⟮(a : K')⟯ with hL
  let : Algebra (RatFunc F) L := ((algebraMap K L).comp (algebraMap (RatFunc F) K)).toAlgebra
  have : IsScalarTower (RatFunc F) K L := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional K L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (a : K'))
  have : FunctionField F L := Module.Finite.trans K L
  let : Algebra F L := ((algebraMap (RatFunc F) L).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := L)
  set B := A.comap (algebraMap L K') with hBdef
  have hB : B ≠ ⊤ := comap_ne_top_of_ne_top A hA
  set v := placeOfValuationSubring (F := F) B hB with hv
  have : Module.Finite F (IsLocalRing.ResidueField v.toValuationSubring) :=
    IsCurveOver.finiteResidueField v
  have : Finite (IsLocalRing.ResidueField v.toValuationSubring) := Module.finite_of_finite F
  let := Fintype.ofFinite (IsLocalRing.ResidueField v.toValuationSubring)
  set Q := Fintype.card (IsLocalRing.ResidueField v.toValuationSubring) with hQ
  set p := ringChar F with hpdef
  have hp : p.Prime := CharP.char_is_prime F p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap L K').injective p
  have : CharP (IsLocalRing.ResidueField v.toValuationSubring) p :=
    charP_of_injective_algebraMap
      (algebraMap F (IsLocalRing.ResidueField v.toValuationSubring)).injective p
  have hpQ : p ∣ Q :=
    (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField v.toValuationSubring) p Q).mp
      (FiniteField.cast_card_eq_zero _)
  have hQ1 : 1 < Q := Fintype.one_lt_card
  have hQK : ((Q - 1 : ℕ) : K') = -1 := by
    rw [Nat.cast_sub hQ1.le, (CharP.cast_eq_zero_iff K' p Q).mpr hpQ, Nat.cast_one, zero_sub]
  have hn0 : Q - 1 ≠ 0 := by omega
  have hnA : ((Q - 1 : ℕ) : K') ∉ A.nonunits := by
    rw [hQK, ValuationSubring.mem_nonunits_iff, Valuation.map_neg, map_one]
    exact lt_irrefl 1
  -- the residue of `a` is a `(Q - 1)`-th root of unity
  have haL : (a : K') ∈ L := mem_adjoin_simple_self K (a : K')
  set a' : L := ⟨(a : K'), haL⟩ with ha'
  have ha'B : a' ∈ B := by
    rw [hBdef, ValuationSubring.mem_comap]
    exact a.2
  have hres_a : IsLocalRing.residue A a ^ (Q - 1) = 1 := by
    have hunit : IsLocalRing.residue v.toValuationSubring ⟨a', ha'B⟩ ≠ 0 := by
      intro h0
      apply hx
      rw [IsLocalRing.residue_eq_zero_iff] at h0 ⊢
      have h1 := ValuationSubring.coe_mem_nonunits_iff.mpr h0
      have h2 : (a' : L) ∈ B.nonunits := h1
      rw [hBdef, mem_nonunits_comap_iff] at h2
      exact ValuationSubring.coe_mem_nonunits_iff.mp h2
    have hpow : IsLocalRing.residue v.toValuationSubring ⟨a', ha'B⟩ ^ (Q - 1) = 1 :=
      FiniteField.pow_card_sub_one_eq_one _ hunit
    have hmem : (⟨a', ha'B⟩ ^ (Q - 1) - 1 : v.toValuationSubring) ∈
        IsLocalRing.maximalIdeal v.toValuationSubring := by
      rwa [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, map_one, sub_eq_zero]
    have h1 := ValuationSubring.coe_mem_nonunits_iff.mpr hmem
    have h2 := (mem_nonunits_comap_iff (algebraMap L K') A _).mp h1
    have h3 : ((a ^ (Q - 1) - 1 : A) : K') ∈ A.nonunits := by
      convert h2 using 1
      simp [ha']
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue A), ← map_pow, ← map_sub,
      IsLocalRing.residue_eq_zero_iff]
    exact ValuationSubring.coe_mem_nonunits_iff.mp h3
  -- a primitive `(Q - 1)`-th root of unity of `K'` and its residue
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have : NeZero ((Q - 1 : ℕ) : K') := ⟨by rw [hQK]; exact neg_ne_zero.mpr one_ne_zero⟩
  have : NeZero (Q - 1) := ⟨hn0⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' (Q - 1)
  have hζ₀A : ζ₀ ∈ A := mem_valuationSubring_of_pow_eq_one A hn0 hζ₀.pow_eq_one
  set z : A := ⟨ζ₀, hζ₀A⟩ with hz
  have hzpow : ∀ l : ℕ, (z ^ l) ^ (Q - 1) = 1 := fun l => by
    rw [← pow_mul, mul_comm, pow_mul]
    have : z ^ (Q - 1) = 1 := Subtype.ext (by simp [hz, hζ₀.pow_eq_one])
    rw [this, one_pow]
  have hz1 : z ^ (Q - 1) = 1 := by simpa using hzpow 1
  have hprim : IsPrimitiveRoot (IsLocalRing.residue A z) (Q - 1) := by
    refine ⟨by rw [← map_pow, hz1, map_one], ?_⟩
    intro l hl
    have h1 : z ^ l = 1 := by
      refine eq_of_pow_eq_one_of_residue_eq hn0 hnA (hzpow l) (one_pow _) ?_
      rw [map_pow, hl, map_one]
    have h2 : ζ₀ ^ l = 1 := by simpa [hz] using congrArg Subtype.val h1
    exact hζ₀.dvd_of_pow_eq_one l h2
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hres_a
  exact ⟨z ^ i, Q - 1, hn0, hnA, hzpow i, by rw [map_pow, hi]⟩

-- For a nontrivial `A`, an element of the decomposition group of `A` lies in the inertia group
-- exactly when it fixes every `ζ` with `ζ ^ n = 1` for some `n ≠ 0` that is a unit of `A`.
theorem mem_inertiaSubgroupIn_iff_forall_pow_eq_one [FunctionField F K] (A : ValuationSubring K')
    (hA : A ≠ ⊤) {g : Gal(K'/K)} (hgD : g ∈ A.decompositionSubgroup K) :
    g ∈ A.inertiaSubgroupIn K ↔
      ∀ (ζ : K') (n : ℕ), n ≠ 0 → (n : K') ∉ A.nonunits → ζ ^ n = 1 → g ζ = ζ := by
  constructor
  · intro hg ζ n hn hnA hζ
    exact ValuationSubring.apply_eq_self_of_pow_eq_one_of_mem_inertiaSubgroupIn_of_not_mem_nonunits
      hg hn hnA hζ
  · exact mem_inertiaSubgroupIn_of_forall_pow_eq_one A
      (exists_pow_eq_one_residue_eq (F := F) (K := K) A hA) hgD

end GlobalFunctionField

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
