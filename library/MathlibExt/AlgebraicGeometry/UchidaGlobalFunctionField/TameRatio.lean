/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.KummerCore
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.CyclotomicMatching
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Additivity

/-!
# Tame ratios

Internal lemmas for the reconstruction in Uchida's theorem. For extensions `K` of `F(X)` with `F`
finite and a valuation subring `A` of an extension `K'` of `K`, we study the tame ratios `s ϖ / ϖ`
of inertia elements `s` at invertible exponents `m`, where `ϖ ^ m` is a uniformizer of `A ∩ K`:
independence of choices, multiplicativity and reading of valuations. Their surjectivity onto the
`m`-th roots of unity is proved at nontrivial valuation subrings of the separable closure of a
global function field. Further lemmas give valuations of elements of subfields at their places, and
the divisibility of the degree of a divisor by a common divisor of its coefficients.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve

open scoped Pointwise

-- For an open subgroup `U` of a compact group, some positive `d` has `g ^ d ∈ U` for every `g`.
theorem exists_pow_mem_of_isOpen {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    ∃ d : ℕ, 0 < d ∧ ∀ g : G, g ^ d ∈ U := by
  have : Finite (G ⧸ U) := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨U.normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero,
    fun g => U.normalCore_le (U.normalCore.pow_index_mem g)⟩

section Tame

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsSepClosure K K']

omit [IsSepClosure K K'] in
-- For `ϖ ≠ 0` with `ϖ ^ m` in `K`, the ratio `s ϖ / ϖ` is an `m`-th root of unity.
theorem galois_ratio_pow_eq_one {m : ℕ} {π : K} {ϖ : K'} (hϖ0 : ϖ ≠ 0)
    (hϖ : ϖ ^ m = algebraMap K K' π) (s : Gal(K'/K)) : (s ϖ / ϖ) ^ m = 1 :=
  KRel.root_pow_eq_one (hϖ ▸ pow_ne_zero _ hϖ0) hϖ (s.commutes _)

omit [IsSepClosure K K'] in
-- For `m` nonzero in `K'`, an `m`-th root of a uniformizer is nonzero.
theorem ne_zero_of_irreducible {A : ValuationSubring K'} {m : ℕ} (hm : (m : K') ≠ 0)
    {π : A.comap (algebraMap K K')} (hπ : Irreducible π) {ϖ : K'}
    (hϖ : ϖ ^ m = algebraMap K K' π) : ϖ ≠ 0 := by
  refine ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hϖ.trans_ne ?_)
  rw [Ne, map_eq_zero_iff _ (algebraMap K K').injective, ZeroMemClass.coe_eq_zero]
  exact hπ.ne_zero

omit [IsSepClosure K K'] in
-- For `m` nonzero in `K'`, the tame ratio of exponent `m` of an inertia element does not depend on
-- the uniformizer or on its `m`-th root.
theorem ratio_eq_of_irreducible (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    (A : ValuationSubring K') {m : ℕ} (hm : (m : K') ≠ 0)
    {π π' : A.comap (algebraMap K K')} (hπ : Irreducible π) (hπ' : Irreducible π')
    {ϖ ϖ' : K'} (hϖ : ϖ ^ m = algebraMap K K' π) (hϖ' : ϖ' ^ m = algebraMap K K' π')
    {s : Gal(K'/K)} (hs : s ∈ A.inertiaSubgroupIn K) : s ϖ' / ϖ' = s ϖ / ϖ := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (by simp)
  have hmA := natCast_not_mem_nonunits_of_ne_zero (K := K) F A hm
  have key : ∀ {a b : A.comap (algebraMap K K')} {wa wb : K'}, Irreducible a →
      wa ^ m = algebraMap K K' a → wb ^ m = algebraMap K K' b →
      ∀ u : (A.comap (algebraMap K K'))ˣ, b = a * u → s wb / wb = s wa / wa := by
    intro a b wa wb ha hwa hwb u hu
    have ha0 : algebraMap K K' a ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap K K').injective, ZeroMemClass.coe_eq_zero]
      exact ha.ne_zero
    have hwa0 : wa ≠ 0 := ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hwa.trans_ne ha0)
    have hu0 : algebraMap K K' (u : A.comap (algebraMap K K')) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap K K').injective, ZeroMemClass.coe_eq_zero]
      exact u.ne_zero
    have hr : (wb / wa) ^ m = algebraMap K K' (u : A.comap (algebraMap K K')) := by
      rw [div_pow, hwa, hwb, hu, MulMemClass.coe_mul, map_mul, mul_div_cancel_left₀ _ ha0]
    have h1 : algebraMap K K' (u : A.comap (algebraMap K K')) ∈ A :=
      ValuationSubring.mem_comap.mp (u : A.comap (algebraMap K K')).2
    set v : A.comap (algebraMap K K') := ((u⁻¹ : (A.comap (algebraMap K K'))ˣ) :
      A.comap (algebraMap K K')) with hv
    have h2 : algebraMap K K' (v : K) ∈ A := ValuationSubring.mem_comap.mp v.2
    have h4 : algebraMap K K' (u : A.comap (algebraMap K K')) * algebraMap K K' (v : K) = 1 := by
      rw [← map_mul, ← MulMemClass.coe_mul, hv, Units.mul_inv]
      simp
    have hx : IsUnit (⟨_, h1⟩ : A) := IsUnit.of_mul_eq_one (⟨_, h2⟩ : A) (Subtype.ext h4)
    have hu1 := (A.valuation_eq_one_iff _).mp hx
    have hsr := apply_eq_self_of_pow_eq_of_mem_inertiaSubgroupIn hs hm0 hmA hu1
      (s.commutes _) hr
    have hr0 : wb / wa ≠ 0 :=
      ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hr.trans_ne hu0)
    have hwb' : wb = wb / wa * wa := by rw [div_mul_cancel₀ _ hwa0]
    rw [hwb', map_mul, hsr, mul_div_mul_left _ _ hr0]
  rcases ValuationRing.dvd_total π π' with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hu' : IsUnit u := (hπ'.isUnit_or_isUnit hu).resolve_left hπ.not_isUnit
    exact key hπ hϖ hϖ' hu'.unit hu
  · have hu' : IsUnit u := (hπ.isUnit_or_isUnit hu).resolve_left hπ'.not_isUnit
    exact (key hπ' hϖ' hϖ hu'.unit hu).symm

omit [IsSepClosure K K'] in
-- A uniformizer below a valuation subring has valuation less than one.
theorem valuation_lt_one_of_irreducible {A : ValuationSubring K'}
    {π : A.comap (algebraMap K K')} (hπ : Irreducible π) :
    A.valuation (algebraMap K K' π) < 1 := by
  have h1 : algebraMap K K' π ∈ A := ValuationSubring.mem_comap.mp π.2
  rcases (A.valuation_le_one_iff _).mpr h1 |>.lt_or_eq with h | h
  · exact h
  · exfalso
    have hπ0 : (π : K) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
    have hinv : algebraMap K K' (π : K)⁻¹ ∈ A := by
      rw [← A.valuation_le_one_iff, map_inv₀, map_inv₀, h, inv_one]
    apply hπ.not_isUnit
    exact IsUnit.of_mul_eq_one (⟨(π : K)⁻¹, hinv⟩ : A.comap (algebraMap K K'))
      (Subtype.ext (by simp [mul_inv_cancel₀ hπ0]))

-- For a nontrivial `A` and `m` nonzero in `K'`, every `m`-th root of unity is a tame ratio of
-- exponent `m` of an element of the inertia group of `A`.
theorem exists_ratio_eq (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤) {m : ℕ} (hm : (m : K') ≠ 0)
    {π : A.comap (algebraMap K K')} (hπ : Irreducible π) {ϖ : K'}
    (hϖ : ϖ ^ m = algebraMap K K' π) {ζ : K'} (hζ : ζ ^ m = 1) :
    ∃ s ∈ A.inertiaSubgroupIn K, s ϖ / ϖ = ζ := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (by simp)
  have hmA := natCast_not_mem_nonunits_of_ne_zero (K := K) F A hm
  obtain ⟨s, hsD, hsfix, hsϖ⟩ := exists_mem_inertia_apply_eq_mul F A hA hm0 hmA π hπ hϖ hζ
  exact ⟨s, (mem_inertiaSubgroupIn_iff_forall_pow_eq_one (F := F) A hA hsD).mpr hsfix, by
    rw [hsϖ, mul_div_cancel_right₀ _ (ne_zero_of_irreducible hm hπ hϖ)]⟩

omit [IsSepClosure K K'] in
-- For `m` nonzero in `K'`, tame ratios of exponent `m` are multiplicative on the inertia group.
theorem inertia_ratio_mul (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    (A : ValuationSubring K') {m : ℕ} (hm : (m : K') ≠ 0)
    {π : A.comap (algebraMap K K')} (hπ : Irreducible π) {ϖ : K'}
    (hϖ : ϖ ^ m = algebraMap K K' π) {s s' : Gal(K'/K)} (hs : s ∈ A.inertiaSubgroupIn K)
    (hs' : s' ∈ A.inertiaSubgroupIn K) : (s * s') ϖ / ϖ = (s ϖ / ϖ) * (s' ϖ / ϖ) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (by simp)
  have hmA := natCast_not_mem_nonunits_of_ne_zero (K := K) F A hm
  have h := congrArg Units.val (map_mul (tameRatio A (ne_zero_of_irreducible hm hπ hϖ) hm0 hmA
    ⟨_, hϖ.symm⟩) ⟨s, hs⟩ ⟨s', hs'⟩)
  rw [Units.val_mul] at h
  exact h

omit [IsSepClosure K K'] in
-- For `m` nonzero in `K'`, the tame ratio of exponent `m` of a power of an inertia element is the
-- power of its tame ratio.
theorem inertia_ratio_pow (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    (A : ValuationSubring K') {m : ℕ} (hm : (m : K') ≠ 0)
    {π : A.comap (algebraMap K K')} (hπ : Irreducible π) {ϖ : K'}
    (hϖ : ϖ ^ m = algebraMap K K' π) {s : Gal(K'/K)} (hs : s ∈ A.inertiaSubgroupIn K) (k : ℕ) :
    (s ^ k) ϖ / ϖ = (s ϖ / ϖ) ^ k := by
  induction k with
  | zero => simp [div_self (ne_zero_of_irreducible hm hπ hϖ)]
  | succ k ih =>
    rw [pow_succ, inertia_ratio_mul F A hm hπ hϖ (pow_mem hs k) hs, ih, pow_succ]

-- Irreducibility moves along an equality of valuation subrings.
theorem irreducible_of_eq {E : Type*} [Field E] {C C' : ValuationSubring E} (h : C = C')
    {π : C} (hπ : Irreducible π) : Irreducible (⟨π, h ▸ π.2⟩ : C') := by
  subst h
  exact hπ

omit [IsSepClosure K K'] in
-- If `α ^ m = x ≠ 0` and `v x ^ e = v π ^ k` for a uniformizer `π = ϖ ^ m` below `A`, with `m`
-- nonzero in `K'` and `v` the valuation of `A`, then `(s α / α) ^ e = (s ϖ / ϖ) ^ k` for every `s`
-- in the inertia group of `A` that fixes `x`.
theorem ratio_pow_eq_zpow (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    (A : ValuationSubring K') {m : ℕ} (hm : (m : K') ≠ 0)
    {π : A.comap (algebraMap K K')} (hπ : Irreducible π) {ϖ : K'}
    (hϖ : ϖ ^ m = algebraMap K K' π) {x α : K'} (hx : x ≠ 0) (hα : α ^ m = x) {e : ℕ} {k : ℤ}
    (hv : A.valuation x ^ e = A.valuation (algebraMap K K' π) ^ k) {s : Gal(K'/K)}
    (hs : s ∈ A.inertiaSubgroupIn K) (hsx : s x = x) : (s α / α) ^ e = (s ϖ / ϖ) ^ k := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (by simp)
  have hmA := natCast_not_mem_nonunits_of_ne_zero (K := K) F A hm
  have hϖ0 := ne_zero_of_irreducible hm hπ hϖ
  have hα0 : α ≠ 0 := ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hα.trans_ne hx)
  have hπ0 : algebraMap K K' π ≠ 0 := by rw [← hϖ]; exact pow_ne_zero _ hϖ0
  have hu : A.valuation (x ^ e / algebraMap K K' π ^ k) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, hv, div_self]
    exact zpow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hπ0)
  have hsu : s (x ^ e / algebraMap K K' π ^ k) = x ^ e / algebraMap K K' π ^ k := by
    rw [map_div₀, map_pow, map_zpow₀, hsx, AlgEquiv.commutes]
  have hy : (α ^ e / ϖ ^ k) ^ m = x ^ e / algebraMap K K' π ^ k := by
    rw [div_pow, ← pow_mul, mul_comm e m, pow_mul, hα, ← zpow_natCast (ϖ ^ k) m, ← zpow_mul,
      mul_comm k, zpow_mul, zpow_natCast, hϖ]
  have hfix := apply_eq_self_of_pow_eq_of_mem_inertiaSubgroupIn hs hm0 hmA hu hsu hy
  rw [map_div₀, map_pow, map_zpow₀, div_eq_div_iff (zpow_ne_zero _ ((map_ne_zero s).mpr hϖ0))
    (zpow_ne_zero _ hϖ0)] at hfix
  rw [div_pow, div_zpow, div_eq_div_iff (pow_ne_zero _ hα0) (zpow_ne_zero _ hϖ0), hfix, mul_comm]

end Tame

-- A unit of the place of a subfield is a unit of the valuation subring above it.
private theorem valuation_eq_one_of_ord_eq_zero {F L E : Type*} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra L E] (A : ValuationSubring E) (v : AlgebraicCurve.Place F L)
    (hv : v.toValuationSubring = A.comap (algebraMap L E)) {z : L} (hz : z ≠ 0)
    (h : v.ord z = 0) : A.valuation (algebraMap L E z) = 1 := by
  have h1 : z ∈ v.toValuationSubring := v.mem_of_ord_nonneg hz h.ge
  have h2 : z⁻¹ ∈ v.toValuationSubring :=
    v.mem_of_ord_nonneg (inv_ne_zero hz) (by rw [v.ord_inv, h, neg_zero])
  rw [hv] at h1 h2
  have h1' := ValuationSubring.mem_comap.mp h1
  have h2' := ValuationSubring.mem_comap.mp h2
  have hx : IsUnit (⟨_, h1'⟩ : A) := IsUnit.of_mul_eq_one (⟨_, h2'⟩ : A)
    (Subtype.ext (by rw [MulMemClass.coe_mul, ← map_mul, mul_inv_cancel₀ hz, map_one]; rfl))
  exact (A.valuation_eq_one_iff _).mp hx

-- For the place `v` of `L` below `A`, the valuation of a nonzero `z` in `L` is the `v.ord z`-th
-- power of the valuation of a uniformizer.
theorem valuation_eq_zpow_ord {F L E : Type*} [Field F] [Field L] [Field E] [Algebra F L]
    [Algebra L E] (A : ValuationSubring E) (v : AlgebraicCurve.Place F L)
    (hv : v.toValuationSubring = A.comap (algebraMap L E)) {π : A.comap (algebraMap L E)}
    (hπ : Irreducible π) {z : L} (hz : z ≠ 0) :
    A.valuation (algebraMap L E z) ^ 1 = A.valuation (algebraMap L E π) ^ v.ord z := by
  have hπ1 : v.ord (π : L) = 1 := v.ord_coe_irreducible (irreducible_of_eq hv.symm hπ)
  have hπ0 : (π : L) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  have hu0 : z / (π : L) ^ v.ord z ≠ 0 := div_ne_zero hz (zpow_ne_zero _ hπ0)
  have hu : v.ord (z / (π : L) ^ v.ord z) = 0 := by
    rw [div_eq_mul_inv, v.ord_mul hz (inv_ne_zero (zpow_ne_zero _ hπ0)), v.ord_inv, v.ord_zpow,
      hπ1, mul_one, add_neg_cancel]
  have h1 := valuation_eq_one_of_ord_eq_zero A v hv hu0 hu
  have hz' : algebraMap L E z =
      algebraMap L E (z / (π : L) ^ v.ord z) * algebraMap L E (π : L) ^ v.ord z := by
    rw [← map_zpow₀, ← map_mul, div_mul_cancel₀ _ (zpow_ne_zero _ hπ0)]
  rw [pow_one, hz', map_mul, h1, one_mul, map_zpow₀]

-- A divisor whose coefficients are all divisible by `n` has degree divisible by `n`.
theorem dvd_degree {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℤ}
    (D : AlgebraicCurve.Divisor F L) (h : ∀ v, n ∣ D v) : n ∣ AlgebraicCurve.Divisor.degree D := by
  have hsum : AlgebraicCurve.Divisor.degree D = ∑ v ∈ D.support, D v * (v.deg : ℤ) := by
    simp [AlgebraicCurve.Divisor.degree, Finsupp.sum]
  rw [hsum]
  exact Finset.dvd_sum fun v _ => (h v).mul_right _

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
