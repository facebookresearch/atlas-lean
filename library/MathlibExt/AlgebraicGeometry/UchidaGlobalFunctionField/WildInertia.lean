/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.LocalStructure
public import Mathlib.FieldTheory.KrullTopology

/-!
# Wild inertia is pro-`p`

Let `K` be a global function field of characteristic `p` with separable closure `K'` and `A` a
nontrivial valuation subring of `K'`. An element of the inertia group of `A` that fixes every
root, of order prime to `p`, of every element of `K` is a pro-`p` element of `Gal(K'/K)`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve IntermediateField
open scoped Pointwise

section Inertia

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

-- An element of the inertia group of a valuation subring `A` moves every element of `A` by an
-- element of the maximal ideal.
private theorem apply_sub_self_mem_nonunits_of_mem_inertiaSubgroupIn {A : ValuationSubring L}
    {h : L ≃ₐ[K] L} (hh : h ∈ A.inertiaSubgroupIn K) {y : L} (hy : y ∈ A) :
    h y - y ∈ A.nonunits := by
  obtain ⟨⟨g, hgD⟩, hgI, rfl⟩ := hh
  have hker : (MulSemiringAction.toRingAut (A.decompositionSubgroup K)
      (IsLocalRing.ResidueField A)) ⟨g, hgD⟩ = 1 := hgI
  have hres : IsLocalRing.residue A ((⟨g, hgD⟩ : A.decompositionSubgroup K) • (⟨y, hy⟩ : A)) =
      IsLocalRing.residue A ⟨y, hy⟩ := by
    rw [IsLocalRing.ResidueField.residue_smul]
    exact congrArg (fun f : RingAut (IsLocalRing.ResidueField A) =>
      f (IsLocalRing.residue A ⟨y, hy⟩)) hker
  have hmem : ((⟨g, hgD⟩ : A.decompositionSubgroup K) • (⟨y, hy⟩ : A)) - ⟨y, hy⟩ ∈
      IsLocalRing.maximalIdeal A := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hres, sub_self]
  exact ValuationSubring.coe_mem_nonunits_iff.mpr hmem

-- An element of the inertia group of `A` that fixes a unit `u` of `A` fixes every `n`-th root of
-- `u`, for `n ≠ 0` a unit of `A`.
theorem apply_eq_self_of_pow_eq_of_mem_inertiaSubgroupIn {A : ValuationSubring L}
    {h : L ≃ₐ[K] L} (hh : h ∈ A.inertiaSubgroupIn K) {n : ℕ} (hn : n ≠ 0)
    (hnA : (n : L) ∉ A.nonunits) {u y : L} (hu : A.valuation u = 1) (hhu : h u = u)
    (hy : y ^ n = u) : h y = y := by
  have hvy : A.valuation y = 1 := by
    have : A.valuation y ^ n = 1 := by rw [← map_pow, hy, hu]
    exact (pow_eq_one_iff_of_nonneg zero_le hn).mp this
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvy
    exact zero_ne_one hvy
  have hu0 : u ≠ 0 := by rw [← hy]; exact pow_ne_zero _ hy0
  have hyA : y ∈ A := (A.valuation_le_one_iff y).mp hvy.le
  have hyinv : y⁻¹ ∈ A := (A.valuation_le_one_iff _).mp (by rw [map_inv₀, hvy, inv_one])
  have hhD : h ∈ A.decompositionSubgroup K := by
    obtain ⟨⟨g, hgD⟩, -, rfl⟩ := hh
    exact hgD
  have hhyA : h y ∈ A := (A.subMulAction K).smul_mem ⟨h, hhD⟩ hyA
  set z := h y * y⁻¹ with hz
  have hzA : z ∈ A := mul_mem hhyA hyinv
  have hzn : (⟨z, hzA⟩ : A) ^ n = 1 := by
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one, hz]
    rw [mul_pow, ← map_pow, hy, hhu, inv_pow, hy, mul_inv_cancel₀ hu0]
  have hz1 : z - 1 ∈ A.nonunits := by
    have e : z - 1 = (h y - y) * y⁻¹ := by rw [hz]; field_simp
    rw [e, ValuationSubring.mem_nonunits_iff, map_mul, map_inv₀, hvy, inv_one, mul_one,
      ← ValuationSubring.mem_nonunits_iff]
    exact apply_sub_self_mem_nonunits_of_mem_inertiaSubgroupIn hh hyA
  have hres : IsLocalRing.residue A ⟨z, hzA⟩ = 1 := by
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue A), ← map_sub,
      IsLocalRing.residue_eq_zero_iff]
    exact ValuationSubring.coe_mem_nonunits_iff.mp hz1
  have h1 := ValuationSubring.eq_one_of_pow_eq_one_of_residue_eq_one hnA hzn hres
  have h2 : z = 1 := congrArg Subtype.val h1
  rw [hz] at h2
  exact (mul_inv_eq_one₀ hy0).mp h2

-- Resolvents. Let `ℓ > 1` be invertible in `L`, and let `h` fix a primitive `ℓ`-th root of unity
-- `ζ`. If `h ^ ℓ` fixes `e` but `h` does not, some `α ≠ 0` has `h α = η * α` with `η ^ ℓ = 1` and
-- `η ≠ 1`, and is fixed by every automorphism that fixes `ζ` and all `(h ^ i) e`.
theorem exists_resolvent {h : L ≃ₐ[K] L} {ℓ : ℕ} (hℓ : 1 < ℓ)
    (hℓL : (ℓ : L) ≠ 0) {ζ : L} (hζ : IsPrimitiveRoot ζ ℓ) (hhζ : h ζ = ζ) {e : L}
    (he1 : (h ^ ℓ) e = e) (he2 : h e ≠ e) :
    ∃ α : L, α ≠ 0 ∧ (∃ η : L, η ^ ℓ = 1 ∧ η ≠ 1 ∧ h α = η * α) ∧
      ∀ s : L ≃ₐ[K] L, s ζ = ζ → (∀ i : ℕ, s ((h ^ i) e) = (h ^ i) e) → s α = α := by
  set f : ℕ → ℕ → L := fun j i => (ζ ^ j) ^ i * (h ^ i) e with hf
  set R : ℕ → L := fun j => ∑ i ∈ Finset.range ℓ, f j i with hRdef
  have hR : ∀ j, ζ ^ j * h (R j) = R j := by
    intro j
    have h1 : ζ ^ j * h (R j) = ∑ i ∈ Finset.range ℓ, f j (i + 1) := by
      rw [hRdef, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hf]
      rw [map_mul, map_pow, map_pow, hhζ, pow_succ' h, AlgEquiv.mul_apply, pow_succ (ζ ^ j)]
      ring
    have hfℓ : f j ℓ = e := by
      change (ζ ^ j) ^ ℓ * (h ^ ℓ) e = e
      rw [he1, ← pow_mul, mul_comm j ℓ, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    have hf0 : f j 0 = e := by simp [hf]
    have h2 := Finset.sum_range_succ' (f j) ℓ
    have h3 := Finset.sum_range_succ (f j) ℓ
    rw [h1]
    change _ = ∑ i ∈ Finset.range ℓ, f j i
    rw [hfℓ] at h3
    rw [hf0] at h2
    linear_combination h3 - h2
  have hterm : ∀ i ∈ Finset.range ℓ,
      ∑ j ∈ Finset.range ℓ, f j i = if i = 0 then (ℓ : L) * e else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    split_ifs with hi0
    · subst hi0
      simp [hf]
    · have hx1 : ζ ^ i ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hi0 hi
      have hgeom : ∑ j ∈ Finset.range ℓ, (ζ ^ i) ^ j = 0 := by
        rw [geom_sum_eq hx1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
          zero_div]
      calc ∑ j ∈ Finset.range ℓ, f j i = (∑ j ∈ Finset.range ℓ, (ζ ^ i) ^ j) * (h ^ i) e := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            change (ζ ^ j) ^ i * (h ^ i) e = (ζ ^ i) ^ j * (h ^ i) e
            ring
        _ = 0 := by rw [hgeom, zero_mul]
  have hsum : ∑ j ∈ Finset.range ℓ, R j = (ℓ : L) * e := by
    simp only [hRdef]
    rw [Finset.sum_comm, Finset.sum_congr rfl hterm]
    simp [Finset.sum_ite_eq', show 0 < ℓ by omega]
  obtain ⟨j, hj, hj0, hRj0⟩ : ∃ j ∈ Finset.range ℓ, j ≠ 0 ∧ R j ≠ 0 := by
    by_contra hne
    push Not at hne
    have hR0 : R 0 = (ℓ : L) * e := by
      rw [← hsum, Finset.sum_eq_single 0 (fun j hj hj0 => hne j hj hj0)
        (fun h0 => absurd (Finset.mem_range.mpr (by omega)) h0)]
    have hfix : h ((ℓ : L) * e) = (ℓ : L) * e := by
      rw [← hR0]
      have := hR 0
      rwa [pow_zero, one_mul] at this
    rw [map_mul, map_natCast] at hfix
    exact he2 (mul_left_cancel₀ hℓL hfix)
  rw [Finset.mem_range] at hj
  have hζj : ζ ^ j ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
  refine ⟨R j, hRj0, ⟨(ζ ^ j)⁻¹, ?_, inv_ne_one.mpr (hζ.pow_ne_one_of_pos_of_lt hj0 hj), ?_⟩, ?_⟩
  · rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
  · have := hR j
    field_simp
    linear_combination this
  · intro s hsζ hse
    simp only [hRdef, hf, map_sum, map_mul, map_pow, hsζ, hse]

-- Extracting `ℓ`-th roots of valuations. Let `L` be a separably closed field of prime
-- characteristic `p` over `K`, `A` a valuation subring of `L`, `π ≠ 0` in `K` and `h` an
-- automorphism of `L` over `K` fixing every root of `π` of order prime to `p`. Let `b ≠ 0` be
-- fixed by `h` with `A.valuation b ^ N = A.valuation π ^ k` for some `N > 0`. For `ℓ` prime to `p`,
-- some nonzero `c` fixed by `h` has `A.valuation c ^ ℓ = A.valuation b`.
private theorem exists_fixed_valuation_pow_eq [IsSepClosed L] (A : ValuationSubring L) {p : ℕ}
    (hp : p.Prime) [CharP L p] (h : L ≃ₐ[K] L) {π : K} (hπ0 : π ≠ 0)
    (htame : ∀ (ϖ : L) (M : ℕ), M ≠ 0 → ¬ p ∣ M → ϖ ^ M = algebraMap K L π → h ϖ = ϖ)
    {b : L} (hb0 : b ≠ 0) (hhb : h b = b) {N : ℕ} (hN : 0 < N) {k : ℤ}
    (hbN : A.valuation b ^ N = A.valuation (algebraMap K L π) ^ k) {ℓ : ℕ} (hℓ0 : ℓ ≠ 0)
    (hℓp : ¬ p ∣ ℓ) :
    ∃ c : L, c ≠ 0 ∧ h c = c ∧ A.valuation c ^ ℓ = A.valuation b := by
  obtain ⟨r, N₀, hpN₀, hNeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' p hp.ne_one
  have hN₀ : N₀ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hNeq
    omega
  have hM : ¬ p ∣ N₀ * ℓ := fun hd => (hp.dvd_mul.mp hd).elim hpN₀ hℓp
  have hMK : ((N₀ * ℓ : ℕ) : L) ≠ 0 := fun h0 => hM ((CharP.cast_eq_zero_iff L p _).mp h0)
  have : NeZero ((N₀ * ℓ : ℕ) : L) := ⟨hMK⟩
  obtain ⟨ϖ, hϖ⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K L π) (N₀ * ℓ)
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [zero_pow (mul_ne_zero hN₀ hℓ0)] at hϖ
    exact hπ0 ((map_eq_zero_iff _ (algebraMap K L).injective).mp hϖ.symm)
  have hhϖ : h ϖ = ϖ := htame ϖ (N₀ * ℓ) (mul_ne_zero hN₀ hℓ0) hM hϖ
  have hcop : Nat.Coprime ℓ (p ^ r) :=
    Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp).mpr hℓp).symm
  set a := Nat.gcdA ℓ (p ^ r) with ha
  set β := Nat.gcdB ℓ (p ^ r) with hβ
  have hbez : (ℓ : ℤ) * a + ((p ^ r : ℕ) : ℤ) * β = 1 := by
    have := Nat.gcd_eq_gcd_ab ℓ (p ^ r)
    rw [hcop.gcd_eq_one, Nat.cast_one] at this
    exact this.symm
  refine ⟨b ^ a * ϖ ^ (k * β), mul_ne_zero (zpow_ne_zero _ hb0) (zpow_ne_zero _ hϖ0),
    by rw [map_mul, map_zpow₀, map_zpow₀, hhb, hhϖ], ?_⟩
  set V := A.valuation with hV
  have hVb : V b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb0
  have hVϖ : V ϖ ≠ 0 := (Valuation.ne_zero_iff _).mpr hϖ0
  have hVπ : V (algebraMap K L π) = V ϖ ^ (N₀ * ℓ) := by rw [← hϖ, map_pow]
  have key : V b ^ (p ^ r) = V ϖ ^ (ℓ * k) := by
    have e1 : (V b ^ (p ^ r)) ^ N₀ = (V ϖ ^ (ℓ * k)) ^ N₀ := by
      rw [← pow_mul, ← hNeq, hbN, hVπ, ← zpow_natCast (V ϖ ^ (ℓ * k)), ← zpow_mul,
        ← zpow_natCast (V ϖ), ← zpow_mul]
      congr 1
      push_cast
      ring
    exact (pow_left_inj₀ zero_le zero_le hN₀).mp e1
  rw [map_mul, map_zpow₀, map_zpow₀, mul_pow, ← zpow_natCast, ← zpow_natCast (V ϖ ^ (k * β)),
    ← zpow_mul, ← zpow_mul]
  conv_rhs => rw [← zpow_one (V b), ← hbez, zpow_add₀ hVb, zpow_mul (V b) ((p ^ r : ℕ) : ℤ) β,
    zpow_natCast, key, ← zpow_mul]
  rw [mul_comm (ℓ : ℤ) a]
  congr 2
  ring

-- In prime characteristic `p`, a natural number prime to `p` is a unit of every valuation subring.
theorem natCast_not_mem_nonunits (A : ValuationSubring L) {p : ℕ} (hp : p.Prime) [CharP L p]
    {n : ℕ} (hn : ¬ p ∣ n) : (n : L) ∉ A.nonunits := by
  have : Fact p.Prime := ⟨hp⟩
  have hnp : (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h1 : (n : L) ^ (p - 1) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) L) (ZMod.pow_card_sub_one_eq_one hnp)
    rwa [map_pow, map_natCast, map_one] at this
  have h2 : A.valuation (n : L) = 1 := by
    have h3 : A.valuation (n : L) ^ (p - 1) = 1 := by rw [← map_pow, h1, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le (by have := hp.two_le; omega)).mp h3
  rw [ValuationSubring.mem_nonunits_iff, h2]
  exact lt_irrefl 1

end Inertia

section GlobalFunctionField

-- Let `A` be a nontrivial valuation subring of the separable closure of a global function field
-- `K`, `π ≠ 0` in `K` of valuation less than one, and `b ≠ 0`. Some positive power of the valuation
-- of `b` is an integer power of the valuation of `π`.
theorem exists_valuation_pow_eq_zpow {F K K' : Type*} [Field F] [Finite F] [Field K] [Field K']
    [Algebra (RatFunc F) K] [FunctionField F K] [Algebra K K'] [IsSepClosure K K']
    (A : ValuationSubring K') (hA : A ≠ ⊤) {π : K} (hπ0 : π ≠ 0)
    (hπ : A.valuation (algebraMap K K' π) < 1) {b : K'} (hb : b ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ k : ℤ, A.valuation b ^ N = A.valuation (algebraMap K K' π) ^ k := by
  set L : IntermediateField K K' := K⟮b⟯ with hL
  let : Algebra (RatFunc F) L := ((algebraMap K L).comp (algebraMap (RatFunc F) K)).toAlgebra
  have : IsScalarTower (RatFunc F) K L := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional K L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral b)
  have : FunctionField F L := Module.Finite.trans K L
  let : Algebra F L := ((algebraMap (RatFunc F) L).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) L := IsScalarTower.of_algebraMap_eq' rfl
  set B := A.comap (algebraMap L K') with hBdef
  have hB : B ≠ ⊤ := comap_ne_top_of_ne_top A hA
  set w := placeOfValuationSubring (F := F) B hB with hw
  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible w.toValuationSubring
  have hunit : ∀ u : w.toValuationSubringˣ,
      A.valuation (algebraMap L K' ((u : w.toValuationSubring) : L)) = 1 := by
    intro u
    have h1 : algebraMap L K' ((u : w.toValuationSubring) : L) ∈ A := (u : w.toValuationSubring).2
    have h2 : algebraMap L K' (((u⁻¹ : w.toValuationSubringˣ) : w.toValuationSubring) : L) ∈ A :=
      ((u⁻¹ : w.toValuationSubringˣ) : w.toValuationSubring).2
    have hprod : algebraMap L K' ((u : w.toValuationSubring) : L) *
        algebraMap L K' (((u⁻¹ : w.toValuationSubringˣ) : w.toValuationSubring) : L) = 1 := by
      rw [← map_mul, ← map_one (algebraMap L K')]
      congr 1
      exact congrArg Subtype.val (Units.mul_inv u)
    have h3 := (A.valuation_le_one_iff _).mpr h1
    have h4 := (A.valuation_le_one_iff _).mpr h2
    have h5 : A.valuation (algebraMap L K' ((u : w.toValuationSubring) : L)) *
        A.valuation (algebraMap L K' (((u⁻¹ : w.toValuationSubringˣ) : w.toValuationSubring) : L))
        = 1 := by rw [← map_mul, hprod, map_one]
    exact le_antisymm h3 (by
      by_contra hlt
      push Not at hlt
      have := mul_lt_one_of_lt_of_le hlt h4
      rw [h5] at this
      exact lt_irrefl 1 this)
  set b' : L := ⟨b, mem_adjoin_simple_self K b⟩ with hb'
  have hb'0 : b' ≠ 0 := fun h => hb (congrArg Subtype.val h)
  have hπL0 : algebraMap K L π ≠ 0 := (map_ne_zero _).mpr hπ0
  set j := w.ord b' with hj
  obtain ⟨ub, hub⟩ := w.exists_unit_mul_zpow hb'0 hπ₀
  obtain ⟨uπ, huπ⟩ := w.exists_unit_mul_zpow hπL0 hπ₀
  set e := w.ord (algebraMap K L π) with he
  have he0 : 0 < e := by
    have hmem : algebraMap K L π ∈ w.toValuationSubring := by
      change algebraMap L K' (algebraMap K L π) ∈ A
      rw [← IsScalarTower.algebraMap_apply]
      exact (A.valuation_le_one_iff _).mp hπ.le
    have hmax : (⟨algebraMap K L π, hmem⟩ : w.toValuationSubring) ∈
        IsLocalRing.maximalIdeal w.toValuationSubring := by
      rw [ValuationSubring.valuation_lt_one_iff]
      have : A.valuation (algebraMap L K' (algebraMap K L π)) < 1 := by
        rw [← IsScalarTower.algebraMap_apply]
        exact hπ
      rw [← ValuationSubring.mem_nonunits_iff] at this ⊢
      exact (mem_nonunits_comap_iff (algebraMap L K') A _).mpr this
    exact (Place.mem_maximalIdeal_iff_ord_pos w hπL0 hmem).mp hmax
  refine ⟨e.toNat, by omega, j, ?_⟩
  have hb_eq : b = algebraMap L K' b' := rfl
  have hπ_eq : algebraMap K K' π = algebraMap L K' (algebraMap K L π) :=
    IsScalarTower.algebraMap_apply K L K' π
  rw [hb_eq, hπ_eq, hub, huπ]
  simp only [map_mul, map_zpow₀, hunit, one_mul]
  rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, Int.toNat_of_nonneg he0.le, mul_comm]

private theorem apply_eq_self_of_pow_prime_apply_eq_self {F K K' : Type*} [Field F] [Finite F]
    [Field K] [Field K'] [Algebra (RatFunc F) K] [FunctionField F K] [Algebra K K']
    [IsSepClosure K K'] (A : ValuationSubring K') (hA : A ≠ ⊤) {h : Gal(K'/K)}
    (hhI : h ∈ A.inertiaSubgroupIn K)
    (htame : ∀ (ϖ : K') (M : ℕ), M ≠ 0 → (M : K') ∉ A.nonunits →
      ϖ ^ M ∈ (algebraMap K K').range → h ϖ = ϖ)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ ringChar F) {e : K'} (he1 : (h ^ ℓ) e = e) :
    h e = e := by
  by_contra he2
  set p := ringChar F with hpdef
  have hp : p.Prime := CharP.char_is_prime F p
  have : CharP (RatFunc F) p := charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc F) K).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have hpℓ : ¬ p ∣ ℓ := fun hd => hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd).symm
  have hℓK : (ℓ : K') ≠ 0 := fun h0 => hpℓ ((CharP.cast_eq_zero_iff K' p ℓ).mp h0)
  have hℓA : (ℓ : K') ∉ A.nonunits := natCast_not_mem_nonunits A hp hpℓ
  have : NeZero (ℓ : K') := ⟨hℓK⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' ℓ
  have hhζ : h ζ = ζ :=
    ValuationSubring.apply_eq_self_of_pow_eq_one_of_mem_inertiaSubgroupIn_of_not_mem_nonunits
      hhI hℓ.ne_zero hℓA hζ.pow_eq_one
  obtain ⟨α, hα0, ⟨η, hηℓ, hη1, hhα⟩, -⟩ := exists_resolvent hℓ.one_lt hℓK hζ hhζ he1 he2
  -- an element `π` of `K` with `A.valuation π < 1`
  obtain ⟨x, hx⟩ : ∃ x : K, x ∉ A.comap (algebraMap K K') := by
    by_contra hall
    push Not at hall
    exact comap_ne_top_of_ne_top (L := K) A hA (eq_top_iff.mpr fun x _ => hall x)
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
  set π := x⁻¹ with hπdef
  have hπ0 : π ≠ 0 := inv_ne_zero hx0
  have hπ : A.valuation (algebraMap K K' π) < 1 := by
    rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff, not_le] at hx
    rw [hπdef, map_inv₀, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hx
  obtain ⟨b, hb⟩ : ∃ b : K', b = α ^ ℓ := ⟨_, rfl⟩
  have hb0 : b ≠ 0 := hb ▸ pow_ne_zero _ hα0
  have hhb : h b = b := by rw [hb, map_pow, hhα, mul_pow, hηℓ, one_mul]
  obtain ⟨N, hN, k, hbN⟩ := exists_valuation_pow_eq_zpow (F := F) A hA hπ0 hπ hb0
  have htame' : ∀ (ϖ : K') (M : ℕ), M ≠ 0 → ¬ p ∣ M → ϖ ^ M = algebraMap K K' π → h ϖ = ϖ :=
    fun ϖ M hM hpM hϖ => htame ϖ M hM (natCast_not_mem_nonunits A hp hpM) ⟨π, hϖ.symm⟩
  obtain ⟨c, hc0, hhc, hvc⟩ :=
    exists_fixed_valuation_pow_eq A hp h hπ0 htame' hb0 hhb hN hbN hℓ.ne_zero hpℓ
  obtain ⟨u, hu⟩ : ∃ u : K', u = b / c ^ ℓ := ⟨_, rfl⟩
  have hvu : A.valuation u = 1 := by
    rw [hu, map_div₀, map_pow, hvc, div_self ((Valuation.ne_zero_iff _).mpr hb0)]
  have hhu : h u = u := by rw [hu, map_div₀, map_pow, hhb, hhc]
  obtain ⟨y, hy⟩ : ∃ y : K', y = α / c := ⟨_, rfl⟩
  have hyu : y ^ ℓ = u := by rw [hy, hu, div_pow, hb]
  have hhy := apply_eq_self_of_pow_eq_of_mem_inertiaSubgroupIn hhI hℓ.ne_zero hℓA hvu hhu hyu
  have hy0 : y ≠ 0 := hy ▸ div_ne_zero hα0 hc0
  apply hη1
  have : h y = η * y := by rw [hy, map_div₀, hhα, hhc, mul_div_assoc]
  rw [hhy] at this
  exact (mul_eq_right₀ hy0).mp this.symm

-- An element `τ` of the inertia group of a nontrivial `A` that fixes every `ϖ` with `ϖ ^ M` in `K`,
-- for every `M ≠ 0` that is a unit of `A`, is a pro-`p` element for the characteristic `p`: every
-- open subgroup contains some `τ ^ (p ^ k)`.
theorem exists_pow_pow_mem_of_mem_inertiaSubgroupIn {F K K' : Type*} [Field F] [Finite F]
    [Field K] [Field K'] [Algebra (RatFunc F) K] [FunctionField F K] [Algebra K K']
    [IsSepClosure K K'] (A : ValuationSubring K') (hA : A ≠ ⊤) {τ : Gal(K'/K)}
    (hτ : τ ∈ A.inertiaSubgroupIn K)
    (htame : ∀ (ϖ : K') (M : ℕ), M ≠ 0 → (M : K') ∉ A.nonunits →
      ϖ ^ M ∈ (algebraMap K K').range → τ ϖ = ϖ)
    (U : Subgroup Gal(K'/K)) (hU : IsOpen (U : Set Gal(K'/K))) :
    ∃ k : ℕ, τ ^ (ringChar F ^ k) ∈ U := by
  set p := ringChar F with hpdef
  have hp : p.Prime := CharP.char_is_prime F p
  have htame_pow : ∀ n : ℕ, ∀ (ϖ : K') (M : ℕ), M ≠ 0 → (M : K') ∉ A.nonunits →
      ϖ ^ M ∈ (algebraMap K K').range → (τ ^ n) ϖ = ϖ := by
    intro n ϖ M hM hMA hϖ
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, htame ϖ M hM hMA hϖ, ih]
  -- every element has a `p`-power period under `τ`
  have hper : ∀ e : K', ∃ a : ℕ, (τ ^ (p ^ a)) e = e := by
    intro e
    have hint : IsIntegral K e := Algebra.IsIntegral.isIntegral e
    have hmem : ∀ n : ℕ, (τ ^ n) e ∈ (minpoly K e).rootSet K' := fun n =>
      (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hint)).mpr (by
        rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero])
    have : Finite ((minpoly K e).rootSet K') := (Polynomial.rootSet_finite _ _).to_subtype
    obtain ⟨i, j, hij, hfij⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => (⟨(τ ^ n) e, hmem n⟩ : (minpoly K e).rootSet K'))
    have hfij' : (τ ^ i) e = (τ ^ j) e := congrArg Subtype.val hfij
    have hperiodic : ∃ n : ℕ, 0 < n ∧ (τ ^ n) e = e := by
      rcases lt_or_gt_of_ne hij with h | h
      · refine ⟨j - i, by omega, ?_⟩
        apply (τ ^ i).injective
        rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le, hfij']
      · refine ⟨i - j, by omega, ?_⟩
        apply (τ ^ j).injective
        rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le, hfij']
    obtain ⟨n, hn, hne⟩ := hperiodic
    have hpt : Function.IsPeriodicPt τ n e := by
      change τ^[n] e = e
      rw [← AlgEquiv.coe_pow]
      exact hne
    set L := Function.minimalPeriod τ e with hL
    have hL0 : 0 < L := hpt.minimalPeriod_pos hn
    have hLe : (τ ^ L) e = e := by
      rw [AlgEquiv.coe_pow]
      exact Function.iterate_minimalPeriod
    have huniq : ∀ {d : ℕ}, d.Prime → d ∣ L → d = p := by
      intro d hd hdL
      by_contra hdp
      obtain ⟨m, hm⟩ := hdL
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at hm; omega
        · exact h
      have hfix := apply_eq_self_of_pow_prime_apply_eq_self (F := F) A hA (h := τ ^ m)
        (Subgroup.pow_mem _ hτ m) (htame_pow m) hd hdp
        (by rw [← pow_mul, mul_comm, ← hm, hLe])
      have hpt' : Function.IsPeriodicPt τ m e := by
        change τ^[m] e = e
        rw [← AlgEquiv.coe_pow]
        exact hfix
      have hdvd := hpt'.minimalPeriod_dvd
      rw [← hL] at hdvd
      have := Nat.le_of_dvd hm0 hdvd
      have := hd.two_le
      nlinarith
    refine ⟨L.primeFactorsList.length, ?_⟩
    rw [← Nat.eq_prime_pow_of_unique_prime_dvd hL0.ne' huniq]
    exact hLe
  -- an open subgroup contains the fixing subgroup of a finite-dimensional subfield
  have hU1 : (U : Set Gal(K'/K)) ∈ nhds 1 := hU.mem_nhds U.one_mem
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff K K' U).mp hU1
  set b := Module.finBasis K E with hb
  choose a ha using fun i => hper (b i : K')
  refine ⟨∑ i, a i, hEU ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => ?_)⟩
  have hbi : ∀ i, (τ ^ (p ^ ∑ i, a i)) (b i : K') = b i := by
    intro i
    obtain ⟨c, hc⟩ : p ^ a i ∣ p ^ ∑ i, a i :=
      pow_dvd_pow p (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [hc, pow_mul]
    clear hc
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ, AlgEquiv.mul_apply, ha i, ih]
  have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : K') := by
    have := congrArg E.val (b.sum_repr ⟨x, hx⟩)
    rw [map_sum] at this
    simpa using this.symm
  rw [hx', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hbi i]

end GlobalFunctionField

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
