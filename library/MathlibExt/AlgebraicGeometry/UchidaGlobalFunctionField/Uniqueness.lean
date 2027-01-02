/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.ProEll

/-!
# A nontrivial pro-`ℓ` automorphism fixes at most one nontrivial valuation subring

Let `K` be a global function field with separable closure `K'` and `ℓ` an odd prime different
from the characteristic. A nontrivial pro-`ℓ` element of `Gal(K'/K)` lies in the decomposition
group of at most one nontrivial valuation subring of `K'`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsSepClosure K K']

-- For a nontrivial valuation subring of `K'`, some nonzero element of `K` has valuation less than
-- one.
theorem exists_valuation_algebraMap_lt_one (B : ValuationSubring K') (hB : B ≠ ⊤) :
    ∃ π : K, π ≠ 0 ∧ B.valuation (algebraMap K K' π) < 1 := by
  obtain ⟨x, hx⟩ : ∃ x : K, x ∉ B.comap (algebraMap K K') := by
    by_contra hall
    push Not at hall
    exact comap_ne_top_of_ne_top (L := K) B hB (eq_top_iff.mpr fun x _ => hall x)
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
  refine ⟨x⁻¹, inv_ne_zero hx0, ?_⟩
  rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff, not_le] at hx
  rw [map_inv₀, map_inv₀]
  exact inv_lt_one_of_one_lt₀ hx

-- For a nontrivial valuation subring of `K'` and each `c ≠ 0`, a sufficiently high power of an
-- element `t ≠ 0` with valuation less than one has valuation below that of `c`.
private theorem exists_valuation_pow_lt (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] (B : ValuationSubring K') (hB : B ≠ ⊤) {t : K'} (ht0 : t ≠ 0)
    (ht : B.valuation t < 1) {c : K'} (hc : c ≠ 0) :
    ∃ n : ℕ, B.valuation t ^ n < B.valuation c := by
  obtain ⟨π, hπ0, hπ⟩ := exists_valuation_algebraMap_lt_one (K := K) B hB
  obtain ⟨N, hN, k, htN⟩ := exists_valuation_pow_eq_zpow (F := F) B hB hπ0 hπ ht0
  obtain ⟨M, hM, j, hcM⟩ := exists_valuation_pow_eq_zpow (F := F) B hB hπ0 hπ hc
  set w := B.valuation (algebraMap K K' π) with hw
  have hw0 : 0 < w := (Valuation.pos_iff _).2 ((map_ne_zero _).2 hπ0)
  have hk : 0 < k := by
    by_contra hk
    push Not at hk
    have h1 : B.valuation t ^ N < 1 := pow_lt_one₀ zero_le ht hN.ne'
    rw [htN] at h1
    exact absurd h1 (not_lt.2 (one_le_zpow_of_nonpos₀ hw0 hπ.le hk))
  refine ⟨N * (j.natAbs + 1), ?_⟩
  by_contra hle
  push Not at hle
  have h1 : B.valuation c ^ M ≤ (B.valuation t ^ (N * (j.natAbs + 1))) ^ M :=
    pow_le_pow_left₀ zero_le hle M
  have h3 : (B.valuation t ^ (N * (j.natAbs + 1))) ^ M =
      w ^ (k * ((j.natAbs + 1 : ℕ) : ℤ) * (M : ℤ)) := by
    rw [pow_mul, htN, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_assoc]
  rw [hcM, h3] at h1
  have h2 : j < k * ((j.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) := by
    have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
    have hj : j < ((j.natAbs + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_succ]
      exact Int.lt_add_one_iff.mpr Int.le_natAbs
    have hpos : (0 : ℤ) < ((j.natAbs + 1 : ℕ) : ℤ) := by positivity
    have h4 : ((j.natAbs + 1 : ℕ) : ℤ) ≤ k * ((j.natAbs + 1 : ℕ) : ℤ) :=
      le_mul_of_one_le_left hpos.le (by omega)
    have h5 : k * ((j.natAbs + 1 : ℕ) : ℤ) ≤ k * ((j.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) :=
      le_mul_of_one_le_right (mul_pos hk hpos).le hM1
    exact lt_of_lt_of_le hj (h4.trans h5)
  exact absurd h1 (not_le.2 (zpow_lt_zpow_right_of_lt_one₀ hw0 hπ h2))

-- A valuation subring of `K'` contained in a nontrivial one is equal to it.
private theorem eq_of_le_of_ne_top (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] {B B' : ValuationSubring K'} (hB : B ≠ ⊤) (hle : B' ≤ B) : B' = B := by
  refine le_antisymm hle fun x hxB => ?_
  by_contra hxB'
  have hB' : B' ≠ ⊤ := fun h => hB (top_le_iff.mp (h ▸ hle))
  have hx0 : x ≠ 0 := by rintro rfl; exact hxB' (zero_mem _)
  obtain ⟨π, hπ0, hπ⟩ := exists_valuation_algebraMap_lt_one (K := K) B hB
  have hπ' : B'.valuation (algebraMap K K' π) < 1 := by
    have h1 : algebraMap K K' π ∈ B.nonunits := (ValuationSubring.mem_nonunits_iff _).2 hπ
    exact (ValuationSubring.mem_nonunits_iff _).1
      ((ValuationSubring.nonunits_le_nonunits.2 hle) h1)
  obtain ⟨N, hN, k, hxN⟩ := exists_valuation_pow_eq_zpow (F := F) B' hB' hπ0 hπ' hx0
  set π' := algebraMap K K' π with hπ'def
  have hπ'0 : π' ≠ 0 := (map_ne_zero _).2 hπ0
  have hx1 : 1 < B'.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]
    exact hxB'
  have hk : k < 0 := by
    by_contra hk
    push Not at hk
    have h1 : 1 < B'.valuation x ^ N := one_lt_pow₀ hx1 hN.ne'
    rw [hxN] at h1
    exact absurd h1 (not_lt.2 (zpow_le_one₀ ((Valuation.pos_iff _).2 hπ'0)
      hπ'.le hk))
  -- `u = x ^ N * π' ^ (-k)` is a unit of `B'`, hence lies in `B` with its inverse
  have hu : B'.valuation (x ^ N * π' ^ (-k))⁻¹ ≤ 1 := by
    rw [map_inv₀, map_mul, map_pow, map_zpow₀, hxN, zpow_neg,
      mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero _).2 hπ'0)), inv_one]
  have huB : (x ^ N * π' ^ (-k))⁻¹ ∈ B := hle ((ValuationSubring.valuation_le_one_iff _ _).1 hu)
  have hmem : x ^ N * (x ^ N * π' ^ (-k))⁻¹ ∈ B := mul_mem (pow_mem hxB N) huB
  have heq : x ^ N * (x ^ N * π' ^ (-k))⁻¹ = π' ^ k := by
    rw [mul_inv, zpow_neg, inv_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), one_mul]
  rw [heq, ← ValuationSubring.valuation_le_one_iff, map_zpow₀] at hmem
  exact absurd hmem (not_le.2 (one_lt_zpow_of_neg₀ ((Valuation.pos_iff _).2 hπ'0) hπ hk))

omit [IsSepClosure K K'] in
-- the approximation step, for an element `u` small at `B` and large at `B'`
private theorem approx_mem_nonunits {B B' : ValuationSubring K'} {x u : K'} (hx0 : x ≠ 0)
    (hx1 : x ≠ 1) (hu0 : u ≠ 0) (hu1 : B.valuation u < 1)
    (hu2 : B.valuation u < B.valuation (x / (1 - x))) (hu3 : B'.valuation u⁻¹ < 1)
    (hu4 : B'.valuation u⁻¹ < B'.valuation (x - 1)⁻¹) :
    (x + u) / (1 + u) / x - 1 ∈ B.nonunits ∧ (x + u) / (1 + u) - 1 ∈ B'.nonunits := by
  have h1u : B.valuation (1 + u) = 1 := Valuation.map_one_add_of_lt _ hu1
  have h1u0 : 1 + u ≠ 0 := by
    intro h
    rw [h, map_zero] at h1u
    exact zero_ne_one h1u
  have h1u' : B'.valuation (1 + u⁻¹) = 1 := Valuation.map_one_add_of_lt _ hu3
  have h1u0' : 1 + u⁻¹ ≠ 0 := by
    intro h
    rw [h, map_zero] at h1u'
    exact zero_ne_one h1u'
  have hx10 : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have hxm10 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  constructor
  · rw [ValuationSubring.mem_nonunits_iff]
    have : (x + u) / (1 + u) / x - 1 = u * (1 - x) / (x * (1 + u)) := by
      field_simp
      ring
    rw [this, map_div₀, map_mul, map_mul, h1u, mul_one]
    rw [map_div₀] at hu2
    have hv1x : 0 < B.valuation (1 - x) := (Valuation.pos_iff _).2 hx10
    have hvx : 0 < B.valuation x := (Valuation.pos_iff _).2 hx0
    rw [div_lt_one₀ hvx]
    calc B.valuation u * B.valuation (1 - x)
        < B.valuation x / B.valuation (1 - x) * B.valuation (1 - x) :=
          mul_lt_mul_of_pos_right hu2 hv1x
      _ = B.valuation x := div_mul_cancel₀ _ hv1x.ne'
  · rw [ValuationSubring.mem_nonunits_iff]
    have h1 : (x + u) / (1 + u) - 1 = (x - 1) / (1 + u) := by
      rw [div_sub_one h1u0]
      congr 1
      ring
    have h2 : B'.valuation (1 + u) = B'.valuation u := by
      have : 1 + u = u * (1 + u⁻¹) := by rw [mul_add, mul_one, mul_inv_cancel₀ hu0, add_comm]
      rw [this, map_mul, h1u', mul_one]
    rw [h1, map_div₀, h2, div_eq_mul_inv, ← map_inv₀]
    rw [map_inv₀] at hu4
    have hvx1 : 0 < B'.valuation (x - 1) := (Valuation.pos_iff _).2 hxm10
    calc B'.valuation (x - 1) * B'.valuation u⁻¹
        < B'.valuation (x - 1) * (B'.valuation (x - 1))⁻¹ :=
          mul_lt_mul_of_pos_left hu4 hvx1
      _ = 1 := mul_inv_cancel₀ hvx1.ne'

-- An approximation at two incomparable nontrivial valuation subrings `B` and `B'`: for `x ≠ 0, 1`,
-- an element close to `x` at `B` and to `1` at `B'`.
private theorem exists_pow_approx (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] {B B' : ValuationSubring K'} (hB : B ≠ ⊤) (hB' : B' ≠ ⊤)
    {a b : K'} (haB : a ∈ B) (haB' : a ∉ B') (hbB : b ∉ B) (hbB' : b ∈ B')
    {x : K'} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    ∃ n : ℕ, (x + (a / b) ^ n) / (1 + (a / b) ^ n) / x - 1 ∈ B.nonunits ∧
      (x + (a / b) ^ n) / (1 + (a / b) ^ n) - 1 ∈ B'.nonunits := by
  have ha0 : a ≠ 0 := by rintro rfl; exact haB' (zero_mem _)
  have hb0 : b ≠ 0 := by rintro rfl; exact hbB (zero_mem _)
  have ht0 : a / b ≠ 0 := div_ne_zero ha0 hb0
  have hvt : B.valuation (a / b) < 1 := by
    have hva : B.valuation a ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 haB
    have hvb : 1 < B.valuation b := by
      rw [← not_le, ValuationSubring.valuation_le_one_iff]
      exact hbB
    rw [map_div₀, div_lt_one₀ (zero_lt_one.trans hvb)]
    exact hva.trans_lt hvb
  have hvt' : B'.valuation (a / b)⁻¹ < 1 := by
    have hvb : B'.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 hbB'
    have hva : 1 < B'.valuation a := by
      rw [← not_le, ValuationSubring.valuation_le_one_iff]
      exact haB'
    rw [inv_div, map_div₀, div_lt_one₀ (zero_lt_one.trans hva)]
    exact hvb.trans_lt hva
  have hx10 : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have hxm10 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  obtain ⟨n₁, hn₁⟩ := exists_valuation_pow_lt (K := K) F B hB ht0 hvt (div_ne_zero hx0 hx10)
  obtain ⟨n₂, hn₂⟩ := exists_valuation_pow_lt (K := K) F B' hB' (inv_ne_zero ht0) hvt'
    (inv_ne_zero hxm10)
  refine ⟨n₁ + n₂ + 1, approx_mem_nonunits hx0 hx1 (pow_ne_zero _ ht0) ?_ ?_ ?_ ?_⟩
  · rw [map_pow]
    exact pow_lt_one₀ zero_le hvt (by omega)
  · rw [map_pow]
    exact (pow_le_pow_of_le_one zero_le hvt.le (by omega)).trans_lt hn₁
  · rw [← inv_pow, map_pow]
    exact pow_lt_one₀ zero_le hvt' (by omega)
  · rw [← inv_pow, map_pow]
    exact (pow_le_pow_of_le_one zero_le hvt'.le (by omega)).trans_lt hn₂

omit [IsSepClosure K K'] in
-- If `s ^ (ℓ ^ k)` fixes an element, so does `s ^ (ℓ ^ (k + m))`.
private theorem pow_pow_add_apply_eq_self {ℓ : ℕ} {s : Gal(K'/K)} {z : K'} {k : ℕ}
    (hz : (s ^ (ℓ ^ k)) z = z) (m : ℕ) : (s ^ (ℓ ^ (k + m))) z = z := by
  rw [pow_add, pow_mul]
  exact (MulAction.stabilizer Gal(K'/K) z).pow_mem
    (show s ^ (ℓ ^ k) ∈ MulAction.stabilizer Gal(K'/K) z from hz) _

-- For an odd prime `ℓ` invertible in `K'`, an automorphism `s` with `s ^ ℓ = 1` that fixes a
-- primitive `ℓ`-th root of unity is trivial.
private theorem eq_one_of_pow_eq_one {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓK : (ℓ : K') ≠ 0) {ζ : K'} (hζ : IsPrimitiveRoot ζ ℓ) {s : Gal(K'/K)} (hsζ : s ζ = ζ)
    (hs : s ^ ℓ = 1) : s = 1 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : NeZero (ℓ : K') := ⟨hℓK⟩
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  by_contra hne
  obtain ⟨e, he⟩ : ∃ e, s e ≠ e := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hne (AlgEquiv.ext h)
  obtain ⟨α, hα0, ⟨η, hηℓ, hη1, hsα⟩, -⟩ :=
    exists_resolvent hℓ.one_lt hℓK hζ hsζ (by rw [hs]; rfl) he
  -- roots of unity of order `ℓ` are fixed by `s`
  have hfix : ∀ ω : K', ω ^ ℓ = 1 → s ω = ω := by
    intro ω hω
    obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hω
    rw [map_pow, hsζ]
  have hsη : s η = η := hfix η hηℓ
  have hsiα : ∀ i : ℕ, (s ^ i) α = η ^ i * α := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hsη, hsα, pow_succ]
      ring
  obtain ⟨β, hβ⟩ := IsSepClosed.exists_pow_nat_eq α ℓ
  set N : K' := ∏ i ∈ Finset.range ℓ, (s ^ i) β with hN
  have hsN : s N = N := by
    rw [hN, map_prod]
    have : ∀ i ∈ Finset.range ℓ, s ((s ^ i) β) = (s ^ (i + 1)) β := fun i _ => by
      rw [pow_succ', AlgEquiv.mul_apply]
    rw [Finset.prod_congr rfl this]
    have hβ0 : β ≠ 0 := by
      rintro rfl
      exact hα0 (by rw [← hβ, zero_pow hℓ.ne_zero])
    have key := (Finset.prod_range_succ' (fun i => (s ^ i) β) ℓ).symm.trans
      (Finset.prod_range_succ (fun i => (s ^ i) β) ℓ)
    simp only [pow_zero, hs, AlgEquiv.one_apply] at key
    exact mul_right_cancel₀ hβ0 key
  have hNℓ : N ^ ℓ = α ^ ℓ := by
    rw [hN, ← Finset.prod_pow]
    have : ∀ i ∈ Finset.range ℓ, ((s ^ i) β) ^ ℓ = η ^ i * α := fun i _ => by
      rw [← map_pow, hβ, hsiα]
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ i ∈ Finset.range ℓ, i = ℓ * ((ℓ - 1) / 2) := by
      obtain ⟨m, hm⟩ := hℓ.odd_of_ne_two hℓ2
      have h := Finset.sum_range_id_mul_two ℓ
      have h1 : (ℓ - 1) / 2 = m := by omega
      have h2 : ℓ - 1 = 2 * m := by omega
      rw [h1]
      rw [h2] at h
      have h3 : (∑ i ∈ Finset.range ℓ, i) * 2 = (ℓ * m) * 2 := by rw [h]; ring
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) h3
    rw [hsum, pow_mul, hηℓ, one_pow, one_mul]
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0, zero_pow hℓ.ne_zero] at hNℓ
    exact hα0 (pow_eq_zero_iff hℓ.ne_zero |>.mp hNℓ.symm)
  have hω : (α / N) ^ ℓ = 1 := by rw [div_pow, ← hNℓ, div_self (pow_ne_zero _ hN0)]
  have hsαN : s (α / N) = α / N := hfix _ hω
  rw [map_div₀, hsα, hsN, mul_div_assoc] at hsαN
  have hαN0 : α / N ≠ 0 := div_ne_zero hα0 hN0
  exact hη1 (by simpa [hαN0] using hsαN)

-- For an odd prime `ℓ` invertible in `K'`, a nontrivial automorphism `s` that fixes a primitive
-- `ℓ`-th root of unity has `s ^ (ℓ ^ k) ≠ 1` for every `k`.
theorem pow_pow_ne_one {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓK : (ℓ : K') ≠ 0) {ζ : K'}
    (hζ : IsPrimitiveRoot ζ ℓ) {s : Gal(K'/K)} (hsζ : s ζ = ζ) (hs : s ≠ 1) (k : ℕ) :
    s ^ (ℓ ^ k) ≠ 1 := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    intro h1
    apply ih
    refine eq_one_of_pow_eq_one hℓ hℓ2 hℓK hζ ((MulAction.stabilizer Gal(K'/K) ζ).pow_mem
      (show s ∈ MulAction.stabilizer Gal(K'/K) ζ from hsζ) _) ?_
    rw [← pow_mul, ← pow_succ]
    exact h1

private theorem exists_ge_pow_pow_apply_ne {ℓ : ℕ} {s : Gal(K'/K)} (hsl : IsProPowElement ℓ s)
    {y : K'} {k₀ : ℕ} (hy : (s ^ (ℓ ^ k₀)) y ≠ y) :
    ∃ j : ℕ, k₀ ≤ j ∧ (s ^ (ℓ ^ j)) y ≠ y ∧ (s ^ (ℓ ^ (j + 1))) y = y := by
  classical
  have hex : ∃ k, (s ^ (ℓ ^ k)) y = y := exists_pow_pow_apply_eq hsl y
  have hm : (s ^ (ℓ ^ Nat.find hex)) y = y := Nat.find_spec hex
  have hlt : k₀ < Nat.find hex := by
    by_contra hle
    push Not at hle
    apply hy
    have := pow_pow_add_apply_eq_self hm (k₀ - Nat.find hex)
    rwa [Nat.add_sub_cancel' hle] at this
  refine ⟨Nat.find hex - 1, by omega, Nat.find_min hex (by omega), ?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

-- Uniqueness. For an odd prime `ℓ` different from the characteristic of the global function field
-- `K`, a nontrivial pro-`ℓ` element lies in the decomposition group of at most one nontrivial
-- valuation subring of `K'`.
theorem eq_of_mem_decompositionSubgroup_of_isProPowElement (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓp : ℓ ≠ ringChar F) (B B' : ValuationSubring K') (hB : B ≠ ⊤) (hB' : B' ≠ ⊤)
    (s : Gal(K'/K)) (hs : s ≠ 1) (hsl : IsProPowElement ℓ s)
    (h : s ∈ B.decompositionSubgroup K) (h' : s ∈ B'.decompositionSubgroup K) : B = B' := by
  by_contra hne
  set p := ringChar F with hpdef
  have hp : p.Prime := CharP.char_is_prime F p
  have : CharP (RatFunc F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc F) K).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have hpℓ : ¬ p ∣ ℓ := fun hd => hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd).symm
  have hℓK : (ℓ : K') ≠ 0 := fun h0 => hpℓ ((CharP.cast_eq_zero_iff K' p ℓ).mp h0)
  have : NeZero (ℓ : K') := ⟨hℓK⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' ℓ
  have hsζ : s ζ = ζ := apply_eq_self_of_isProPowElement hℓ hsl hζ
  -- the two valuation subrings are incomparable
  obtain ⟨a, haB, haB'⟩ : ∃ a, a ∈ B ∧ a ∉ B' := by
    by_contra hall
    push Not at hall
    exact hne (eq_of_le_of_ne_top (K := K) F (B := B') (B' := B) hB' fun x hx => hall x hx)
  obtain ⟨b, hbB', hbB⟩ : ∃ b, b ∈ B' ∧ b ∉ B := by
    by_contra hall
    push Not at hall
    exact hne (eq_of_le_of_ne_top (K := K) F (B := B) (B' := B') hB fun x hx => hall x hx).symm
  -- a power `s₂` of `s` fixing `a` and `b`, with an eigenvector `α` for an eigenvalue `η ≠ 1`
  obtain ⟨k₁, hk₁⟩ := exists_pow_pow_apply_eq hsl a
  obtain ⟨k₂, hk₂⟩ := exists_pow_pow_apply_eq hsl b
  obtain ⟨y, hy⟩ : ∃ y, (s ^ (ℓ ^ (k₁ + k₂))) y ≠ y := by
    by_contra hall
    push Not at hall
    exact pow_pow_ne_one hℓ hℓ2 hℓK hζ hsζ hs (k₁ + k₂) (AlgEquiv.ext hall)
  obtain ⟨j, hjk, hj1, hj2⟩ := exists_ge_pow_pow_apply_ne hsl hy
  set s₂ := s ^ (ℓ ^ j) with hs₂def
  have hs₂a : s₂ a = a := by
    have := pow_pow_add_apply_eq_self hk₁ (j - k₁)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  have hs₂b : s₂ b = b := by
    have := pow_pow_add_apply_eq_self hk₂ (j - k₂)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  have hs₂ζ : s₂ ζ = ζ := (MulAction.stabilizer Gal(K'/K) ζ).pow_mem
    (show s ∈ MulAction.stabilizer Gal(K'/K) ζ from hsζ) _
  have hs₂B : s₂ ∈ B.decompositionSubgroup K := Subgroup.pow_mem _ h _
  have hs₂B' : s₂ ∈ B'.decompositionSubgroup K := Subgroup.pow_mem _ h' _
  have hs₂ℓ : (s₂ ^ ℓ) y = y := by
    rw [hs₂def, ← pow_mul, ← pow_succ]
    exact hj2
  obtain ⟨α, hα0, ⟨η, hηℓ, hη1, hs₂α⟩, -⟩ := exists_resolvent hℓ.one_lt hℓK hζ hs₂ζ hs₂ℓ hj1
  -- `x = α ^ ℓ` is fixed by `s₂` but has no `ℓ`-th root fixed by `s₂`
  have hsx : s₂ (α ^ ℓ) = α ^ ℓ := by rw [map_pow, hs₂α, mul_pow, hηℓ, one_mul]
  have hnot : ∀ β : K', β ^ ℓ = α ^ ℓ → s₂ β ≠ β := by
    intro β hβ hsβ
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [zero_pow hℓ.ne_zero] at hβ
      exact hα0 ((pow_eq_zero_iff hℓ.ne_zero).mp hβ.symm)
    have hω : (α / β) ^ ℓ = 1 := by rw [div_pow, hβ, div_self (pow_ne_zero _ hα0)]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hω
    have hfix : s₂ (α / β) = α / β := by rw [← hi, map_pow, hs₂ζ]
    rw [map_div₀, hs₂α, hsβ, mul_div_assoc] at hfix
    exact hη1 ((mul_eq_right₀ (div_ne_zero hα0 hβ0)).mp hfix)
  have hx0 : α ^ ℓ ≠ 0 := pow_ne_zero _ hα0
  have hx1 : α ^ ℓ ≠ 1 := fun h1 => hnot 1 (by rw [one_pow, h1]) (map_one _)
  -- approximation: `x` is an `ℓ`-th power after all
  obtain ⟨n, hn1, hn2⟩ := exists_pow_approx (K := K) F hB hB' haB haB' hbB hbB' hx0 hx1
  set z := (α ^ ℓ + (a / b) ^ n) / (1 + (a / b) ^ n) with hz
  have hsz : s₂ z = z := by
    rw [hz, map_div₀, map_add, map_add, hsx, map_one, map_pow, map_div₀, hs₂a, hs₂b]
  have hℓB : (ℓ : K') ∉ B.nonunits := natCast_not_mem_nonunits B hp hpℓ
  have hℓB' : (ℓ : K') ∉ B'.nonunits := natCast_not_mem_nonunits B' hp hpℓ
  obtain ⟨β₁, hβ₁, hsβ₁⟩ := exists_pow_eq_apply_eq_of_sub_one_mem_nonunits B hs₂B hℓ.ne_zero
    hℓB hζ (u := z / α ^ ℓ) (by rw [map_div₀, hsz, hsx]) hn1
  obtain ⟨β₂, hβ₂, hsβ₂⟩ := exists_pow_eq_apply_eq_of_sub_one_mem_nonunits B' hs₂B' hℓ.ne_zero
    hℓB' hζ hsz hn2
  have hβ₁0 : β₁ ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ.ne_zero] at hβ₁
    rw [← hβ₁, zero_sub, ValuationSubring.mem_nonunits_iff, Valuation.map_neg,
      Valuation.map_one] at hn1
    exact lt_irrefl _ hn1
  have hz0 : z ≠ 0 := by
    intro h0
    apply hβ₁0
    rw [h0, zero_div] at hβ₁
    exact (pow_eq_zero_iff hℓ.ne_zero).mp hβ₁
  refine hnot (β₂ / β₁) ?_ ?_
  · rw [div_pow, hβ₁, hβ₂, div_div_cancel₀ hz0]
  · rw [map_div₀, hsβ₁, hsβ₂]

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
