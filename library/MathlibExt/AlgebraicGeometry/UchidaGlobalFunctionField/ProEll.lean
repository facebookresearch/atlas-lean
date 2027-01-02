/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.InertiaCorrespondence
public import Mathlib.FieldTheory.KrullTopology

/-!
# Pro-`ℓ` elements of an absolute Galois group

Let `K'` be a separable closure of a field `K`, and call an element of `Gal(K'/K)` pro-`ℓ` when
every open subgroup contains one of its `ℓ ^ k`-th powers. For a pro-`ℓ` automorphism `s`, every
element of `K'` is fixed by some `s ^ (ℓ ^ k)`, and, for `ℓ` prime, `s` fixes the primitive `ℓ`-th
roots of unity. If `ℓ ≠ 0` is a unit of a valuation subring `B` of `K'` and `K'` contains a
primitive `ℓ`-th root of unity, an element of the decomposition group of `B` that fixes a principal
unit of `B` fixes one of its `ℓ`-th roots.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsSepClosure K K']

-- For a pro-`ℓ` automorphism `s`, some `s ^ (ℓ ^ k)` fixes a given element.
theorem exists_pow_pow_apply_eq {ℓ : ℕ} {s : Gal(K'/K)} (hs : IsProPowElement ℓ s) (y : K') :
    ∃ k : ℕ, (s ^ (ℓ ^ k)) y = y :=
  hs (MulAction.stabilizer Gal(K'/K) y) (stabilizer_isOpen_of_isIntegral y)

omit [IsSepClosure K K'] in
private theorem pow_apply_of_apply_eq_pow {s : Gal(K'/K)} {ζ : K'} {i : ℕ} (hi : s ζ = ζ ^ i)
    (n : ℕ) :
    (s ^ n) ζ = ζ ^ (i ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hi, ← pow_mul, ← pow_succ']

-- For a prime `ℓ`, a pro-`ℓ` automorphism fixes the primitive `ℓ`-th roots of unity.
theorem apply_eq_self_of_isProPowElement {ℓ : ℕ} (hℓ : ℓ.Prime) {s : Gal(K'/K)}
    (hs : IsProPowElement ℓ s) {ζ : K'} (hζ : IsPrimitiveRoot ζ ℓ) : s ζ = ζ := by
  have := Fact.mk hℓ
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨k, hk⟩ := exists_pow_pow_apply_eq hs ζ
  have hsz : (s ζ) ^ ℓ = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hsz
  have h1 : ζ ^ (i ^ ℓ ^ k) = ζ ^ 1 := by
    rw [← pow_apply_of_apply_eq_pow hi.symm, hk, pow_one]
  have h2 : i ^ ℓ ^ k ≡ i [MOD ℓ] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact ZMod.pow_card_pow _
  have h3 : ζ ^ (i ^ ℓ ^ k) = ζ ^ i := by
    rw [← pow_mod_orderOf ζ (i ^ ℓ ^ k), ← pow_mod_orderOf ζ i, ← hζ.eq_orderOf]
    exact congrArg (ζ ^ ·) h2
  rw [← hi, ← h3, h1, pow_one]

omit [IsSepClosure K K'] in
-- Elements of the decomposition group of `B` preserve the maximal ideal of `B`.
theorem apply_mem_nonunits_iff (B : ValuationSubring K') {s : Gal(K'/K)}
    (hsB : s ∈ B.decompositionSubgroup K) (y : K') : s y ∈ B.nonunits ↔ y ∈ B.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀,
    map_eq_zero]
  exact or_congr_right (not_congr
    ((B.subMulAction K).smul_mem_iff' (⟨s, hsB⟩ : B.decompositionSubgroup K)))

omit [IsSepClosure K K'] in
private theorem residue_eq_one_of_sub_one_mem_nonunits (B : ValuationSubring K') (x : B)
    (hx : (x : K') - 1 ∈ B.nonunits) : IsLocalRing.residue B x = 1 := by
  rw [← sub_eq_zero, ← map_one (IsLocalRing.residue B), ← map_sub,
    IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  simpa using (ValuationSubring.mem_nonunits_iff _).1 hx

omit [IsSepClosure K K'] in
private theorem sub_one_mem_nonunits_of_residue_eq_one (B : ValuationSubring K') (x : B)
    (hx : IsLocalRing.residue B x = 1) : (x : K') - 1 ∈ B.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff]
  have h : x - 1 ∈ IsLocalRing.maximalIdeal B := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hx, map_one, sub_self]
  rw [ValuationSubring.valuation_lt_one_iff] at h
  simpa using h

-- For `ℓ ≠ 0` a unit of `B` and a primitive `ℓ`-th root of unity in `K'`, an element `s` of the
-- decomposition group of `B` fixes an `ℓ`-th root of every principal unit of `B` that it fixes.
theorem exists_pow_eq_apply_eq_of_sub_one_mem_nonunits (B : ValuationSubring K')
    {s : Gal(K'/K)} (hsB : s ∈ B.decompositionSubgroup K) {ℓ : ℕ} (hℓ0 : ℓ ≠ 0)
    (hℓB : (ℓ : K') ∉ B.nonunits) {ζ : K'} (hζ : IsPrimitiveRoot ζ ℓ)
    {u : K'} (hsu : s u = u) (hu : u - 1 ∈ B.nonunits) :
    ∃ β : K', β ^ ℓ = u ∧ s β = β := by
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have : NeZero ℓ := ⟨hℓ0⟩
  have hℓK : (ℓ : K') ≠ 0 := fun h =>
    hℓB (by rw [h]; exact (ValuationSubring.mem_nonunits_iff _).2 (by simp))
  have : NeZero (ℓ : K') := ⟨hℓK⟩
  obtain ⟨β₀, hβ₀⟩ := IsSepClosed.exists_pow_nat_eq u ℓ
  have hvu : B.valuation u = 1 := by
    have h := Valuation.map_one_add_of_lt B.valuation
      ((ValuationSubring.mem_nonunits_iff _).1 hu)
    rwa [add_sub_cancel] at h
  have hvβ : B.valuation β₀ = 1 := by
    have h : B.valuation β₀ ^ ℓ = 1 := by rw [← map_pow, hβ₀, hvu]
    rcases lt_trichotomy (B.valuation β₀) 1 with h1 | h1 | h1
    · exact absurd h (pow_lt_one₀ zero_le h1 hℓ0).ne
    · exact h1
    · exact absurd h (one_lt_pow₀ h1 hℓ0).ne'
  have hβB : β₀ ∈ B := (ValuationSubring.valuation_le_one_iff _ _).1 hvβ.le
  have hζB : ζ ∈ B := mem_valuationSubring_of_pow_eq_one B hℓ0 hζ.pow_eq_one
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hℓ0
  set r := IsLocalRing.residue B
  set ζB : B := ⟨ζ, hζB⟩
  set βB : B := ⟨β₀, hβB⟩
  have hζBℓ : ζB ^ ℓ = 1 := Subtype.ext (by simp [ζB, hζ.pow_eq_one])
  have hprim : IsPrimitiveRoot (r ζB) ℓ := by
    refine IsPrimitiveRoot.mk_of_lt _ (Nat.pos_of_ne_zero hℓ0) ?_ ?_
    · rw [← map_pow, hζBℓ, map_one]
    · intro l hl0 hlℓ hl
      have h1 : (ζB ^ l) = 1 := by
        refine eq_of_pow_eq_one_of_residue_eq hℓ0 hℓB ?_ (one_pow _) (by rw [map_pow, hl, map_one])
        rw [← pow_mul, mul_comm, pow_mul, hζBℓ, one_pow]
      have h2 : ζ ^ l = 1 := by simpa [ζB] using congrArg Subtype.val h1
      exact absurd (Nat.le_of_dvd hl0 (hζ.dvd_of_pow_eq_one l h2)) (not_le.2 hlℓ)
  have huB : u ∈ B := (ValuationSubring.valuation_le_one_iff _ _).1 hvu.le
  have hrβ : (r βB) ^ ℓ = 1 := by
    rw [← map_pow]
    have : βB ^ ℓ - 1 ∈ IsLocalRing.maximalIdeal B := by
      rw [ValuationSubring.valuation_lt_one_iff]
      have : ((βB ^ ℓ - 1 : B) : K') = u - 1 := by simp [βB, hβ₀]
      rw [this]
      exact (ValuationSubring.mem_nonunits_iff _).1 hu
    rw [← sub_eq_zero, ← map_one r, ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).2 this
  obtain ⟨j, -, hj⟩ := hprim.eq_pow_of_pow_eq_one hrβ
  set γ : K' := β₀ / ζ ^ j
  have hγℓ : γ ^ ℓ = u := by
    rw [div_pow, hβ₀, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, div_one]
  have hvγ : B.valuation γ = 1 := by
    rw [map_div₀, map_pow, hvβ]
    have : B.valuation ζ = 1 := by
      have h : B.valuation ζ ^ ℓ = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
      rcases lt_trichotomy (B.valuation ζ) 1 with h1 | h1 | h1
      · exact absurd h (pow_lt_one₀ zero_le h1 hℓ0).ne
      · exact h1
      · exact absurd h (one_lt_pow₀ h1 hℓ0).ne'
    rw [this, one_pow, div_one]
  have hγB : γ ∈ B := (ValuationSubring.valuation_le_one_iff _ _).1 hvγ.le
  set γB : B := ⟨γ, hγB⟩
  have hrγ : r γB = 1 := by
    have h1 : βB = γB * ζB ^ j :=
      Subtype.ext (by simp [βB, γB, ζB, γ, div_mul_cancel₀ _ (pow_ne_zero j hζ0)])
    have h2 : r γB * (r ζB) ^ j = 1 * (r ζB) ^ j := by
      rw [one_mul, ← map_pow, ← map_mul, ← h1, map_pow]
      exact hj.symm
    exact mul_right_cancel₀ (pow_ne_zero j (hprim.ne_zero hℓ0)) h2
  have hγ1 : γ - 1 ∈ B.nonunits := sub_one_mem_nonunits_of_residue_eq_one B γB hrγ
  have hsγ1 : s γ - 1 ∈ B.nonunits := by
    rw [← apply_mem_nonunits_iff B hsB] at hγ1
    simpa using hγ1
  -- `s γ = ω γ` with `ω ^ ℓ = 1`
  have hγ0 : γ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hℓ0] at hγℓ
    rw [← hγℓ] at hvu
    simp at hvu
  set ω : K' := s γ / γ
  have hωℓ : ω ^ ℓ = 1 := by
    rw [div_pow, ← map_pow, hγℓ, hsu, ← hγℓ, div_self (pow_ne_zero _ hγ0)]
  have hω : ω = 1 := by
    have hωB : ω ∈ B := mem_valuationSubring_of_pow_eq_one B hℓ0 hωℓ
    have hsγB : s γ ∈ B := (B.subMulAction K).smul_mem ⟨s, hsB⟩ hγB
    set ωB : B := ⟨ω, hωB⟩
    set sγB : B := ⟨s γ, hsγB⟩
    have h1 : sγB = ωB * γB := Subtype.ext (by simp [ωB, sγB, γB, ω, div_mul_cancel₀ _ hγ0])
    have h2 : r sγB = 1 := residue_eq_one_of_sub_one_mem_nonunits B sγB hsγ1
    have h3 : r ωB = r 1 := by
      rw [map_one]
      have := congrArg r h1
      rwa [map_mul, h2, hrγ, mul_one, eq_comm] at this
    have h4 : ωB ^ ℓ = 1 := Subtype.ext (by simp [ωB, hωℓ])
    have := eq_of_pow_eq_one_of_residue_eq hℓ0 hℓB h4 (one_pow _) h3
    simpa [ωB] using congrArg Subtype.val this
  refine ⟨γ, hγℓ, ?_⟩
  have : s γ = ω * γ := by rw [div_mul_cancel₀ _ hγ0]
  rw [this, hω, one_mul]

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
