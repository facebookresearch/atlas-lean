/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.IsCurveOver
public import MathlibExt.AlgebraicGeometry.Curve.PlacesOverDVR
public import Mathlib.FieldTheory.Finite.Basic
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.PlacesOfClosure

/-!
# Automorphisms of a curve function field acting on power classes like a power map

Let `L` be the function field of a curve over a finite field `k` with at least one place, and let
`α` be a ring automorphism of `L`. Suppose that for every `n` invertible in `L` there is a natural
number `c` with `α x ∈ x ^ c * (Lˣ) ^ n` for every nonzero `x`. Then `α` is the identity.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

private theorem ord_pow' (v : Place k L) (f : L) (n : ℕ) : v.ord (f ^ n) = n * v.ord f := by
  rw [← zpow_natCast, v.ord_zpow]

private theorem exists_lt_natCast_ne_zero (p : ℕ) [CharP L p] (hp : p.Prime) (B : ℕ) :
    ∃ q : ℕ, B < q ∧ (q : L) ≠ 0 := by
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (B + p + 1)
  refine ⟨q, by omega, fun h => ?_⟩
  rw [CharP.cast_eq_zero_iff L p] at h
  have := (Nat.prime_dvd_prime_iff_eq hp hqp).mp h
  omega

private theorem eq_zero_of_forall_dvd (p : ℕ) [CharP L p] (hp : p.Prime) {d : ℤ}
    (h : ∀ n : ℕ, (n : L) ≠ 0 → (n : ℤ) ∣ d) : d = 0 := by
  obtain ⟨q, hq, hq0⟩ := exists_lt_natCast_ne_zero (L := L) p hp d.natAbs
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h q hq0) (by simpa using hq)

-- Let `L` be the function field, with at least one place, of a curve over a finite field. A ring
-- automorphism of `L` that acts on the classes modulo `n`-th powers as a power map, for every `n`
-- invertible in `L`, is the identity.
theorem ringEquiv_eq_refl_of_forall_exists_pow [Finite k] [IsCurveOver k L]
    [Nonempty (Place k L)] (α : L ≃+* L)
    (h : ∀ n : ℕ, (n : L) ≠ 0 → ∃ c : ℕ, ∀ x : L, x ≠ 0 → ∃ w : L, α x = x ^ c * w ^ n) :
    α = RingEquiv.refl L := by
  set p := ringChar k with hpdef
  have hp : p.Prime := CharP.char_is_prime k p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨v₀⟩ := ‹Nonempty (Place k L)›
  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible v₀.toValuationSubring
  set π : L := (π₀ : L) with hπdef
  have hπ : v₀.ord π = 1 := v₀.ord_coe_irreducible hπ₀
  have hπ0 : π ≠ 0 := by
    simpa [hπdef, ne_eq, ZeroMemClass.coe_eq_zero] using hπ₀.ne_zero
  -- For nonzero `x` and invertible `n`, the chosen power `c` gives `ord (α x) ≡ c * ord x` mod `n`.
  have key : ∀ n : ℕ, (n : L) ≠ 0 → ∀ c : ℕ,
      (∀ x : L, x ≠ 0 → ∃ w : L, α x = x ^ c * w ^ n) →
      ∀ x : L, x ≠ 0 → (n : ℤ) ∣ v₀.ord (α x) - c * v₀.ord x := by
    intro n hn c hc x hx
    obtain ⟨w, hw⟩ := hc x hx
    have hw0 : w ≠ 0 := by
      rintro rfl
      have hn' : n ≠ 0 := by rintro rfl; exact hn (by simp)
      rw [zero_pow hn', mul_zero, map_eq_zero_iff _ α.injective] at hw
      exact hx hw
    refine ⟨v₀.ord w, ?_⟩
    rw [hw, v₀.ord_mul (pow_ne_zero _ hx) (pow_ne_zero _ hw0), ord_pow', ord_pow']
    ring
  set e := v₀.ord (α π) with hedef
  have hcong : ∀ n : ℕ, (n : L) ≠ 0 → ∀ c : ℕ,
      (∀ x : L, x ≠ 0 → ∃ w : L, α x = x ^ c * w ^ n) → (n : ℤ) ∣ e - c := by
    intro n hn c hc
    simpa [hπ] using key n hn c hc π hπ0
  have hlin : ∀ x : L, x ≠ 0 → v₀.ord (α x) = e * v₀.ord x := by
    intro x hx
    have := eq_zero_of_forall_dvd (L := L) p hp (d := v₀.ord (α x) - e * v₀.ord x) ?_
    · omega
    intro n hn
    obtain ⟨c, hc⟩ := h n hn
    have h1 := key n hn c hc x hx
    have h2 := hcong n hn c hc
    have : v₀.ord (α x) - e * v₀.ord x =
        (v₀.ord (α x) - c * v₀.ord x) - (e - c) * v₀.ord x := by ring
    rw [this]
    exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)
  have he : e = 1 := by
    have hy : α.symm π ≠ 0 := by simpa using hπ0
    have h1 := hlin (α.symm π) hy
    rw [RingEquiv.apply_symm_apply, hπ] at h1
    have hunit : e = 1 ∨ e = -1 := Int.eq_one_or_neg_one_of_mul_eq_one h1.symm
    rcases hunit with h' | h'
    · exact h'
    exfalso
    -- `ord (π - 1) = 0`, so `ord (α (π - 1)) = 0`, while `ord (α π) = -1`.
    have hπ1 : π - 1 ≠ 0 := by
      intro h0
      have : π = 1 := sub_eq_zero.mp h0
      rw [this, v₀.ord_one] at hπ
      exact zero_ne_one hπ
    have hord1 : v₀.ord (π - 1) = 0 := by
      have hge := min_ord_le_ord_add v₀ hπ0 (neg_ne_zero.mpr one_ne_zero)
        (by simpa [sub_eq_add_neg] using hπ1)
      have hneg : v₀.ord (-1 : L) = 0 := by rw [Place.ord_neg, v₀.ord_one]
      rw [← sub_eq_add_neg, hπ, hneg] at hge
      have h1π : 1 - π ≠ 0 := by
        intro h0; exact hπ1 (by rw [← neg_sub, h0, neg_zero])
      have hge' := min_ord_le_ord_add v₀ h1π hπ0 (by simp)
      rw [sub_add_cancel, v₀.ord_one, hπ, ← neg_sub, Place.ord_neg] at hge'
      omega
    have hα1 := hlin (π - 1) hπ1
    rw [hord1, mul_zero] at hα1
    have hA : α (π - 1) ≠ 0 := by rw [Ne, map_eq_zero_iff _ α.injective]; exact hπ1
    have hB : α 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
    have hAB : α (π - 1) + α 1 ≠ 0 := by
      rw [← map_add, sub_add_cancel, Ne, map_eq_zero_iff _ α.injective]; exact hπ0
    have hsum := min_ord_le_ord_add v₀ hA hB hAB
    rw [← map_add, sub_add_cancel, hα1, map_one, v₀.ord_one, ← hedef, h'] at hsum
    simp at hsum
  -- Hence, for nonzero `x`, `α x / x` is an `n`-th power for every `n` invertible in `L`.
  have hpow : ∀ x : L, x ≠ 0 → ∀ n : ℕ, (n : L) ≠ 0 → ∃ u : L, α x = x * u ^ n := by
    intro x hx n hn
    obtain ⟨c, hc⟩ := h n hn
    obtain ⟨m, hm⟩ := hcong n hn c hc
    obtain ⟨w, hw⟩ := hc x hx
    refine ⟨x ^ (-m) * w, ?_⟩
    rw [hw, mul_pow, ← mul_assoc]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast (x ^ (-m)), ← zpow_mul, ← zpow_one_add₀ hx]
    congr 1
    rw [he] at hm
    linarith
  by_contra hne
  obtain ⟨x, hxne⟩ : ∃ x : L, α x ≠ x := by
    by_contra hall
    push Not at hall
    exact hne (RingEquiv.ext hall)
  have hx : x ≠ 0 := by rintro rfl; exact hxne (map_zero α)
  have hαx : α x ≠ 0 := by rw [Ne, map_eq_zero_iff _ α.injective]; exact hx
  set z := α x / x with hzdef
  have hz : ∀ n : ℕ, (n : L) ≠ 0 → ∃ u : L, z = u ^ n := by
    intro n hn
    obtain ⟨u, hu⟩ := hpow x hx n hn
    exact ⟨u, by rw [hzdef, hu, mul_div_cancel_left₀ _ hx]⟩
  have hz0 : z ≠ 0 := div_ne_zero hαx hx
  have hz1 : z - 1 ≠ 0 := by
    intro h0
    apply hxne
    have h1 : z = 1 := sub_eq_zero.mp h0
    rwa [hzdef, div_eq_one_iff_eq hx] at h1
  have hplace : ∀ v : Place k L, 0 < v.ord (z - 1) := by
    intro v
    have hordz : v.ord z = 0 := by
      apply eq_zero_of_forall_dvd (L := L) p hp
      intro n hn
      obtain ⟨u, hu⟩ := hz n hn
      exact ⟨v.ord u, by rw [hu, ord_pow']⟩
    have : Module.Finite k (IsLocalRing.ResidueField v.toValuationSubring) :=
      IsCurveOver.finiteResidueField v
    have : Finite (IsLocalRing.ResidueField v.toValuationSubring) := Module.finite_of_finite k
    let := Fintype.ofFinite (IsLocalRing.ResidueField v.toValuationSubring)
    set q := Fintype.card (IsLocalRing.ResidueField v.toValuationSubring) with hqdef
    have : CharP (IsLocalRing.ResidueField v.toValuationSubring) p :=
      charP_of_injective_algebraMap
        (algebraMap k (IsLocalRing.ResidueField v.toValuationSubring)).injective p
    have hpq : p ∣ q :=
      (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField v.toValuationSubring) p q).mp
        (FiniteField.cast_card_eq_zero _)
    have hq1 : 1 < q := Fintype.one_lt_card
    have hqL : ((q - 1 : ℕ) : L) ≠ 0 := by
      rw [Nat.cast_sub hq1.le, (CharP.cast_eq_zero_iff L p q).mpr hpq, Nat.cast_one, zero_sub]
      exact neg_ne_zero.mpr one_ne_zero
    obtain ⟨u, hu⟩ := hz (q - 1) hqL
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hu
      exact hz0 hu
    have hordu : v.ord u = 0 := by
      have h2 := hordz
      rw [hu, ord_pow'] at h2
      have hq0 : ((q - 1 : ℕ) : ℤ) ≠ 0 := by omega
      exact (mul_eq_zero.mp h2).resolve_left hq0
    have humem : u ∈ v.toValuationSubring := v.mem_of_ord_nonneg hu0 (by omega)
    have hzmem : z ∈ v.toValuationSubring := v.mem_of_ord_nonneg hz0 (by omega)
    have hres_u : IsLocalRing.residue _ (⟨u, humem⟩ : v.toValuationSubring) ≠ 0 := by
      rw [Ne, IsLocalRing.residue_eq_zero_iff, Place.mem_maximalIdeal_iff_ord_pos v hu0 humem]
      omega
    have hres_z : IsLocalRing.residue _ (⟨z, hzmem⟩ : v.toValuationSubring) = 1 := by
      have hzu : (⟨z, hzmem⟩ : v.toValuationSubring) = ⟨u, humem⟩ ^ (q - 1) :=
        Subtype.ext (by simp [hu])
      rw [hzu, map_pow, FiniteField.pow_card_sub_one_eq_one _ hres_u]
    have hmem1 : z - 1 ∈ v.toValuationSubring := sub_mem hzmem (one_mem _)
    have hmax : (⟨z - 1, hmem1⟩ : v.toValuationSubring) ∈
        IsLocalRing.maximalIdeal v.toValuationSubring := by
      rw [← IsLocalRing.residue_eq_zero_iff]
      have hsub : (⟨z - 1, hmem1⟩ : v.toValuationSubring) = ⟨z, hzmem⟩ - 1 := rfl
      rw [hsub, map_sub, hres_z, map_one, sub_self]
    exact (Place.mem_maximalIdeal_iff_ord_pos v hz1 hmem1).mp hmax
  obtain ⟨D, hD, hdeg⟩ := IsCurveOver.exists_divisor (K := k) (z - 1) hz1
  have hpos : 0 < Divisor.degree D := by
    rw [Divisor.degree, Finsupp.liftAddHom_apply, Finsupp.sum]
    apply Finset.sum_pos
    · intro v _
      have h1 := hplace v
      have h2 : (1 : ℤ) ≤ v.deg := by exact_mod_cast IsCurveOver.one_le_deg v
      rw [AddMonoidHom.mulRight_apply, hD v]
      positivity
    · exact ⟨v₀, by rw [Finsupp.mem_support_iff, hD v₀]; exact (hplace v₀).ne'⟩
  omega

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
