/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Automorphisms of a separable closure commuting with the Galois group

Let `K'` be a separable closure of a field `K` and let `τ` be a ring automorphism of `K'` that maps
`K` to itself and commutes with every element of `Gal(K'/K)`. For every `n` invertible in `K` there
is a natural number `c` such that the restriction `α` of `τ` to `K` satisfies
`α x ∈ x ^ c * (Kˣ) ^ n` for every nonzero `x : K`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsSepClosure K K']

-- For `n` invertible in `K`: the restriction `α` to `K` of a ring automorphism of `K'` commuting
-- with `Gal(K'/K)` acts on the classes modulo `n`-th powers as one power map.
theorem exists_pow_mul_pow_of_commute (τ : K' ≃+* K')
    (hcomm : ∀ (g : Gal(K'/K)) (y : K'), τ (g y) = g (τ y))
    (α : K →+* K) (hα : ∀ x : K, τ (algebraMap K K' x) = algebraMap K K' (α x))
    (n : ℕ) [NeZero (n : K)] :
    ∃ c : ℕ, ∀ x : K, x ≠ 0 → ∃ w : K, α x = x ^ c * w ^ n := by
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have hinj : Function.Injective (algebraMap K K') := (algebraMap K K').injective
  have : NeZero (n : K') := ⟨fun h => NeZero.ne (n : K) (hinj (by simpa using h))⟩
  have : NeZero n := NeZero.of_neZero_natCast K'
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' n
  have hτζ : (τ ζ) ^ n = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨c, -, hc⟩ := hζ.eq_pow_of_pow_eq_one hτζ
  -- `τ` acts on every `n`-th root of unity as the `c`-th power.
  have hτμ : ∀ η : K', η ^ n = 1 → τ η = η ^ c := by
    intro η hη
    obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη
    rw [map_pow, ← hc, ← pow_mul, ← pow_mul, mul_comm]
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K K' x) n
  have hx' : algebraMap K K' x ≠ 0 := (map_ne_zero _).mpr hx
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hx' (by rw [← hy, zero_pow (NeZero.ne n)])
  set w' : K' := τ y * (y ^ c)⁻¹ with hw'
  -- `w'` is fixed by the whole Galois group.
  have hfix : ∀ g : Gal(K'/K), g w' = w' := by
    intro g
    set η : K' := g y / y with hη
    have hgy : g y = η * y := by rw [hη, div_mul_cancel₀ _ hy0]
    have hηn : η ^ n = 1 := by
      rw [hη, div_pow, ← map_pow, hy, AlgEquiv.commutes, div_self hx']
    have hη0 : η ≠ 0 := by
      rintro h
      rw [h, zero_pow (NeZero.ne n)] at hηn
      exact zero_ne_one hηn
    rw [hw', map_mul, map_inv₀, map_pow, ← hcomm, hgy, map_mul, hτμ η hηn, mul_pow]
    field_simp
  obtain ⟨w, hw⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed w').mpr hfix
  refine ⟨w, hinj ?_⟩
  have hτy : algebraMap K K' (α x) = (τ y) ^ n := by rw [← hα, ← hy, map_pow]
  rw [hτy, map_mul, map_pow, map_pow, hw, ← hy, hw', mul_pow, ← pow_mul, inv_pow, ← pow_mul,
    mul_comm c n]
  field_simp

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
