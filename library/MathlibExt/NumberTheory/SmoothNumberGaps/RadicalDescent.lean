/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothNumberGaps.RelativeRadicalSplitting
import Mathlib.GroupTheory.GroupAction.FixedPoints
import MathlibExt.FieldTheory.Galois.PrimeDegree

/-!
# Preserving power obstructions in a tower

For each candidate difference `d` we rule out powers among all its multiples
`d * b` with `b` coprime to `d`. This stronger condition persists when we adjoin
a root of a number coprime to `d`. For the other exponents we descend by norms.
-/

namespace MathlibExt.NumberTheory.SmoothNumberGaps

/-- In the field `K`, no natural multiple `d * b` with `b` coprime to `d`
is an `n`th power. -/
@[expose] public def NoPowerMultiple (K : Type) [Field K] (d n : ℕ) : Prop :=
  ∀ b : ℕ, d.Coprime b → ∀ y : K, y ^ n ≠ ((d * b : ℕ) : K)

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {n d q : ℕ}

/-- Suppose no natural multiple `d * b` with `b` coprime to `d` is an `n`th
power in the field `K`. This persists in a finite field extension `L/K` of
degree coprime to `n`, by the norm and `pow_mem_range_pow_of_coprime`. -/
public theorem NoPowerMultiple.of_coprime_finrank (h : (Module.finrank K L).Coprime n)
    (hd : NoPowerMultiple K d n) : NoPowerMultiple L d n := by
  intro b hb y hy
  have he : Algebra.norm K y ^ n = ((d * b : ℕ) : K) ^ Module.finrank K L := by
    rw [← map_pow, hy, ← Algebra.norm_algebraMap, map_natCast (algebraMap K L)]
  obtain ⟨c, hc⟩ := (pow_mem_range_pow_of_coprime h ((d * b : ℕ) : K)).mp ⟨_, he⟩
  exact hd b hb c hc

/-- In prime degree a nonidentity automorphism generates the Galois group by
`AlgEquiv.isGalois_and_orderOf_eq_finrank_of_finrank_prime_of_ne_one`. Thus a
fixed element descends by `IsGalois.mem_range_algebraMap_iff_fixed`. -/
private theorem descend_fixed (hn : n.Prime)
    (hf : Module.finrank K L = n) {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1)
    {x : L} (hx : σ x = x) : ∃ c : K, algebraMap K L c = x := by
  obtain ⟨hG, _, hg⟩ := AlgEquiv.isGalois_and_orderOf_eq_finrank_of_finrank_prime_of_ne_one
    K L (hf.symm ▸ hn) σ hσ
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x).mpr
  intro τ
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (show τ ∈ Subgroup.zpowers σ by rw [hg]; trivial)
  exact MulAction.mem_fixedBy_zpow (g := σ) (a := x) hx i

private theorem descend_rotation (hn : n.Prime)
    (hf : Module.finrank K L = n) {z : K} (hz : IsPrimitiveRoot z n)
    {x : L} (hx : x ^ n = (q : L)) (hx0 : x ≠ 0)
    {σ : L ≃ₐ[K] L} (hσ : σ x = algebraMap K L z * x)
    (hq : d.Coprime q) (hd : NoPowerMultiple K d n) : NoPowerMultiple L d n := by
  have : NeZero n := ⟨hn.ne_zero⟩
  have hne : σ ≠ 1 := by
    intro e
    have h : algebraMap K L z * x = 1 * x := by rw [← hσ, e, one_mul]; rfl
    exact hz.ne_one hn.one_lt ((algebraMap K L).injective
      ((mul_right_cancel₀ hx0 h).trans (map_one _).symm))
  intro b hb y hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne_zero] at hy
    have he := (algebraMap K L).injective (show algebraMap K L ((0 : K) ^ n) =
        algebraMap K L ((d * b : ℕ) : K) by rw [zero_pow hn.ne_zero, map_zero, map_natCast, hy])
    exact hd b hb _ he
  have hr : (σ y / y) ^ n = 1 := by
    rw [div_pow, ← map_pow, hy, map_natCast, ← hy, div_self (pow_ne_zero n hy0)]
  obtain ⟨i, hi, he⟩ := (hz.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hr
  have hfix : σ (y / x ^ i) = y / x ^ i := by
    rw [map_div₀, map_pow, ((eq_div_iff hy0).mp he).symm, hσ, mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero _ ((map_ne_zero (algebraMap K L)).mpr
      (hz.ne_zero hn.ne_zero)))
  obtain ⟨c, hc⟩ := descend_fixed hn hf hne hfix
  have hclear : y / x ^ i * x ^ n = y * x ^ (n - i) := by
    conv_lhs => rhs; rw [← Nat.add_sub_of_le hi.le, pow_add]
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hx0)]
  apply hd (b * q ^ (n - i)) (hb.mul_right (hq.pow_right _)) (c * q)
  apply (algebraMap K L).injective
  rw [map_pow, map_mul, hc, map_natCast, ← hx, hclear, mul_pow, pow_right_comm x,
    hy, hx, map_natCast, ← Nat.mul_assoc, Nat.cast_mul (d * b), Nat.cast_pow]

/-- Given a family of natural numbers `d i` and distinct prime exponents `n i`,
suppose a number field `K` contains primitive roots of those orders and satisfies
`NoPowerMultiple` for every pair. For an index `i` and a natural `q` coprime to
`d i`, there is a number field extension with an `n i`th root of `q` where
all the obstructions still hold. -/
public theorem adjoin_test_root [NumberField K] {ι : Type} {d n : ι → ℕ}
    (hn : ∀ i, (n i).Prime) (hinj : Function.Injective n)
    (hz : ∀ i, ∃ z : K, IsPrimitiveRoot z (n i)) (hd : ∀ i, NoPowerMultiple K (d i) (n i))
    (i : ι) (hq : (d i).Coprime q) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      (∃ x : L, x ^ n i = (q : L)) ∧ ∀ j, NoPowerMultiple L (d j) (n j) := by
  by_cases h : ∃ x : K, x ^ n i = (q : K)
  · exact ⟨K, inferInstance, inferInstance, inferInstance, h, hd⟩
  push Not at h
  obtain ⟨z, hz⟩ := hz i
  obtain ⟨E, _, _, _, _, hf, x, σ, hx, hσ⟩ := exists_radical_extension (hn i) hz h
  refine ⟨E, inferInstance, inferInstance, inferInstance, ⟨x, hx⟩, fun j => ?_⟩
  by_cases hij : i = j
  · subst j
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply h 0
      rw [zero_pow (hn i).ne_zero] at hx ⊢
      exact_mod_cast hx
    exact descend_rotation (hn i) hf hz hx hx0 hσ hq (hd i)
  · apply NoPowerMultiple.of_coprime_finrank _ (hd j)
    rw [hf]
    exact (Nat.coprime_primes (hn i) (hn j)).mpr (hinj.ne hij)

end MathlibExt.NumberTheory.SmoothNumberGaps
