/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.CharP.Subring
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Valuation.Quotient
public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# The valuation ring at the support of a valuation on a perfect ring

Let `v` be a valuation on a perfect ring `R` of prime characteristic `p`, and let `R₀` be a subring
of `R` on which `v` takes values at most one. Then `R₀` maps to the valuation ring of `v` in the
fraction field of `R / supp v`, and this valuation ring is a perfect ring of characteristic `p`
(`Valuation.exists_perfect_valuationRing`).
-/

@[expose] public section

open scoped nonZeroDivisors

universe u

/-- Let `v` be a valuation on a perfect ring `R` of prime characteristic `p` and let `R₀` be a
subring of `R` on which `v` takes values at most one. Suppose that `R₀` contains all multiples of
some element `t` with `v t ≠ 0`. Then there is a ring homomorphism `ρ` from `R₀` to a perfect
valuation ring of characteristic `p` such that `ρ a` divides `ρ b` if and only if `v b ≤ v a`, and
such that every non-zero element of the valuation ring divides some `ρ b` with `v b ≠ 0`. -/
theorem Valuation.exists_perfect_valuationRing {R : Type u} [CommRing R] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) {p : ℕ} [hp : Fact p.Prime]
    [CharP R p] [PerfectRing R p] (R₀ : Subring R) (hR₀ : ∀ a ∈ R₀, v a ≤ 1) {t : R}
    (ht : v t ≠ 0) (htR : ∀ a, t * a ∈ R₀) :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (_ : CharP V p)
      (_ : PerfectRing V p) (ρ : R₀ →+* V), (∀ a b : R₀, ρ a ∣ ρ b ↔ v b ≤ v a) ∧
        ∀ c : V, c ≠ 0 → ∃ b : R₀, v b ≠ 0 ∧ c ∣ ρ b := by
  -- the valuation on the fraction field of `R / supp v`
  let v₁ : Valuation (R ⧸ v.supp) Γ₀ := v.onQuot le_rfl
  have hv₁ : (R ⧸ v.supp)⁰ ≤ v₁.supp.primeCompl := by
    intro a ha h
    have h0 : a ∈ (0 : Ideal (R ⧸ v.supp)) := by rw [← v.supp_quot_supp]; exact h
    exact nonZeroDivisors.ne_zero ha h0
  let K := FractionRing (R ⧸ v.supp)
  let w : Valuation K Γ₀ := v₁.extendToLocalization hv₁ K
  let φ : R →+* K := (algebraMap (R ⧸ v.supp) K).comp (Ideal.Quotient.mk v.supp)
  have hφ : ∀ a, w (φ a) = v a := fun a =>
    v₁.extendToLocalization_apply_map_apply hv₁ K (Ideal.Quotient.mk v.supp a)
  have hfrac : ∀ x : K, ∃ a b : R, φ b ≠ 0 ∧ x * φ b = φ a := fun x => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ v.supp) x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb' : φ b ≠ 0 := fun h => nonZeroDivisors.ne_zero hb
      (IsFractionRing.injective (R ⧸ v.supp) K (by rw [map_zero]; exact h))
    exact ⟨a, b, hb', div_mul_cancel₀ _ hb'⟩
  have hcharK : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast φ, CharP.cast_eq_zero, map_zero])
  have hcharV : CharP w.integer p := inferInstance
  have hperf : PerfectRing w.integer p := ⟨by
    refine ⟨fun a b h => Subtype.ext (frobenius_inj K p (congrArg Subtype.val h)), fun x => ?_⟩
    obtain ⟨a, b, hb, hab⟩ := hfrac x.1
    obtain ⟨a, rfl⟩ := (bijective_frobenius R p).surjective a
    obtain ⟨b, rfl⟩ := (bijective_frobenius R p).surjective b
    rw [frobenius_def, map_pow] at hb
    rw [frobenius_def, frobenius_def, map_pow, map_pow] at hab
    have hb0 : φ b ≠ 0 := fun h => hb (by rw [h, zero_pow hp.out.ne_zero])
    have hy : (φ a / φ b) ^ p = x.1 := by
      rw [div_pow, ← hab, mul_div_cancel_right₀ _ hb]
    refine ⟨⟨φ a / φ b, ?_⟩, Subtype.ext hy⟩
    rw [Valuation.mem_integer_iff]
    refine (pow_le_one_iff hp.out.ne_zero).mp ?_
    rw [← map_pow, hy]
    exact x.2⟩
  have hint := integer.integers w
  let ρ : R₀ →+* w.integer := (φ.comp R₀.subtype).codRestrict _ fun a => by
    rw [Valuation.mem_integer_iff]
    exact (hφ a).trans_le (hR₀ a a.2)
  have hρ : ∀ a : R₀, w (ρ a : K) = v a := fun a => hφ a
  refine ⟨w.integer, inferInstance, inferInstance, inferInstance, hcharV, hperf, ρ, fun a b => ?_,
    fun c hc => ?_⟩
  · rw [hint.dvd_iff_le]
    change w (ρ b : K) ≤ w (ρ a : K) ↔ _
    rw [hρ, hρ]
  · obtain ⟨a, b, hb, hab⟩ := hfrac c.1
    refine ⟨⟨_, htR a⟩, ?_, ρ ⟨_, htR b⟩, Subtype.ext ?_⟩
    · have ha : φ a ≠ 0 := by
        rw [← hab]
        exact mul_ne_zero (fun h => hc (Subtype.ext h)) hb
      rw [map_mul]
      refine mul_ne_zero ht ?_
      rw [← hφ]
      exact w.ne_zero_iff.mpr ha
    · change φ (t * a) = c.1 * φ (t * b)
      rw [map_mul, map_mul, ← hab]
      ring
