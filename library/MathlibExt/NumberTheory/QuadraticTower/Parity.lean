/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.H2Kummer

/-!
# Valuation parities of invariant square classes
-/

public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset
open scoped Pointwise nonZeroDivisors

variable {K L : Type} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]

private abbrev nzPrime (v : PrimeAt K) : (Ideal (𝓞 K))⁰ :=
  ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

private def exponent (v : PrimeAt K) (I : (Ideal (𝓞 K))⁰) : ℤ := multiplicity v.asIdeal I.val

private theorem exponent_mul (v : PrimeAt K) (I J : (Ideal (𝓞 K))⁰) :
    exponent v (I * J) = exponent v I + exponent v J := by
  unfold exponent
  rw [Submonoid.coe_mul, multiplicity_mul v.prime (FiniteMultiplicity.of_prime_left v.prime
    (mul_ne_zero (nonZeroDivisors.ne_zero I.prop) (nonZeroDivisors.ne_zero J.prop))), Nat.cast_add]

open Classical in
private theorem exponent_prod (v : PrimeAt K) (S : Finset (PrimeAt K)) :
    exponent v (∏ w ∈ S, nzPrime w) = if v ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, exponent, Submonoid.coe_one,
      (multiplicity_eq_zero (FiniteMultiplicity.of_prime_left v.prime one_ne_zero)).mpr
        v.prime.not_dvd_one]
    simp
  | @insert w S hw ih =>
    rw [prod_insert hw, exponent_mul, ih]
    have he : exponent v (nzPrime w) = if v = w then 1 else 0 := by
      change ((multiplicity v.asIdeal w.asIdeal : ℕ) : ℤ) = _
      rw [mult_primeAt]
      split <;> rfl
    rw [he]
    by_cases hv : v = w
    · subst w; simp [hw]
    · simp [hv]

private theorem exponent_principal (I : (Ideal (𝓞 K))⁰) (h : ClassGroup.mk0 I = 1) :
    ∃ x : Kˣ, ∀ v : PrimeAt K, ord v x = exponent v I := by
  obtain ⟨a, ha⟩ := (ClassGroup.mk0_eq_one_iff I.prop).mp h
  change I.val = Ideal.span {a} at ha
  have ha0 : a ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero I.prop (by rw [ha, h0]; simp)
  refine ⟨_root_.Units.mk0 (algebraMap (𝓞 K) K a) (by simpa using ha0), fun v => ?_⟩
  change -WithZero.log (v.valuation K (algebraMap (𝓞 K) K a)) = _
  rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity ha0,
    WithZero.log_exp, neg_neg, exponent, ha]

private def representative (c : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  (ClassGroup.mk0_surjective c).choose

variable [IsGalois K L]

private theorem Invariant.parity {a : Lˣ} (ha : Invariant K a) {w w' : PrimeAt L}
    (h : below K w = below K w') : 2 ∣ ord w a - ord w' a := by
  obtain ⟨g, rfl⟩ := exists_translate h
  obtain ⟨x, _, hx⟩ := mem_squares.mp (ha g)
  have he := congrArg (ord (translate g w)) hx
  rw [ord_pow, ord_div, ord_translate] at he
  omega

private theorem Invariant.parity_ideal {a : Lˣ} (ha : Invariant K a) :
    ∃ I : (Ideal (𝓞 K))⁰, ∀ w : PrimeAt L, 2 ∣ ord w a - exponent (below K w) I := by
  classical
  let S := (finite_ord a).toFinset.filter fun w => ¬ 2 ∣ ord w a
  let P := S.image (below K)
  refine ⟨∏ v ∈ P, nzPrime v, fun w => ?_⟩
  rw [exponent_prod]
  have hh : below K w ∈ P ↔ ¬ 2 ∣ ord w a := by
    constructor
    · intro hw
      obtain ⟨u, hu, he⟩ := mem_image.mp hw
      have := ha.parity he
      have := (mem_filter.mp hu).2
      omega
    · intro hn
      exact mem_image.mpr ⟨w, mem_filter.mpr
        ⟨(finite_ord a).mem_toFinset.mpr (show ord w a ≠ 0 from by omega), hn⟩, rfl⟩
  split_ifs with he
  · have hne := hh.mp he
    omega
  · rw [sub_zero]
    exact not_not.mp (mt hh.mpr he)

def HasParity (a : Lˣ) (c : ClassGroup (𝓞 K)) : Prop :=
  ∀ w : PrimeAt L, 2 ∣ ord w a + exponent (below K w) (representative c)

theorem norm_parity (he : ∀ w : PrimeAt L, ram K w = 1) {a : Lˣ} (ha : Invariant K a) :
    ∃ (x : Kˣ) (c : ClassGroup (𝓞 K)), HasParity (a / incl K L x) c := by
  obtain ⟨I, hI⟩ := ha.parity_ideal
  let c := (ClassGroup.mk0 I)⁻¹
  have hc : ClassGroup.mk0 (I * representative c) = 1 := by
    rw [map_mul, show ClassGroup.mk0 (representative c) = c from
      (ClassGroup.mk0_surjective c).choose_spec]
    exact mul_inv_cancel _
  obtain ⟨x, hx⟩ := exponent_principal _ hc
  refine ⟨x, c, fun w => ?_⟩
  unfold ram at he
  rw [ord_div, ord_incl, he, Nat.cast_one, one_mul, hx, exponent_mul]
  have := hI w
  omega

omit [IsGalois K L] in
theorem HasParity.div {a b : Lˣ} {c : ClassGroup (𝓞 K)} (ha : HasParity a c) (hb : HasParity b c)
    (w : PrimeAt L) : 2 ∣ ord w (a / b) := by
  rw [ord_div]
  have := ha w
  have := hb w
  omega

end NumberField.QuadraticTower.Internal
