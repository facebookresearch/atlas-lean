/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.RingTheory.Valuation.Quotient
public import MathlibExt.RingTheory.MvFormalGroup.Cartier.WittAction

/-!
# Bounds on the coefficients of Witt vectors

Let `ν` be a valuation on a ring and let `c` be an element of nonzero value. The Witt vectors
whose `i`-th coefficient has value at most `ν c ^ p ^ i` for every `i` are stable under differences
and under multiplication by the Witt vectors whose coefficients have value at most `1`.
-/

@[expose] public section

namespace MathlibExt.RingTheory.Perfectoid.WittValuationBound.Internal

open WittVector

universe u

variable {p : ℕ} [hp : Fact p.Prime] {A : Type u} [CommRing A] {Γ : Type*}
  [LinearOrderedCommGroupWithZero Γ] (ν : Valuation A Γ)

/-- For every `i`, the `i`-th coefficient has value at most `γ ^ p ^ i`. -/
def IsBoundedBy (γ : Γ) (w : WittVector p A) : Prop := ∀ i, ν (w.coeff i) ≤ γ ^ p ^ i

variable {ν}

/-- Every valuation on a ring is pulled back from a valuation on a field by a ring map. -/
theorem exists_field_map (ν : Valuation A Γ) : ∃ (K : Type u) (_ : Field K) (φ : A →+* K)
    (μ : Valuation K Γ), ∀ a, μ (φ a) = ν a := by
  have hprime : ν.supp.IsPrime := inferInstance
  let v' : Valuation (A ⧸ ν.supp) Γ := ν.onQuot le_rfl
  have hS : nonZeroDivisors (A ⧸ ν.supp) ≤ v'.supp.primeCompl := by
    intro x hx hx'
    have h0 : v'.supp = ⊥ := by
      rw [Valuation.supp_quot_supp, Ideal.zero_eq_bot]
    rw [h0] at hx'
    exact nonZeroDivisors.ne_zero hx hx'
  refine ⟨FractionRing (A ⧸ ν.supp), inferInstance,
    (algebraMap (A ⧸ ν.supp) _).comp (Ideal.Quotient.mk _),
    v'.extendToLocalization hS (FractionRing (A ⧸ ν.supp)), fun a ↦ ?_⟩
  rw [RingHom.comp_apply, Valuation.extendToLocalization_apply_map_apply]
  rfl

private theorem isBoundedBy_iff {K : Type*} [Field K] {φ : A →+* K} {μ : Valuation K Γ}
    (hμ : ∀ a, μ (φ a) = ν a) {c : A} (hc : ν c ≠ 0) {w : WittVector p A} :
    IsBoundedBy ν (ν c) w ↔ ∃ u : WittVector p μ.integer,
      WittVector.map φ w = teichmuller p (φ c) * WittVector.map μ.integer.subtype u := by
  have hc' : φ c ≠ 0 := by
    intro h0
    rw [← hμ, h0, map_zero] at hc
    exact hc rfl
  constructor
  · intro h
    have hmem : ∀ i, φ (w.coeff i) / φ c ^ p ^ i ∈ μ.integer := by
      intro i
      rw [Valuation.mem_integer_iff, map_div₀, map_pow, hμ, hμ]
      exact div_le_one_of_le₀ (h i) zero_le
    refine ⟨.mk p fun i ↦ ⟨_, hmem i⟩, ?_⟩
    ext i
    rw [teichmuller_mul_coeff, map_coeff, map_coeff]
    exact (mul_div_cancel₀ _ (pow_ne_zero _ hc')).symm
  · rintro ⟨u, hu⟩ i
    have h := congrArg (fun x : WittVector p K ↦ μ (x.coeff i)) hu
    simp only [teichmuller_mul_coeff, map_coeff, map_mul, map_pow, hμ] at h
    rw [h]
    exact mul_le_of_le_one_right' (u.coeff i).2

/-- If `ν c ≠ 0`, the difference of two Witt vectors bounded by `ν c` is bounded by `ν c`. -/
theorem IsBoundedBy.sub {c : A} (hc : ν c ≠ 0) {w w' : WittVector p A}
    (h : IsBoundedBy ν (ν c) w) (h' : IsBoundedBy ν (ν c) w') :
    IsBoundedBy ν (ν c) (w - w') := by
  obtain ⟨K, _, φ, μ, hμ⟩ := exists_field_map ν
  rw [isBoundedBy_iff hμ hc] at h h' ⊢
  obtain ⟨u, hu⟩ := h
  obtain ⟨u', hu'⟩ := h'
  exact ⟨u - u', by rw [map_sub, hu, hu', map_sub, mul_sub]⟩

/-- If `ν c ≠ 0`, `w` is bounded by `ν c` and all `ν (z.coeff i) ≤ 1`, then so is `z * w`. -/
theorem IsBoundedBy.mul {c : A} (hc : ν c ≠ 0) {w z : WittVector p A}
    (h : IsBoundedBy ν (ν c) w) (h' : ∀ i, ν (z.coeff i) ≤ 1) :
    IsBoundedBy ν (ν c) (z * w) := by
  obtain ⟨K, _, φ, μ, hμ⟩ := exists_field_map ν
  have h1 : IsBoundedBy ν (ν 1) z := fun i ↦ by rw [map_one, one_pow]; exact h' i
  rw [isBoundedBy_iff hμ (by rw [map_one]; exact one_ne_zero)] at h1
  rw [isBoundedBy_iff hμ hc] at h ⊢
  obtain ⟨u, hu⟩ := h
  obtain ⟨u', hu'⟩ := h1
  refine ⟨u' * u, ?_⟩
  rw [map_mul, hu, hu', map_mul, map_one, map_one, one_mul]
  exact mul_left_comm _ _ _

/-- If `ν a ≤ γ`, the Teichmüller representative of `a` is bounded by `γ`. -/
theorem isBoundedBy_teichmuller {a : A} {γ : Γ} (h : ν a ≤ γ) :
    IsBoundedBy ν γ (teichmuller p a) := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [teichmuller_coeff_zero, pow_zero, pow_one]
    exact h
  · rw [teichmuller_coeff_pos p a i hi, map_zero]
    exact zero_le

end MathlibExt.RingTheory.Perfectoid.WittValuationBound.Internal
