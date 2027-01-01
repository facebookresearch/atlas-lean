/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Kloosterman.WeightValues
import MathlibExt.NumberTheory.Kloosterman.WeightRecurrence
import MathlibExt.NumberTheory.Kloosterman.TraceSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Prime modulus Kloosterman estimate

Fix an injective complex additive character of the prime field of order `p`.
When both coefficients are nonzero in that field, there are complex numbers `u, v`
with product `p` such that the sum over nonzero elements of the extension of degree
`m ≥ 1`, using the character composed with the trace, is `-(u^m + v^m)`. The trace
fiber bound forces both moduli to be at most `√p`. If exactly one coefficient
vanishes, additive cancellation gives the estimate directly.
-/

namespace MetaMathlibExt.Kloosterman

open Finset Module Polynomial

/-- In a commutative ring with finite unit group, inversion of units interchanges
the coefficients of the complete sum for any complex additive character, by
`Fintype.sum_equiv` with `Equiv.inv`. -/
public theorem complete_swap {R : Type*} [CommRing R] [Fintype Rˣ] (χ : AddChar R ℂ) (a b : R) :
    complete χ a b = complete χ b a := by
  refine Fintype.sum_equiv (Equiv.inv Rˣ) _ _ fun x ↦ ?_
  simp [add_comm]

private theorem roots_lift (A p u v : ℂ) (hs : u + v = -A) (hp : u * v = p) (S : ℕ → ℂ)
    (h₁ : S 0 = A) (h₂ : S 1 = 2 * p - A ^ 2)
    (hr : ∀ m, S (m + 2) + A * S (m + 1) + p * S m = 0) :
    ∀ m, S m = -(u ^ (m + 1) + v ^ (m + 1)) := by
  have ha : A = -(u + v) := by rw [hs, neg_neg]
  rw [ha, ← hp] at h₂ hr
  intro m
  induction m using Nat.twoStepInduction with
  | zero => simpa [hs] using h₁
  | one => rw [h₂]; ring
  | more m ih jh =>
    have h := hr m
    rw [ih, jh] at h
    linear_combination h

private theorem root_bound (u v : ℂ) (q c : ℝ) (hq : 0 < q) (h : ‖u‖ * ‖v‖ = q ^ 2)
    (hs : ∀ m : ℕ, ‖u ^ (m + 1) + v ^ (m + 1)‖ ≤ c * q ^ (m + 1)) : ‖u‖ ≤ q := by
  by_contra! hu
  have hv : ‖v‖ ≤ q := by nlinarith [norm_nonneg v]
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max (c + 1) 1) ((one_lt_div hq).mpr hu)
  cases m with
  | zero => simp at hm
  | succ m =>
    rw [div_pow, lt_div_iff₀ (by positivity)] at hm
    have hl := norm_sub_le (u ^ (m + 1) + v ^ (m + 1)) (v ^ (m + 1))
    rw [add_sub_cancel_right, norm_pow, norm_pow] at hl
    have ht := mul_le_mul_of_nonneg_right (le_max_left (c + 1) 1)
      (show 0 ≤ q ^ (m + 1) by positivity)
    linarith [hs m, pow_le_pow_left₀ (norm_nonneg _) hv (m + 1)]

variable {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ) (a b : ZMod p)

private theorem weight_orbit_eq_trace {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod p) E] :
    ∑ x : E, weight ψ a b (orbitPoly (ZMod p) x) =
      ∑ x ∈ univ.erase (0 : E), ψ (Algebra.trace (ZMod p) E
        (algebraMap (ZMod p) E a * x + algebraMap (ZMod p) E b * x⁻¹)) := by
  have hpow (P : (ZMod p)[X]) (hm : P.Monic) (n : ℕ) :
      weight ψ a b (P ^ n) = weight ψ a b P ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, weight_one]
    | succ n ih => rw [pow_succ, weight_mul _ _ _ (hm.pow _) hm, ih, pow_succ]
  have he (x : E) :
      weight ψ a b (orbitPoly (ZMod p) x) =
        if x = 0 then 0 else ψ (Algebra.trace (ZMod p) E
          (algebraMap (ZMod p) E a * x + algebraMap (ZMod p) E b * x⁻¹)) := by
    rw [orbitPoly, hpow _ (minpoly.monic (.of_finite _ x)), weight_minpoly_pow]
  rw [← add_sum_erase _ _ (mem_univ 0), he, ite_eq_left rfl, zero_add]
  exact sum_congr rfl fun x hx ↦ (he x).trans (ite_eq_right (mem_erase.mp hx).1)

private theorem prime_estimate (hψ : Function.Injective ψ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖complete ψ a b‖ ≤ 2 * Real.sqrt p := by
  classical
  let L (j : ℕ) := GaloisField p (j + 1)
  let inst (j : ℕ) : Fintype (L j) := Fintype.ofFinite _
  let S (j : ℕ) := ∑ x : L j, weight ψ a b (orbitPoly (ZMod p) x)
  have hL (j : ℕ) : finrank (ZMod p) (L j) = j + 1 :=
    GaloisField.finrank _ (Nat.succ_ne_zero j)
  obtain ⟨h₁, h₂, hr⟩ := weight_recurrence ψ a b L hψ ha hb hL S (fun _ ↦ rfl)
  let A := complete ψ a b
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (A ^ 2 - 4 * p) (show 0 < 2 by decide)
  let u := (-A + w) / 2
  let v := (-A - w) / 2
  have hs : u + v = -A := by dsimp [u, v]; ring
  have hp : u * v = p := by dsimp [u, v]; linear_combination -hw / 4
  have he := roots_lift A p u v hs hp S h₁ h₂ hr
  let q := Real.sqrt p
  let c := p * 4 * (4 * (p : ℝ) ^ 2 * (1 + 2 * p) + 3) + 1
  have hq : 0 < q := Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hm : ‖u‖ * ‖v‖ = q ^ 2 := by
    rw [← norm_mul, hp, Complex.norm_natCast]
    exact (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have hne : ψ ≠ 1 := by
    intro h
    exact one_ne_zero (hψ (show ψ 1 = ψ 0 by rw [h]; rfl))
  have hbound (m : ℕ) : ‖u ^ (m + 1) + v ^ (m + 1)‖ ≤ c * q ^ (m + 1) := by
    rw [← norm_neg, ← he]
    dsimp only [S]
    rw [weight_orbit_eq_trace]
    have hc : Real.sqrt (Fintype.card (L m)) = q ^ (m + 1) := by
      rw [Fintype.card_eq_nat_card, GaloisField.card _ _ (Nat.succ_ne_zero _), Nat.cast_pow]
      have hsq : (q ^ (m + 1)) ^ 2 = (p : ℝ) ^ (m + 1) := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [← hsq, Real.sqrt_sq (by positivity)]
    rw [← hc]
    exact norm_trace_sum ψ hne ((map_ne_zero_iff _ (algebraMap (ZMod p) (L m)).injective).mpr ha)
  have hu := root_bound u v q c hq hm hbound
  have hv := root_bound v u q c hq ((mul_comm ..).trans hm) fun m ↦ by
    rw [add_comm]
    exact hbound m
  change ‖A‖ ≤ 2 * q
  rw [← norm_neg, ← hs, two_mul]
  exact (norm_add_le ..).trans (add_le_add hu hv)

/-- For prime `p`, an injective complex additive character of `ZMod p`, and
coefficients `a, b` not both zero, the complete sum has norm at most `2 √p`. -/
public theorem norm_complete_prime (hψ : Function.Injective ψ) (h : a ≠ 0 ∨ b ≠ 0) :
    ‖complete ψ a b‖ ≤ 2 * Real.sqrt p := by
  have axis (x : ZMod p) (hx : x ≠ 0) : ‖complete ψ x 0‖ ≤ 2 * Real.sqrt p := by
    have hne : ψ ≠ 1 := by
      intro h
      exact one_ne_zero (hψ (show ψ 1 = ψ 0 by rw [h]; rfl))
    have hsum := AddChar.sum_mulShift x (AddChar.IsPrimitive.of_ne_one hne)
    rw [ite_eq_right hx, Nat.cast_zero, ← add_sum_erase _ _ (mem_univ 0), zero_mul,
      ψ.map_zero_eq_one] at hsum
    have he : complete ψ x 0 = ∑ y ∈ univ.erase 0, ψ (y * x) := by
      refine sum_bij (fun u _ ↦ (u : ZMod p)) (fun u _ ↦ mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩)
        (fun _ _ _ _ h ↦ Units.ext h) ?_ ?_
      · intro y hy
        exact ⟨Units.mk0 y (mem_erase.mp hy).1, mem_univ _, rfl⟩
      · intro y _
        rw [zero_mul, add_zero, mul_comm]
    rw [he, eq_neg_of_add_eq_zero_left ((add_comm ..).trans hsum), norm_neg, norm_one]
    have hp : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
    linarith
  by_cases ha : a = 0
  · rw [ha, complete_swap]
    exact axis b (h.resolve_left (not_not.mpr ha))
  by_cases hb : b = 0
  · rw [hb]
    exact axis a ha
  exact prime_estimate ψ a b hψ ha hb

end MetaMathlibExt.Kloosterman
