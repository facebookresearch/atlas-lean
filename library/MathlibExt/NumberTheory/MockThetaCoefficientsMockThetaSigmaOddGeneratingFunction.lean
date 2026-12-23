/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
public import MathlibExt.NumberTheory.MockThetaCoefficients
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence

/-!
# The odd-indexed coefficients of the mock theta function `σ`

Let `P_σ(n)` be the coefficient of `q^n` in the sixth-order mock theta function `σ(q)`, and let
`f_k = ∏_{m ≥ 1} (1 - q^{km})`. This module proves `mockThetaSigma_odd_generatingFunction`: the
generating function of the coefficients `P_σ(2n+1)` is `f_2^2 f_6^2 / (f_1^2 f_3)`, as an identity
of integer power series with the denominator cleared.

The proof is derived here. The source of the statement is credited in its docstring.
-/

open Finset PowerSeries

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct

namespace mockThetaSigma_odd_generatingFunction

section Algebra

variable {K : Type*} [Field K]

/-- The finite product `(a; p)_n = ∏_{i < n} (1 - a p^i)`. -/
private def poch (a p : K) (n : ℕ) : K := ∏ i ∈ range n, (1 - a * p ^ i)

private theorem poch_succ (a p : K) (n : ℕ) : poch a p (n + 1) = poch a p n * (1 - a * p ^ n) :=
  prod_range_succ _ _

private theorem poch_add (a p : K) (m n : ℕ) :
    poch a p (m + n) = poch a p m * poch (a * p ^ m) p n := by
  simp only [poch, prod_range_add, pow_add, mul_assoc]

/-- The `m`th term of the two-variable series; at `x = q`, `p = q^2` the terms sum to `σ(q)`. -/
private def summand (x p : K) (m : ℕ) : K :=
  p ^ (m * (m + 1)) * x ^ (m + 1) * poch (-x) p m * poch (-p) p (m + 1) / poch x p (2 * m + 2)

/-- The certificate that telescopes the shift `x ↦ x p^3`. -/
private def certificate (x p : K) (m : ℕ) : K :=
  summand x p m * ((1 + x ^ 2 * p ^ (3 * m + 2)) / (1 - x * p ^ (2 * m + 2)))

/-- The multiplier of the shift `x ↦ x p^3`. -/
private def shiftFactor (x p : K) : K := x * p * poch (-x) p 3 / poch x p 3

/-- The shift `x ↦ x p^3` telescopes. -/
private theorem summand_shift {x p : K} (h : ∀ n, poch x p n ≠ 0) (m : ℕ) :
    summand x p m - shiftFactor x p * summand (x * p ^ 3) p m =
      certificate x p m - certificate x p (m + 1) := by
  have hN : poch (-x) p 3 * poch (-(x * p ^ 3)) p m =
      poch (-x) p m * ((1 + x * p ^ m) * (1 + x * p ^ (m + 1)) * (1 + x * p ^ (m + 2))) := by
    rw [← neg_mul, ← poch_add, add_comm, poch_succ, poch_succ, poch_succ]
    ring
  have hD : poch x p 3 * poch (x * p ^ 3) p (2 * m + 2) = poch x p (2 * m + 2) *
      ((1 - x * p ^ (2 * m + 2)) * (1 - x * p ^ (2 * m + 3)) * (1 - x * p ^ (2 * m + 4))) := by
    rw [← poch_add, add_comm, poch_succ, poch_succ, poch_succ]
    ring
  have h3 := h 3
  have h5 : poch x p 3 * poch (x * p ^ 3) p (2 * m + 2) ≠ 0 := by rw [← poch_add]; exact h _
  have hD' := right_ne_zero_of_mul h5
  rw [hD] at h5
  simp only [mul_ne_zero_iff] at h5
  obtain ⟨h0, ⟨h2, h4⟩, h6⟩ := h5
  have hshift : shiftFactor x p * summand (x * p ^ 3) p m =
      x * p * p ^ (m * (m + 1)) * (x * p ^ 3) ^ (m + 1) * poch (-p) p (m + 1) *
        (poch (-x) p m * ((1 + x * p ^ m) * (1 + x * p ^ (m + 1)) * (1 + x * p ^ (m + 2)))) /
      (poch x p (2 * m + 2) *
        ((1 - x * p ^ (2 * m + 2)) * (1 - x * p ^ (2 * m + 3)) * (1 - x * p ^ (2 * m + 4)))) := by
    rw [← hN, ← hD, shiftFactor, summand]
    field_simp
  rw [hshift, certificate, certificate, summand, summand,
    show 2 * (m + 1) + 2 = 2 * m + 2 + 1 + 1 by ring, poch_succ x p (2 * m + 2 + 1),
    poch_succ x p (2 * m + 2), poch_succ (-x) p m, poch_succ (-p) p (m + 1)]
  field_simp
  ring

/-- The partial sums of the two-variable series. -/
private def partialSum (x p : K) (M : ℕ) : K := ∑ m ∈ range M, summand x p m

private theorem partialSum_shift {x p : K} (h : ∀ n, poch x p n ≠ 0) (M : ℕ) :
    partialSum x p M =
      shiftFactor x p * partialSum (x * p ^ 3) p M + certificate x p 0 - certificate x p M := by
  have hs := (sum_congr rfl fun m _ => summand_shift h m).trans
    (sum_range_sub' (certificate x p) M)
  rw [sum_sub_distrib, ← mul_sum] at hs
  unfold partialSum
  linear_combination hs

/-- The difference of the partial sums at `x` and at `-p / x`. -/
private def reflDiff (x p : K) (M : ℕ) : K := partialSum x p M - partialSum (-(p / x)) p M

/-- The shift `x ↦ x p^3` multiplies the difference by `shiftFactor x p`, up to certificates. -/
private theorem reflDiff_shift {x p : K} (hx : x ≠ 0) (hp : p ≠ 0) (h : ∀ n, poch x p n ≠ 0)
    (hneg : poch (-x) p 3 ≠ 0) (h' : ∀ n, poch (-(p / (x * p ^ 3))) p n ≠ 0) (M : ℕ) :
    reflDiff x p M = shiftFactor x p * reflDiff (x * p ^ 3) p M - (certificate x p M +
      shiftFactor x p * certificate (-(p / (x * p ^ 3))) p M) := by
  have e (a : K) : poch a p 3 = (1 - a) * (1 - a * p) * (1 - a * p ^ 2) := by
    simp [poch, prod_range_succ]
  have e' : poch (-x) p 3 = (1 + x) * (1 + x * p) * (1 + x * p ^ 2) := by
    simp [poch, prod_range_succ]
  have h3 := h 3
  rw [e] at h3
  rw [e'] at hneg
  simp only [mul_ne_zero_iff] at h3 hneg
  obtain ⟨⟨a0, a1⟩, a2⟩ := h3
  obtain ⟨⟨b0, b1⟩, b2⟩ := hneg
  have hs := partialSum_shift h' M
  have hy : -(p / (x * p ^ 3)) = -(1 / (x * p ^ 2)) := by field_simp
  have hy' : -(p / (x * p ^ 3)) * p ^ 3 = -(p / x) := by field_simp
  have hc (z : K) : certificate z p 0 = z * (1 + p) * (1 + z ^ 2 * p ^ 2) / poch z p 3 := by
    simp [certificate, summand, poch, prod_range_succ, div_mul_div_comm]
  have hq : poch (-(p / (x * p ^ 3))) p 3 =
      (1 + x * p ^ 2) * (1 + x * p) * (1 + x) / (x ^ 3 * p ^ 3) := by
    rw [hy, e]
    field_simp
    ring
  have hq' : poch (- -(p / (x * p ^ 3))) p 3 =
      -((1 - x * p ^ 2) * (1 - x * p) * (1 - x)) / (x ^ 3 * p ^ 3) := by
    rw [hy, e]
    field_simp
    ring
  have f1 : shiftFactor x p * shiftFactor (-(p / (x * p ^ 3))) p = 1 := by
    rw [shiftFactor, shiftFactor, hq, hq', e', e, hy]
    field_simp
  have f2 : shiftFactor x p * certificate (-(p / (x * p ^ 3))) p 0 = -certificate x p 0 := by
    rw [hc, hc, shiftFactor, hq, e', e, hy]
    field_simp
    ring
  rw [hy'] at hs
  rw [reflDiff, reflDiff, partialSum_shift h M, hs]
  linear_combination partialSum (-(p / x)) p M * f1 + f2

/-! ### The reflected progression `x = -q^(1 - 6 J)` -/

/-- Reflection of the factors with negative exponents. The subtractions are truncated, so that
one of the two products of lengths `n - m` and `m - n` is empty. -/
private theorem poch_reflect {q ε : K} (hq : q ≠ 0) (hε : ε ^ 2 = 1) (n m : ℕ) :
    poch (ε * q ^ (1 - 2 * (n : ℤ))) (q ^ 2) m * poch (ε * q) (q ^ 2) (n - m) =
      (-ε) ^ min m n * q ^ (((n - m : ℕ) : ℤ) ^ 2 - (n : ℤ) ^ 2) *
        (poch (ε * q) (q ^ 2) n * poch (ε * q) (q ^ 2) (m - n)) := by
  induction m with
  | zero => simp [poch]
  | succ m ih =>
    have hexp (a : ℤ) (i : ℕ) : ε * q ^ a * (q ^ 2) ^ i = ε * q ^ (a + 2 * i) := by
      rw [mul_assoc, ← pow_mul, ← zpow_natCast q (2 * i), ← zpow_add₀ hq]
      push_cast
      rfl
    have hexp1 (i : ℕ) : ε * q * (q ^ 2) ^ i = ε * q ^ (1 + 2 * (i : ℤ)) := by
      simpa using hexp 1 i
    rw [poch_succ, hexp]
    rcases le_or_gt n m with h | h
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (h.trans (Nat.le_succ _)),
        min_eq_right h, min_eq_right (h.trans (Nat.le_succ _))] at ih ⊢
      rw [show n + l + 1 - n = l + 1 by omega, poch_succ, hexp1]
      rw [show n + l - n = l by omega] at ih
      rw [show (1 : ℤ) - 2 * n + 2 * ((n + l : ℕ) : ℤ) = 1 + 2 * l by push_cast; ring]
      linear_combination (1 - ε * q ^ (1 + 2 * (l : ℤ))) * ih
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
      simp only [Nat.succ_eq_add_one, Nat.sub_eq_zero_of_le h.le, min_eq_left h.le,
        Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt h), min_eq_left (Nat.succ_le_of_lt h)] at ih ⊢
      rw [show m + 1 + l - m = l + 1 by omega, poch_succ, hexp1] at ih
      rw [show m + 1 + l - (m + 1) = l by omega,
        show (1 : ℤ) - 2 * ((m + 1 + l : ℕ) : ℤ) + 2 * m = -(1 + 2 * l) by push_cast; ring]
      have e1 : q ^ (-(1 + 2 * (l : ℤ))) * q ^ (1 + 2 * (l : ℤ)) = 1 := by
        rw [← zpow_add₀ hq, neg_add_cancel, zpow_zero]
      have e2 : q ^ ((l : ℤ) ^ 2 - ((m + 1 + l : ℕ) : ℤ) ^ 2) =
          q ^ (((l + 1 : ℕ) : ℤ) ^ 2 - ((m + 1 + l : ℕ) : ℤ) ^ 2) * q ^ (-(1 + 2 * (l : ℤ))) := by
        rw [← zpow_add₀ hq]
        congr 1
        push_cast
        ring
      rw [e2, pow_succ (-ε) m]
      generalize poch (ε * q ^ (1 - 2 * ((m + 1 + l : ℕ) : ℤ))) (q ^ 2) m = a at ih ⊢
      generalize poch (ε * q) (q ^ 2) l = b at ih ⊢
      linear_combination (-ε * q ^ (-(1 + 2 * (l : ℤ)))) * ih - a * b * hε -
        ε ^ 2 * a * b * e1

/-- The multiplier accumulated by `J` shifts from `x = q`. -/
private def accFactor (q : K) (J : ℕ) : K :=
  q ^ (3 * J ^ 2) * poch (-q) (q ^ 2) (3 * J) / poch q (q ^ 2) (3 * J)

private theorem poch_shift (q ε : K) (J n : ℕ) : poch (ε * q) (q ^ 2) (3 * J + n) =
    poch (ε * q) (q ^ 2) (3 * J) * poch (ε * q ^ (6 * J + 1)) (q ^ 2) n := by
  rw [poch_add, mul_assoc, ← pow_mul, ← pow_succ']
  congr 3
  ring

private theorem accFactor_succ {q : K} (h : ∀ n, poch q (q ^ 2) n ≠ 0) (J : ℕ) :
    accFactor q (J + 1) = accFactor q J * shiftFactor (q ^ (6 * J + 1)) (q ^ 2) := by
  have e1 := poch_shift q 1 J 3
  have e2 := poch_shift q (-1) J 3
  simp only [one_mul, neg_one_mul] at e1 e2
  have h1 := h (3 * J + 3)
  rw [e1] at h1
  have h2 := left_ne_zero_of_mul h1
  have h3 := right_ne_zero_of_mul h1
  rw [accFactor, accFactor, shiftFactor, mul_add, mul_one, e1, e2]
  field_simp
  ring

/-- The terms at `x = -q^(1 - 6 J)`, multiplied by minus the accumulated multiplier. -/
private def reflSummand (q : K) (J m : ℕ) : K :=
  -(accFactor q J * summand (-q ^ (1 - 6 * (J : ℤ))) (q ^ 2) m)

/-- The reflected terms in closed form, with truncated subtractions. -/
private theorem reflSummand_eq {q : K} (hq : q ≠ 0) (h : ∀ n, poch q (q ^ 2) n ≠ 0)
    (h' : ∀ n, poch (-q) (q ^ 2) n ≠ 0) (J m : ℕ) :
    reflSummand q J m = (-1) ^ (m + min m (3 * J)) *
      q ^ (3 * (J : ℤ) ^ 2 + 2 * (m * (m + 1)) + (1 - 6 * J) * (m + 1) +
        ((3 * J - m : ℕ) : ℤ) ^ 2 - ((3 * J - (2 * m + 2) : ℕ) : ℤ) ^ 2) *
      (poch q (q ^ 2) (m - 3 * J) * poch (-q) (q ^ 2) (3 * J - (2 * m + 2)) *
        poch (-q ^ 2) (q ^ 2) (m + 1)) /
      (poch q (q ^ 2) (3 * J - m) * poch (-q) (q ^ 2) (2 * m + 2 - 3 * J)) := by
  have r1 := poch_reflect hq (one_pow 2) (3 * J) m
  have r2 := poch_reflect hq (neg_one_sq (R := K)) (3 * J) (2 * m + 2)
  have hn : 1 - 2 * ((3 * J : ℕ) : ℤ) = 1 - 6 * (J : ℤ) := by push_cast; ring
  simp only [hn, one_mul, neg_one_mul, neg_neg, one_pow] at r1 r2
  rw [← eq_div_iff (h _)] at r1
  rw [← eq_div_iff (h' _)] at r2
  have hp : q ^ (3 * J ^ 2) * (q ^ 2) ^ (m * (m + 1)) * (q ^ (1 - 6 * (J : ℤ))) ^ (m + 1) *
      q ^ (((3 * J - m : ℕ) : ℤ) ^ 2 - ((3 * J : ℕ) : ℤ) ^ 2) =
      q ^ (3 * (J : ℤ) ^ 2 + 2 * (m * (m + 1)) + (1 - 6 * J) * (m + 1) +
        ((3 * J - m : ℕ) : ℤ) ^ 2 - ((3 * J - (2 * m + 2) : ℕ) : ℤ) ^ 2) *
      q ^ (((3 * J - (2 * m + 2) : ℕ) : ℤ) ^ 2 - ((3 * J : ℕ) : ℤ) ^ 2) := by
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hq]
    congr 1
    push_cast
    ring
  have hz := zpow_ne_zero (((3 * J - (2 * m + 2) : ℕ) : ℤ) ^ 2 - ((3 * J : ℕ) : ℤ) ^ 2) hq
  have a1 := h (3 * J)
  have a2 := h' (3 * J)
  have a3 := h (3 * J - m)
  have a4 := h' (3 * J - (2 * m + 2))
  have a5 := h' (2 * m + 2 - 3 * J)
  rw [reflSummand, summand, accFactor, neg_neg, r1, r2, neg_pow (q ^ _), pow_succ (-1 : K) m,
    pow_add (-1 : K) m]
  generalize poch q (q ^ 2) (3 * J) = C at a1 ⊢
  generalize poch (-q) (q ^ 2) (3 * J) = D at a2 ⊢
  generalize poch q (q ^ 2) (3 * J - m) = A at a3 ⊢
  generalize poch (-q) (q ^ 2) (3 * J - (2 * m + 2)) = B' at a4 ⊢
  generalize poch (-q) (q ^ 2) (2 * m + 2 - 3 * J) = B at a5 ⊢
  generalize poch q (q ^ 2) (m - 3 * J) = A'
  generalize poch (-q ^ 2) (q ^ 2) (m + 1) = E
  generalize q ^ (((3 * J - (2 * m + 2) : ℕ) : ℤ) ^ 2 - ((3 * J : ℕ) : ℤ) ^ 2) = z at hz hp ⊢
  rw [eq_div_iff (mul_ne_zero a3 a5)]
  field_simp
  linear_combination A' * E * hp

end Algebra

/-! ### Balls for the `q`-adic topology -/

/-- The field of fractions of the integer power series. -/
private abbrev F : Type := FractionRing ℤ⟦X⟧

/-- The embedding of the integer power series into their field of fractions. -/
private noncomputable def ι : ℤ⟦X⟧ →+* F := algebraMap ℤ⟦X⟧ F

/-- The variable `q`, as an element of the field of fractions. -/
private noncomputable def q : F := ι X

private theorem ι_injective : Function.Injective ι := IsFractionRing.injective _ _

private theorem q_ne_zero : q ≠ 0 := (map_ne_zero_iff ι ι_injective).mpr X_ne_zero

/-- The products of `q ^ n` with integer power series. -/
private noncomputable def ball (n : ℤ) : AddSubgroup F :=
  ((AddMonoidHom.mulLeft (q ^ n)).comp ι.toAddMonoidHom).range

private theorem ball_anti {m n : ℤ} {y : F} (hy : y ∈ ball n) (h : m ≤ n) : y ∈ ball m := by
  obtain ⟨f, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := Int.le.dest h
  refine ⟨X ^ k * f, ?_⟩
  change q ^ m * ι (X ^ k * f) = q ^ (m + (k : ℤ)) * ι f
  rw [map_mul, map_pow, zpow_add₀ q_ne_zero, zpow_natCast, ← q, mul_assoc]

private theorem mul_mem_ball {m n : ℤ} {y z : F} (hy : y ∈ ball m) (hz : z ∈ ball n) :
    y * z ∈ ball (m + n) := by
  obtain ⟨f, rfl⟩ := hy
  obtain ⟨g, rfl⟩ := hz
  refine ⟨f * g, ?_⟩
  change q ^ (m + n) * ι (f * g) = q ^ m * ι f * (q ^ n * ι g)
  rw [map_mul, zpow_add₀ q_ne_zero]
  ring

private theorem zpow_mem_ball (n : ℤ) : q ^ n ∈ ball n := ⟨1, by simp⟩

private theorem iota_mem_ball (f : ℤ⟦X⟧) : ι f ∈ ball 0 := ⟨f, by simp⟩

private theorem inv_mem_ball {f : ℤ⟦X⟧} (hf : constantCoeff f = 1) : (ι f)⁻¹ ∈ ball 0 := by
  rw [inv_eq_of_mul_eq_one_right (a := ι f) (b := ι (invOfUnit f 1))
    (by rw [← map_mul, mul_invOfUnit f 1 (by simp [hf]), map_one])]
  exact iota_mem_ball _

private theorem iota_mem_ball_iff {N : ℕ} {f : ℤ⟦X⟧} : ι f ∈ ball N ↔ X ^ N ∣ f := by
  have h (g : ℤ⟦X⟧) : q ^ (N : ℤ) * ι g = ι (X ^ N * g) := by
    rw [zpow_natCast, map_mul, map_pow, q]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, ι_injective (hg.symm.trans (h g))⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, h g⟩

/-- The product `(ε q^k; q^2)_n` as a power series. -/
private noncomputable def pochSeries (ε : ℤ) (k n : ℕ) : ℤ⟦X⟧ :=
  ∏ i ∈ range n, (1 - (ε : ℤ⟦X⟧) * X ^ (k + 2 * i))

private theorem constantCoeff_pochSeries (ε : ℤ) {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    constantCoeff (pochSeries ε k n) = 1 := by
  simp [pochSeries, map_prod, hk]

private theorem iota_pochSeries (ε : ℤ) (k n : ℕ) :
    ι (pochSeries ε k n) = poch ((ε : F) * q ^ k) (q ^ 2) n := by
  rw [pochSeries, map_prod, poch]
  refine prod_congr rfl fun i _ => ?_
  rw [map_sub, map_one, map_mul, map_intCast, map_pow, ← q]
  ring

private theorem poch_pos (k n : ℕ) : poch (q ^ k) (q ^ 2) n = ι (pochSeries 1 k n) := by
  simp [iota_pochSeries]

private theorem poch_neg (k n : ℕ) : poch (-q ^ k) (q ^ 2) n = ι (pochSeries (-1) k n) := by
  simp [iota_pochSeries]

private theorem poch_q (n : ℕ) : poch q (q ^ 2) n = ι (pochSeries 1 1 n) := by
  simpa using poch_pos 1 n

private theorem poch_neg_q (n : ℕ) : poch (-q) (q ^ 2) n = ι (pochSeries (-1) 1 n) := by
  simpa using poch_neg 1 n

private theorem iota_pochSeries_ne_zero (ε : ℤ) {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    ι (pochSeries ε k n) ≠ 0 := by
  refine (map_ne_zero_iff ι ι_injective).mpr fun h => ?_
  simpa [h] using constantCoeff_pochSeries ε hk n

private theorem poch_q_ne_zero (n : ℕ) : poch q (q ^ 2) n ≠ 0 := by
  rw [poch_q]
  exact iota_pochSeries_ne_zero 1 one_ne_zero n

private theorem poch_neg_q_ne_zero (n : ℕ) : poch (-q) (q ^ 2) n ≠ 0 := by
  rw [poch_neg_q]
  exact iota_pochSeries_ne_zero (-1) one_ne_zero n

/-- The order of a reflected term grows with the distance to the centre `m = 2 J`. -/
private theorem reflSummand_mem_ball (J m : ℕ) : reflSummand q J m ∈ ball |(m : ℤ) - 2 * J| := by
  rw [reflSummand_eq q_ne_zero poch_q_ne_zero poch_neg_q_ne_zero, poch_neg, div_eq_mul_inv]
  simp only [poch_q, poch_neg_q, ← map_mul]
  have hs : (-1 : F) ^ (m + min m (3 * J)) ∈ ball 0 := by
    simpa using iota_mem_ball ((-1) ^ (m + min m (3 * J)))
  refine ball_anti (mul_mem_ball (mul_mem_ball (mul_mem_ball hs (zpow_mem_ball _))
    (iota_mem_ball _)) (inv_mem_ball ?_)) ?_
  · rw [map_mul, constantCoeff_pochSeries _ one_ne_zero, constantCoeff_pochSeries _ one_ne_zero,
      one_mul]
  have hJ : (0 : ℤ) ≤ J := by positivity
  have hm : (0 : ℤ) ≤ m := by positivity
  rcases le_or_gt (3 * J) m with h1 | h1
  · rw [show 3 * J - m = 0 by omega, show 3 * J - (2 * m + 2) = 0 by omega]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h1
    push_cast at hm ⊢
    rw [abs_of_nonneg (by omega)]
    nlinarith [mul_nonneg hJ (Int.natCast_nonneg s), sq_nonneg (J : ℤ), sq_nonneg (s : ℤ)]
  · rw [Nat.cast_sub h1.le]
    rcases le_or_gt (3 * J) (2 * m + 2) with h2 | h2
    · rw [show 3 * J - (2 * m + 2) = 0 by omega]
      push_cast
      rcases abs_cases ((m : ℤ) - 2 * J) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;>
        nlinarith [sq_nonneg ((m : ℤ) - 2 * J + 1)]
    · rw [Nat.cast_sub h2.le]
      push_cast
      have h3 : (2 * m + 2 : ℤ) ≤ 3 * J := by exact_mod_cast h2.le
      rw [abs_of_nonpos (by omega)]
      nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ 3 * J - (2 * m + 2)) hm,
        mul_nonneg (by omega : (0 : ℤ) ≤ J - 1) hm, mul_nonneg hm hm,
        mul_nonneg (by omega : (0 : ℤ) ≤ 3 * J - (2 * m + 2)) (by omega : (0 : ℤ) ≤ J - 1)]

private theorem summand_mem_ball (J m : ℕ) : summand (q ^ (6 * J + 1)) (q ^ 2) m ∈ ball m := by
  rw [summand, poch_neg, poch_neg, poch_pos, div_eq_mul_inv, ← pow_mul, ← pow_mul, ← pow_add,
    ← zpow_natCast q]
  refine ball_anti (mul_mem_ball (mul_mem_ball (mul_mem_ball (zpow_mem_ball _) (iota_mem_ball _))
    (iota_mem_ball _)) (inv_mem_ball (constantCoeff_pochSeries 1 (Nat.succ_ne_zero _) _))) ?_
  push_cast
  nlinarith [Int.natCast_nonneg J, Int.natCast_nonneg m,
    mul_nonneg (Int.natCast_nonneg J) (Int.natCast_nonneg m)]

/-- The ratio of a certificate to its term is a power series once the exponents are positive. -/
private theorem ratio_mem_ball {x : F} (ε : ℤ) {a b m : ℕ} (hb : b ≠ 0)
    (h₁ : x ^ 2 * (q ^ 2) ^ (3 * m + 2) = q ^ a) (h₂ : x * (q ^ 2) ^ (2 * m + 2) = ε * q ^ b) :
    (1 + x ^ 2 * (q ^ 2) ^ (3 * m + 2)) / (1 - x * (q ^ 2) ^ (2 * m + 2)) ∈ ball 0 := by
  have e₁ : 1 + q ^ a = ι (1 + X ^ a) := by rw [map_add, map_one, map_pow, ← q]
  have e₂ : 1 - (ε : F) * q ^ b = ι (pochSeries ε b 1) := by simp [iota_pochSeries, poch]
  rw [h₁, h₂, e₁, e₂, div_eq_mul_inv]
  exact ball_anti (mul_mem_ball (iota_mem_ball _) (inv_mem_ball (constantCoeff_pochSeries ε hb 1)))
    (by simp)

/-- Replacing `x = q` by `x = q^(6 J + 1)` does not change the difference of the partial sums
beyond a prescribed order, once enough terms are taken. -/
private theorem reflDiff_sub_mem_ball (N J : ℕ) : ∀ M, 2 * J + N ≤ M →
    reflDiff q (q ^ 2) M - accFactor q J * reflDiff (q ^ (6 * J + 1)) (q ^ 2) M ∈ ball N := by
  induction J with
  | zero => intro M _; simp [accFactor, poch]
  | succ J ih =>
    intro M hM
    have hacc : accFactor q J ∈ ball 0 := by
      rw [accFactor, poch_neg_q, poch_q, div_eq_mul_inv, ← zpow_natCast]
      exact ball_anti (mul_mem_ball (mul_mem_ball (zpow_mem_ball _) (iota_mem_ball _))
        (inv_mem_ball (constantCoeff_pochSeries 1 one_ne_zero _))) (by positivity)
    have c₁ : certificate (q ^ (6 * J + 1)) (q ^ 2) M ∈ ball N := by
      refine ball_anti (mul_mem_ball (summand_mem_ball J M) (ratio_mem_ball 1
        (a := 2 * (6 * J + 1) + 2 * (3 * M + 2)) (b := 6 * J + 1 + 2 * (2 * M + 2)) (by omega)
        (by ring) (by push_cast; ring))) (by omega)
    have hy : -(q ^ 2 / (q ^ (6 * J + 1) * (q ^ 2) ^ 3)) = -q ^ (1 - 6 * ((J + 1 : ℕ) : ℤ)) := by
      have hq := q_ne_zero
      rw [show (1 : ℤ) - 6 * ((J + 1 : ℕ) : ℤ) = -((6 * J + 5 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast]
      field_simp
      ring
    have c₂ : accFactor q (J + 1) *
        certificate (-(q ^ 2 / (q ^ (6 * J + 1) * (q ^ 2) ^ 3))) (q ^ 2) M ∈ ball N := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * (J + 1) ≤ M by omega)
      have hr := ratio_mem_ball (x := -q ^ (1 - 6 * ((J + 1 : ℕ) : ℤ))) (-1) (a := 6 * l + 6)
        (b := 2 * J + 4 * l + 7) (m := 2 * (J + 1) + l) (by omega) (by
          rw [neg_sq, ← zpow_natCast (q ^ _) 2, ← zpow_mul, ← pow_mul, ← zpow_natCast q (2 * _),
            ← zpow_add₀ q_ne_zero, ← zpow_natCast]
          congr 1
          push_cast
          ring) (by
          rw [neg_mul, ← pow_mul, ← zpow_natCast q (2 * _), ← zpow_add₀ q_ne_zero,
            ← zpow_natCast]
          push_cast
          rw [neg_one_mul]
          congr 2
          ring)
      have h := (ball _).neg_mem (mul_mem_ball (reflSummand_mem_ball (J + 1) (2 * (J + 1) + l)) hr)
      rw [hy, certificate]
      convert ball_anti h (show (N : ℤ) ≤ _ by push_cast; rw [abs_of_nonneg (by omega)]; omega)
        using 1
      rw [reflSummand]
      ring
    have hs := reflDiff_shift (x := q ^ (6 * J + 1)) (p := q ^ 2) (pow_ne_zero _ q_ne_zero)
      (pow_ne_zero _ q_ne_zero)
      (fun n => by rw [poch_pos]; exact iota_pochSeries_ne_zero 1 (Nat.succ_ne_zero _) n)
      (by rw [poch_neg]; exact iota_pochSeries_ne_zero (-1) (Nat.succ_ne_zero _) 3)
      (fun n => by
        have h := poch_reflect q_ne_zero (neg_one_sq (R := F)) (3 * (J + 1)) n
        rw [show (1 : ℤ) - 2 * ((3 * (J + 1) : ℕ) : ℤ) = 1 - 6 * ((J + 1 : ℕ) : ℤ) by
          push_cast; ring, neg_one_mul, neg_one_mul, ← hy] at h
        refine left_ne_zero_of_mul (h.trans_ne ?_)
        simp [poch_neg_q_ne_zero, q_ne_zero, zpow_ne_zero]) M
    rw [show q ^ (6 * J + 1) * (q ^ 2) ^ 3 = q ^ (6 * (J + 1) + 1) by ring] at hs c₂
    have h := (ball _).sub_mem ((ball _).sub_mem (ih M (by omega))
      (ball_anti (mul_mem_ball hacc c₁) (by omega : (N : ℤ) ≤ 0 + N))) c₂
    convert h using 1
    rw [accFactor_succ poch_q_ne_zero]
    linear_combination accFactor q J * hs

/-! ### Limits of the reflected sums -/

open scoped PowerSeries.WithPiTopology in
/-- The finite products approximate the Euler products. -/
private theorem euler_approx {k n N : ℕ} (hk : 1 ≤ k) (hn : N ≤ n) :
    X ^ N ∣ 𝔣 k - ∏ i ∈ range n, (1 - X ^ (k * (i + 1))) := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero]
  refine tendsto_nhds_unique (((WithPiTopology.continuous_coeff ℤ m).tendsto _).comp
    (hasProd_qEulerProduct k (by omega)).tendsto_prod_nat) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop n] with l hl
  induction l, hl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [ih, Function.comp_apply, Function.comp_apply, prod_range_succ, mul_sub, mul_one, map_sub,
      coeff_mul_X_pow', ite_eq_right (by nlinarith), sub_zero]

private theorem pochSeries_approx (ε : ℤ) {n N : ℕ} (hn : N ≤ n) :
    X ^ N ∣ pochSeries ε 1 n - pochSeries ε 1 N := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [pochSeries, prod_range_succ, ← pochSeries, mul_sub, mul_one, sub_right_comm]
    exact dvd_sub ih (Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow X (by omega)) _) _)

private theorem evenSeries_mul (n : ℕ) :
    pochSeries (-1) 2 n * ∏ i ∈ range n, (1 - X ^ (2 * (i + 1))) =
      ∏ i ∈ range n, (1 - X ^ (4 * (i + 1))) := by
  rw [pochSeries, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem oddSeries_mul (n : ℕ) :
    pochSeries 1 1 n * pochSeries (-1) 1 n * ∏ i ∈ range n, (1 - X ^ (4 * (i + 1))) =
      ∏ i ∈ range (2 * n), (1 - X ^ (2 * (i + 1))) := by
  induction n with
  | zero => simp [pochSeries]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, prod_range_succ, prod_range_succ _ (2 * n + 1),
      prod_range_succ _ (2 * n), ← ih]
    simp only [pochSeries, prod_range_succ]
    push_cast
    ring

/-- The limit of the products in a reflected term, in terms of Euler products. -/
private theorem products_approx {N n₁ n₂ n₃ : ℕ} (h₁ : N ≤ n₁) (h₂ : N ≤ n₂) (h₃ : N ≤ n₃) :
    X ^ N ∣ 𝔣 2 ^ 2 * pochSeries (-1) 2 n₁ -
      𝔣 4 ^ 2 * (pochSeries 1 1 n₂ * pochSeries (-1) 1 n₃) := by
  let π := Ideal.Quotient.mk (Ideal.span {(X : ℤ⟦X⟧) ^ N})
  have key {a b : ℤ⟦X⟧} : X ^ N ∣ a - b ↔ π a = π b := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have e₁ := congrArg π (evenSeries_mul n₁)
  have e₂ := congrArg π (oddSeries_mul N)
  rw [map_mul, ← key.mp (euler_approx (k := 2) (by decide) h₁),
    ← key.mp (euler_approx (k := 4) (by decide) h₁)] at e₁
  rw [map_mul, map_mul, ← key.mp (euler_approx (k := 4) (by decide) le_rfl),
    ← key.mp (euler_approx (k := 2) (n := 2 * N) (N := N) (by decide) (by omega)),
    ← key.mp (pochSeries_approx 1 h₂), ← key.mp (pochSeries_approx (-1) h₃)] at e₂
  rw [key, map_mul, map_mul, map_mul, map_pow, map_pow]
  linear_combination π (𝔣 2) * e₁ - π (𝔣 4) * e₂

/-- The limit of a reflected term at distance `j` from the centre. -/
private theorem reflSummand_approx {N J m j : ℕ} (hJ : 3 * N ≤ J)
    (hm : m = 2 * J + j ∨ m + j + 1 = 2 * J) :
    ι (𝔣 2 ^ 2) * reflSummand q J m - ι (𝔣 4 ^ 2) * q ^ (3 * j ^ 2 + 3 * j + 1) ∈ ball N := by
  have hq : q ^ (3 * j ^ 2 + 3 * j + 1) ∈ ball (3 * j ^ 2 + 3 * j + 1) := by
    simpa [← zpow_natCast] using zpow_mem_ball (3 * j ^ 2 + 3 * j + 1)
  rcases le_or_gt N j with hj | hj
  · refine (ball _).sub_mem (ball_anti (mul_mem_ball (iota_mem_ball _)
      (reflSummand_mem_ball J m)) ?_) (ball_anti (mul_mem_ball (iota_mem_ball _) hq) ?_)
    · rcases hm with hm | hm
      · rw [abs_of_nonneg (by omega)]
        omega
      · rw [abs_of_nonpos (by omega)]
        omega
    · nlinarith [sq_nonneg (j : ℤ)]
  · have h₁ : m ≤ 3 * J := by omega
    have h₂ : 3 * J ≤ 2 * m + 2 := by omega
    have hd := iota_mem_ball_iff.mpr (products_approx (N := N) (n₁ := m + 1) (n₂ := 3 * J - m)
      (n₃ := 2 * m + 2 - 3 * J) (by omega) (by omega) (by omega))
    have he : 3 * (J : ℤ) ^ 2 + 2 * (m * (m + 1)) + (1 - 6 * J) * (m + 1) +
        ((3 * J - m : ℕ) : ℤ) ^ 2 - ((3 * J - (2 * m + 2) : ℕ) : ℤ) ^ 2 =
        ((3 * j ^ 2 + 3 * j + 1 : ℕ) : ℤ) := by
      rw [Nat.sub_eq_zero_of_le h₂, Nat.cast_sub h₁]
      push_cast
      rcases hm with hm | hm
      · rw [show (m : ℤ) = 2 * J + j by omega]
        ring
      · rw [show (m : ℤ) = 2 * J - j - 1 by omega]
        ring
    have hu : constantCoeff (pochSeries 1 1 (3 * J - m) *
        pochSeries (-1) 1 (2 * m + 2 - 3 * J)) = 1 := by
      simp [constantCoeff_pochSeries]
    have a₁ := iota_pochSeries_ne_zero 1 one_ne_zero (3 * J - m)
    have a₂ := iota_pochSeries_ne_zero (-1) one_ne_zero (2 * m + 2 - 3 * J)
    refine ball_anti (n := 3 * j ^ 2 + 3 * j + 1 + N + 0) ?_ (by nlinarith [sq_nonneg (j : ℤ)])
    convert mul_mem_ball (mul_mem_ball hq hd) (inv_mem_ball hu) using 1
    rw [reflSummand_eq q_ne_zero poch_q_ne_zero poch_neg_q_ne_zero, he, zpow_natCast,
      min_eq_left h₁, Nat.sub_eq_zero_of_le h₁, Nat.sub_eq_zero_of_le h₂, ← two_mul, pow_mul,
      neg_one_sq, one_pow, poch_neg]
    have h0 (ε : ℤ) : pochSeries ε 1 0 = 1 := prod_range_zero _
    simp only [poch_q, poch_neg_q, h0, map_sub, map_mul, map_one, one_mul]
    field_simp

/-- The partial sums of `∑_{j ≥ 0} q^(3 j^2 + 3 j + 1)` approximate `q ψ(q^6)`. -/
private theorem theta_approx {N L : ℕ} (h : N ≤ L) :
    X ^ N ∣ X * expand 6 (by decide) triangularThetaSeries -
      ∑ j ∈ range L, X ^ (3 * j ^ 2 + 3 * j + 1) := by
  have ht (j : ℕ) : j * (j + 1) / 2 * 2 = j * (j + 1) :=
    Nat.div_mul_cancel (Nat.even_mul_succ_self j).two_dvd
  have h1 : X ^ N ∣ triangularThetaSeries - ∑ j ∈ range L, X ^ (j * (j + 1) / 2) := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, sub_eq_zero, triangularThetaSeries, coeff_mk, map_sum]
    simp only [coeff_X_pow]
    rw [sum_boole]
    congr 2
    ext j
    simp only [mem_filter, mem_range, eq_comm (a := m), and_congr_left_iff]
    intro he
    have := ht j
    exact ⟨fun hj => by omega, fun hj => by nlinarith⟩
  obtain ⟨g, hg⟩ := h1
  have e := congrArg (expand 6 (by decide)) hg
  have hs : ∑ j ∈ range L, expand 6 (by decide) ((X : ℤ⟦X⟧) ^ (j * (j + 1) / 2)) =
      ∑ j ∈ range L, X ^ (3 * j ^ 2 + 3 * j) := by
    refine sum_congr rfl fun j _ => ?_
    rw [map_pow, expand_X, ← pow_mul]
    congr 1
    linarith [ht j]
  rw [map_sub, map_sum, hs, map_mul, map_pow, expand_X] at e
  refine ⟨X * (X ^ (5 * N) * expand 6 (by decide) g), ?_⟩
  rw [sum_congr rfl fun j _ => pow_succ' (X : ℤ⟦X⟧) (3 * j ^ 2 + 3 * j), ← mul_sum]
  linear_combination X * e

/-- The limit of the reflected sums. -/
private theorem sum_reflSummand_approx {N J M : ℕ} (hJ : 3 * N ≤ J) (hM : 2 * J + N ≤ M) :
    ι (𝔣 2 ^ 2) * ∑ m ∈ range M, reflSummand q J m - ι (𝔣 4 ^ 2 *
      (2 * (X * expand 6 (by decide) triangularThetaSeries))) ∈ ball N := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * J ≤ M by omega)
  have hθ (L : ℕ) (hL : N ≤ L) : ι (𝔣 4 ^ 2) *
      (ι (X * expand 6 (by decide) triangularThetaSeries) -
        ∑ j ∈ range L, q ^ (3 * j ^ 2 + 3 * j + 1)) ∈ ball N := by
    refine ball_anti (n := 0 + N) ?_ (by simp)
    convert mul_mem_ball (iota_mem_ball (𝔣 4 ^ 2)) (iota_mem_ball_iff.mpr (theta_approx hL))
      using 2
    simp only [map_sub, map_sum, map_pow, ← show ι X = q from rfl]
  have h1 := (ball N).sum_mem fun j (hj : j ∈ range (2 * J)) =>
    reflSummand_approx (m := 2 * J - 1 - j) (j := j) hJ (Or.inr (by have := mem_range.mp hj; omega))
  have h2 := (ball N).sum_mem fun j (_ : j ∈ range L) =>
    reflSummand_approx (m := 2 * J + j) hJ (Or.inl rfl)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_range_reflect (reflSummand q J)] at h1
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h2
  convert (ball N).sub_mem ((ball N).sub_mem ((ball N).add_mem h1 h2) (hθ (2 * J) (by omega)))
    (hθ L (by omega)) using 1
  rw [sum_range_add, map_mul, map_mul, map_ofNat]
  ring

/-! ### The mock theta function -/

/-- The `n`th term of the series that defines `σ`. -/
private noncomputable def sigmaTerm (n : ℕ) : ℤ⟦X⟧ :=
  X ^ ((n + 1) * (n + 2) / 2) * (∏ k ∈ range n, (1 + X ^ (k + 1))) *
    invOfUnit (∏ k ∈ range (n + 1), (1 - X ^ (2 * k + 1))) 1

private theorem sigma_approx (L : ℕ) :
    X ^ L ∣ mockThetaSigma - ∑ n ∈ range L, sigmaTerm n := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero, mockThetaSigma, coeff_mk]
  change coeff m (∑ n ∈ range (m + 1), sigmaTerm n) = _
  rw [map_sum, map_sum]
  refine sum_subset (range_subset_range.mpr hm) fun n _ hn => ?_
  have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self (n + 1)).two_dvd
  rw [mem_range, not_lt] at hn
  rw [sigmaTerm, mul_assoc, coeff_X_pow_mul', ite_eq_right]
  change (n + 1) * (n + 2) / 2 * 2 = _ at h2
  nlinarith

/-- Consecutive terms of `σ` pair up to the terms of the two-variable series at `p = x^2`. -/
private theorem map_sigmaTerm_pair {K : Type*} [Field K] (φ : ℤ⟦X⟧ →+* K) (m : ℕ) :
    φ (sigmaTerm (2 * m)) + φ (sigmaTerm (2 * m + 1)) = summand (φ X) (φ X ^ 2) m := by
  have hD (n : ℕ) : φ (∏ k ∈ range n, (1 - X ^ (2 * k + 1))) = poch (φ X) (φ X ^ 2) n := by
    rw [map_prod, poch]
    refine prod_congr rfl fun i _ => ?_
    rw [map_sub, map_one, map_pow]
    ring
  have hinv (n : ℕ) : poch (φ X) (φ X ^ 2) n *
      φ (invOfUnit (∏ k ∈ range n, (1 - (X : ℤ⟦X⟧) ^ (2 * k + 1))) 1) = 1 := by
    rw [← hD, ← map_mul, mul_invOfUnit _ 1 (by simp [map_prod]), map_one]
  have hne (n : ℕ) : poch (φ X) (φ X ^ 2) n ≠ 0 := left_ne_zero_of_mul_eq_one (hinv n)
  have hN (m : ℕ) : φ (∏ k ∈ range (2 * m), (1 + X ^ (k + 1))) =
      poch (-φ X) (φ X ^ 2) m * poch (-φ X ^ 2) (φ X ^ 2) m := by
    rw [map_prod]
    induction m with
    | zero => simp [poch]
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
        poch_succ, poch_succ, map_add, map_add, map_one, map_pow, map_pow]
      ring
  have hT (n : ℕ) : φ (sigmaTerm n) = φ X ^ ((n + 1) * (n + 2) / 2) *
      φ (∏ k ∈ range n, (1 + X ^ (k + 1))) / poch (φ X) (φ X ^ 2) (n + 1) := by
    rw [sigmaTerm, map_mul, map_mul, map_pow, eq_div_iff (hne _)]
    linear_combination (φ X ^ ((n + 1) * (n + 2) / 2) *
      φ (∏ k ∈ range n, (1 + X ^ (k + 1)))) * hinv (n + 1)
  have e₁ : (2 * m + 1) * (2 * m + 2) / 2 = (2 * m + 1) * (m + 1) :=
    Nat.div_eq_of_eq_mul_left two_pos (by ring)
  have e₂ : (2 * m + 1 + 1) * (2 * m + 1 + 2) / 2 = (m + 1) * (2 * m + 3) :=
    Nat.div_eq_of_eq_mul_left two_pos (by ring)
  have h₁ := hne (2 * m + 1)
  have h₂ := hne (2 * m + 1 + 1)
  rw [poch_succ] at h₂
  have h₃ := right_ne_zero_of_mul h₂
  rw [hT, hT, e₁, e₂, prod_range_succ, map_mul, hN, map_add, map_one, map_pow, summand,
    poch_succ _ _ m, show 2 * m + 2 = 2 * m + 1 + 1 by ring, poch_succ _ _ (2 * m + 1)]
  field_simp
  ring

private theorem map_sum_sigmaTerm {K : Type*} [Field K] (φ : ℤ⟦X⟧ →+* K) (M : ℕ) :
    φ (∑ n ∈ range (2 * M), sigmaTerm n) = partialSum (φ X) (φ X ^ 2) M := by
  induction M with
  | zero => simp [partialSum]
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, map_add, map_add,
      ih, add_assoc, map_sigmaTerm_pair, partialSum, partialSum, sum_range_succ]

/-- The theta product for `σ(q) - σ(-q)`. -/
private theorem sigma_sub_rescale :
    𝔣 2 ^ 2 * (mockThetaSigma - rescale (-1 : ℤ) mockThetaSigma) =
      𝔣 4 ^ 2 * (2 * (X * expand 6 (by decide) triangularThetaSeries)) := by
  suffices h : ∀ N : ℕ, X ^ N ∣ 𝔣 2 ^ 2 * (mockThetaSigma - rescale (-1 : ℤ) mockThetaSigma) -
      𝔣 4 ^ 2 * (2 * (X * expand 6 (by decide) triangularThetaSeries)) by
    ext n
    rw [← sub_eq_zero, ← map_sub]
    exact X_pow_dvd_iff.mp (h (n + 1)) n n.lt_succ_self
  intro N
  obtain ⟨J, hJ⟩ : ∃ J, J = 3 * N := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * J + N := ⟨_, rfl⟩
  have h₁ := reflDiff_sub_mem_ball N J M hM.ge
  have h₂ : accFactor q J * partialSum (q ^ (6 * J + 1)) (q ^ 2) M ∈ ball N := by
    rw [accFactor, poch_neg_q, poch_q, div_eq_mul_inv, ← zpow_natCast]
    refine ball_anti (mul_mem_ball (mul_mem_ball (mul_mem_ball (zpow_mem_ball _)
      (iota_mem_ball _)) (inv_mem_ball (constantCoeff_pochSeries 1 one_ne_zero _)))
      ((ball 0).sum_mem fun m _ => ball_anti (summand_mem_ball J m) (by positivity))) ?_
    rw [hJ]
    push_cast
    nlinarith [sq_nonneg ((N : ℤ) - 1), Int.natCast_nonneg N]
  have h₃ := sum_reflSummand_approx hJ.ge hM.ge
  have h₄ : accFactor q J * partialSum (-(q ^ 2 / q ^ (6 * J + 1))) (q ^ 2) M =
      -∑ m ∈ range M, reflSummand q J m := by
    have hy : -(q ^ 2 / q ^ (6 * J + 1)) = -q ^ (1 - 6 * (J : ℤ)) := by
      have hq := q_ne_zero
      rw [zpow_sub₀ hq, zpow_one, show 6 * (J : ℤ) = ((6 * J : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast]
      field_simp
      ring
    rw [hy, partialSum, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun m _ => (neg_neg _).symm
  have h₅ : reflDiff q (q ^ 2) M = ι (∑ n ∈ range (2 * M), sigmaTerm n -
      rescale (-1 : ℤ) (∑ n ∈ range (2 * M), sigmaTerm n)) := by
    have e₂ := map_sum_sigmaTerm (ι.comp (rescale (-1 : ℤ))) M
    rw [RingHom.comp_apply, RingHom.comp_apply, rescale_neg_one_X, map_neg, neg_sq] at e₂
    rw [map_sub, map_sum_sigmaTerm ι M, e₂, reflDiff, ← q, pow_two,
      mul_div_cancel_right₀ _ q_ne_zero]
  have h₆ : X ^ N ∣ (mockThetaSigma - rescale (-1 : ℤ) mockThetaSigma) -
      (∑ n ∈ range (2 * M), sigmaTerm n -
        rescale (-1 : ℤ) (∑ n ∈ range (2 * M), sigmaTerm n)) := by
    obtain ⟨g, hg⟩ := (pow_dvd_pow (X : ℤ⟦X⟧) (by omega : N ≤ 2 * M)).trans (sigma_approx (2 * M))
    have hg' := congrArg (rescale (-1 : ℤ)) hg
    rw [map_sub, map_mul, map_pow, rescale_neg_one_X, neg_pow] at hg'
    exact ⟨g - (-1) ^ N * rescale (-1 : ℤ) g, by linear_combination hg - hg'⟩
  have h₇ := ball_anti (mul_mem_ball (iota_mem_ball (𝔣 2 ^ 2))
    ((ball N).add_mem (iota_mem_ball_iff.mpr h₆) ((ball N).add_mem h₁ h₂))) (zero_add (N : ℤ)).ge
  rw [← iota_mem_ball_iff]
  convert (ball N).add_mem h₇ h₃ using 1
  rw [h₅, reflDiff, mul_sub (accFactor q J), h₄]
  simp only [map_sub, map_mul]
  ring

/-- The odd part of a power series. -/
private theorem sub_rescale_eq_expand (f : ℤ⟦X⟧) : f - rescale (-1 : ℤ) f =
    2 * (X * expand 2 two_ne_zero (PowerSeries.mk fun n => coeff (2 * n + 1) f)) := by
  ext m
  rw [map_sub, coeff_rescale, two_mul, map_add]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · simp
    · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, coeff_succ_X_mul,
        coeff_expand_of_not_dvd _ _ _ (by omega), show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
      simp
  · rw [coeff_succ_X_mul, coeff_expand_mul, coeff_mk, pow_succ, pow_mul]
    simp

end mockThetaSigma_odd_generatingFunction

open mockThetaSigma_odd_generatingFunction in
/-- **Generating function for the odd-indexed coefficients of $\sigma(q)$.** Let $P_\sigma(n)$
be the coefficient of $q^n$ in the sixth-order mock theta function $\sigma(q)$, and for
$k \ge 1$ let $f_k = \prod_{m \ge 1} (1 - q^{km})$. Then, as integer power series,
$f_1^2 f_3 \sum_{n \ge 0} P_\sigma(2n+1) q^n = f_2^2 f_6^2$, that is,
$\sum_{n \ge 0} P_\sigma(2n+1) q^n = f_2^2 f_6^2 / (f_1^2 f_3)$.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Theorem 5 (`integers-2025-A72-thm-5`). -/
public theorem mockThetaSigma_odd_generatingFunction :
    𝔣 1 ^ 2 * 𝔣 3 * PowerSeries.mk (fun n => coeff (2 * n + 1) mockThetaSigma) =
      𝔣 2 ^ 2 * 𝔣 6 ^ 2 := by
  have h := sigma_sub_rescale
  rw [sub_rescale_eq_expand] at h
  have hψ := congrArg (expand 6 (by decide)) triangularThetaSeries_mul_pentagonal
  rw [← qEulerProduct_eq_expand 2 two_ne_zero, ← qEulerProduct_one, map_mul, map_pow,
    expand_qEulerProduct 6 1 (by decide) one_ne_zero,
    expand_qEulerProduct 6 2 (by decide) two_ne_zero] at hψ
  have h0 : (2 : ℤ⟦X⟧) ≠ 0 := fun h0 => by
    have h1 := congrArg constantCoeff h0
    rw [map_ofNat, map_zero] at h1
    exact two_ne_zero h1
  have h2 : 𝔣 2 ^ 2 * expand 2 two_ne_zero
      (PowerSeries.mk fun n => coeff (2 * n + 1) mockThetaSigma) =
      𝔣 4 ^ 2 * expand 6 (by decide) triangularThetaSeries :=
    mul_left_cancel₀ (mul_ne_zero h0 X_ne_zero) (by linear_combination h)
  have h3 : expand 2 two_ne_zero (𝔣 1 ^ 2 * 𝔣 3 *
      PowerSeries.mk (fun n => coeff (2 * n + 1) mockThetaSigma)) =
      expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 6 ^ 2) := by
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 3 two_ne_zero three_ne_zero,
      expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
      expand_qEulerProduct 2 6 two_ne_zero (by decide)]
    linear_combination 𝔣 6 * h2 + 𝔣 4 ^ 2 * hψ
  ext n
  simpa only [coeff_expand_mul] using congrArg (coeff (2 * n)) h3

end MetaMathlibExt
