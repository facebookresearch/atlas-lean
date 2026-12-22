/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.LocalRing.PrincipalUnits
public import MathlibExt.RingTheory.DiscreteValuationRing.Hensel
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.LinearCombination

/-!
# `p`-th powers of principal units

Let `R` be a local ring with maximal ideal `𝔪`, `U_n = {u ∈ Rˣ : u - 1 ∈ 𝔪 ^ n}` its principal
units of level `n` (`IsLocalRing.principalUnits R n`; all of `Rˣ` for `n = 0`), `p` a prime and
`(p) ⊆ 𝔪 ^ e`. Raising to the `p`-th power maps
`U_n` into `U_{pn}` when `(p - 1) n ≤ e`, and into `U_{n + e}` when `e ≤ (p - 1) n`, both from
`IsLocalRing.pow_mem_principalUnits`. For a complete discrete valuation ring `B` with `(p) = 𝔪 ^ e`,
the second map is onto when `e < (p - 1) n`: `U_n ^ p = U_{n + e}`.

For a real `v`, with `U_v = U_⌈v⌉₊`, this gives `U_v ^ p ⊆ U_{pv}` if `v ≤ e / (p - 1)`, and
`U_v ^ p = U_{v + e}` if `v > e / (p - 1)`. For the ring of integers of a complete discretely valued
field `K` of characteristic `0` with residue characteristic `p > 0`, `e` is `v_K(p)` and `U_v` is
the group of units `u` with `v_K(u - 1) ≥ v`; these identifications are background, not proved
here.

## Main results

* `IsLocalRing.map_pow_principalUnits_le_mul`: `U_n ^ p ⊆ U_{pn}` for `(p - 1) n ≤ e`.
* `IsLocalRing.map_pow_principalUnits_le_add`: `U_n ^ p ⊆ U_{n + e}` for `e ≤ (p - 1) n`.
* `IsDiscreteValuationRing.exists_pow_eq_of_mem_principalUnits`: in a complete discrete valuation
  ring with `(p) = 𝔪 ^ e` and `e < (p - 1) n`, every `z ∈ U_{n + e}` is `u ^ p` with `u ∈ U_n`.
* `IsDiscreteValuationRing.map_pow_principalUnits_eq`: `U_n ^ p = U_{n + e}` for `e < (p - 1) n`.
* `IsDiscreteValuationRing.pow_principalUnits_properties`: both cases for a real index `v`.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.4.1,
  proof of Proposition 1.85, p. 33, where these facts are used as well known.
-/

@[expose] public section

open IsLocalRing Polynomial

/-- `p * n = (p - 1) * n + n` for `1 ≤ p`. -/
private theorem mul_eq_sub_one_mul_add {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    p * n = (p - 1) * n + n := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

namespace IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- **`U_n ^ p ⊆ U_m` for `m ≤ min (p n) (n + e)`.** Let `R` be a commutative local ring with
maximal ideal `𝔪`, `p` a prime, and `e`, `n`, `m` natural numbers with `(p : R) ∈ 𝔪 ^ e`,
`m ≤ p n` and `m ≤ n + e`. Then the `p`-th power of every principal unit of level `n` is a
principal unit of level `m`. -/
private theorem map_pow_principalUnits_le_of_le {p : ℕ} (hp : p.Prime) {e : ℕ}
    (hpe : (p : R) ∈ maximalIdeal R ^ e) {n m : ℕ} (h₁ : m ≤ p * n) (h₂ : m ≤ n + e) :
    (principalUnits R n).map (powMonoidHom p) ≤ principalUnits R m := by
  rintro _ ⟨u, hu, rfl⟩
  exact principalUnits_antitone (le_min h₁ h₂) (pow_mem_principalUnits hp hpe hu)

/-- **`U_n ^ p ⊆ U_{pn}` for `(p - 1) n ≤ e`.** Let `R` be a local ring with maximal ideal `𝔪`, `p`
a prime with `(p : R) ∈ 𝔪 ^ e`, and `(p - 1) n ≤ e`. Then the `p`-th power of every principal unit
of level `n` is a principal unit of level `p n`. -/
theorem map_pow_principalUnits_le_mul {p : ℕ} (hp : p.Prime) {e : ℕ}
    (hpe : (p : R) ∈ maximalIdeal R ^ e) {n : ℕ} (hn : (p - 1) * n ≤ e) :
    (principalUnits R n).map (powMonoidHom p) ≤ principalUnits R (p * n) := by
  refine map_pow_principalUnits_le_of_le hp hpe le_rfl ?_
  rw [mul_eq_sub_one_mul_add hp.one_lt.le n]
  generalize (p - 1) * n = q at hn ⊢
  omega

/-- **`U_n ^ p ⊆ U_{n + e}` for `e ≤ (p - 1) n`.** Let `R` be a local ring with maximal ideal `𝔪`,
`p` a prime with `(p : R) ∈ 𝔪 ^ e`, and `e ≤ (p - 1) n`. Then the `p`-th power of every principal
unit of level `n` is a principal unit of level `n + e`. -/
theorem map_pow_principalUnits_le_add {p : ℕ} (hp : p.Prime) {e : ℕ}
    (hpe : (p : R) ∈ maximalIdeal R ^ e) {n : ℕ} (hn : e ≤ (p - 1) * n) :
    (principalUnits R n).map (powMonoidHom p) ≤ principalUnits R (n + e) := by
  refine map_pow_principalUnits_le_of_le hp hpe ?_ le_rfl
  rw [mul_eq_sub_one_mul_add hp.one_lt.le n]
  generalize (p - 1) * n = q at hn ⊢
  omega

/-- A unit plus an element of the maximal ideal is a unit. -/
private theorem isUnit_add_of_mem_maximalIdeal {x m : R} (hx : IsUnit x)
    (hm : m ∈ maximalIdeal R) : IsUnit (x + m) := by
  by_contra h
  have h2 := (maximalIdeal R).sub_mem ((mem_maximalIdeal _).mpr h) hm
  rw [add_sub_cancel_right] at h2
  exact (mem_maximalIdeal _).mp h2 hx

end IsLocalRing

/-- `(1 + y) ^ (q + 1) - 1 = (q + 1) y + ∑_{j < q} C(q + 1, j + 2) y ^ (j + 2)`. -/
private theorem one_add_pow_succ_sub_one {B : Type*} [CommRing B] (y : B) (q : ℕ) :
    (1 + y) ^ (q + 1) - 1 = ((q + 1 : ℕ) : B) * y +
      ∑ j ∈ Finset.range q, y ^ (j + 2) * ((q + 1).choose (j + 2) : B) := by
  rw [add_comm (1 : B), add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_add,
    Nat.choose_one_right, pow_one]
  ring

namespace IsDiscreteValuationRing

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]

/-- **`p`-th roots of principal units.** Let `B` be a complete discrete valuation ring with maximal
ideal `𝔪`, `p` a prime with `(p) = 𝔪 ^ e`, and `e < (p - 1) n`. Then every principal unit `z` of
level `n + e` is `u ^ p` for a principal unit `u` of level `n`.

With a uniformizer `π`, `p = π ^ e c` for a unit `c`, `z = 1 + π ^ (n + e) t`, and
`(1 + π ^ n w) ^ p - z = π ^ (n + e) g(w)` for a polynomial `g = c X + ∑_{j ≥ 2} b_j X ^ j - t`
whose coefficients `b_j` lie in `𝔪`; Hensel's lemma
(`Polynomial.exists_isRoot_sub_mem_maximalIdeal_of_isUnit_derivative`) gives a root of `g` near
`t / c`. -/
theorem exists_pow_eq_of_mem_principalUnits [IsAdicComplete (maximalIdeal B) B] {p : ℕ}
    (hp : p.Prime) {e : ℕ} (hpe : Ideal.span {(p : B)} = maximalIdeal B ^ e) {n : ℕ}
    (hn : e < (p - 1) * n) {z : Bˣ} (hz : z ∈ principalUnits B (n + e)) :
    ∃ u ∈ principalUnits B n, u ^ p = z := by
  obtain ⟨π, hπ⟩ := exists_irreducible B
  have hpow : ∀ k : ℕ, maximalIdeal B ^ k = Ideal.span {π ^ k} := fun k => by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hπm : π ∈ maximalIdeal B := by
    rw [hπ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self π
  rw [hpow, Ideal.span_singleton_eq_span_singleton] at hpe
  obtain ⟨c, hc⟩ := hpe.symm
  have hz' := hz
  rw [mem_principalUnits_iff, hpow, Ideal.mem_span_singleton] at hz'
  obtain ⟨t, ht⟩ := hz'
  have hp1 := hp.one_lt
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, mul_zero] at hn
      omega
    · exact h
  have hpq : p - 1 + 1 = p := by omega
  -- the coefficients of `X ^ (j + 2)`
  let b : ℕ → B := fun j => if j + 2 < p then
      (c : B) * ((p.choose (j + 2) / p : ℕ) : B) * π ^ (n * (j + 1))
    else π ^ ((p - 1) * n - e)
  have hb : ∀ j < p - 1,
      π ^ (n + e) * b j = (p.choose (j + 2) : B) * π ^ (n * (j + 2)) := by
    intro j hj
    by_cases hjp : j + 2 < p
    · simp only [b, ite_eq_left hjp]
      have hcast : (p.choose (j + 2) : B) = (p : B) * ((p.choose (j + 2) / p : ℕ) : B) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) hjp)]
      rw [hcast, ← hc]
      ring
    · have hj2 : j + 2 = p := by omega
      simp only [b, ite_eq_right hjp]
      rw [hj2, Nat.choose_self, Nat.cast_one, one_mul, ← pow_add, mul_comm n p,
        mul_eq_sub_one_mul_add hp1.le n]
      congr 1
      generalize (p - 1) * n = q at hn ⊢
      omega
  have hb_mem : ∀ j < p - 1, b j ∈ maximalIdeal B := by
    intro j hj
    by_cases hjp : j + 2 < p
    · simp only [b, ite_eq_left hjp]
      exact Ideal.mul_mem_left _ _
        (Ideal.pow_mem_of_mem _ hπm _ (Nat.mul_pos (by omega) (by omega)))
    · simp only [b, ite_eq_right hjp]
      refine Ideal.pow_mem_of_mem _ hπm _ ?_
      generalize (p - 1) * n = q at hn ⊢
      omega
  set g : B[X] := C (c : B) * X + (∑ j ∈ Finset.range (p - 1), C (b j) * X ^ (j + 2)) - C t
    with hg
  have hgeval : ∀ w : B, π ^ (n + e) * g.eval w = (1 + π ^ n * w) ^ p - z := by
    intro w
    have hexp := one_add_pow_succ_sub_one (π ^ n * w) (p - 1)
    rw [hpq] at hexp
    have hS : π ^ (n + e) * ∑ j ∈ Finset.range (p - 1), b j * w ^ (j + 2) =
        ∑ j ∈ Finset.range (p - 1), (π ^ n * w) ^ (j + 2) * (p.choose (j + 2) : B) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_assoc, hb j (Finset.mem_range.mp hj)]
      ring
    simp only [hg, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_finsetSum, eval_pow]
    linear_combination (-1 : B) * hexp + ht + π ^ n * w * hc + hS
  set a₀ : B := t * ((c⁻¹ : Bˣ) : B) with ha₀
  have hca : (c : B) * a₀ = t := by
    rw [ha₀, mul_comm t, ← mul_assoc, Units.mul_inv, one_mul]
  have hg0 : g.eval a₀ ∈ maximalIdeal B := by
    simp only [hg, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_finsetSum, eval_pow]
    rw [hca, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun j hj =>
      Ideal.mul_mem_right _ _ (hb_mem j (Finset.mem_range.mp hj))
  have hg'0 : IsUnit (g.derivative.eval a₀) := by
    simp only [hg, derivative_sub, derivative_add, derivative_C_mul_X, derivative_C, sub_zero,
      derivative_sum, derivative_C_mul_X_pow, eval_add, eval_C, eval_finsetSum, eval_mul,
      eval_pow, eval_X]
    exact isUnit_add_of_mem_maximalIdeal c.isUnit (Submodule.sum_mem _ fun j hj =>
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (hb_mem j (Finset.mem_range.mp hj))))
  obtain ⟨w, hw, -⟩ := g.exists_isRoot_sub_mem_maximalIdeal_of_isUnit_derivative a₀ hg0 hg'0
  have hroot : (1 + π ^ n * w) ^ p = z := by
    have h := hgeval w
    rw [hw.eq_zero, mul_zero] at h
    exact (sub_eq_zero.mp h.symm)
  obtain ⟨u, hu, hu1⟩ := exists_mem_principalUnits_coe_sub_one_eq hn1 (x := π ^ n * w)
    (by rw [hpow, Ideal.mem_span_singleton]; exact dvd_mul_right _ _)
  refine ⟨u, hu, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, show (u : B) = 1 + π ^ n * w by rw [← hu1]; ring, hroot]

/-- **`U_n ^ p = U_{n + e}` for `e < (p - 1) n`.** Let `B` be a complete discrete valuation ring
with maximal ideal `𝔪`, `p` a prime with `(p) = 𝔪 ^ e`, and `e < (p - 1) n`. Then the `p`-th powers
of the principal units of level `n` are exactly the principal units of level `n + e`. -/
theorem map_pow_principalUnits_eq [IsAdicComplete (maximalIdeal B) B] {p : ℕ} (hp : p.Prime)
    {e : ℕ} (hpe : Ideal.span {(p : B)} = maximalIdeal B ^ e) {n : ℕ} (hn : e < (p - 1) * n) :
    (principalUnits B n).map (powMonoidHom p) = principalUnits B (n + e) := by
  have hmem : (p : B) ∈ maximalIdeal B ^ e := (Ideal.span_singleton_le_iff_mem _).mp hpe.le
  refine le_antisymm (map_pow_principalUnits_le_add hp hmem hn.le) fun z hz => ?_
  obtain ⟨u, hu, rfl⟩ := exists_pow_eq_of_mem_principalUnits hp hpe hn hz
  exact ⟨u, hu, rfl⟩

/-- **`p`-th powers of principal units** (Fontaine–Ouyang, proof of Proposition 1.85). Let `B` be
a complete discrete valuation ring with maximal ideal `𝔪`, `p` a prime with `(p) = 𝔪 ^ e`, and for
a real `v` let `U_v = {u ∈ Bˣ : u - 1 ∈ 𝔪 ^ ⌈v⌉₊}` (`principalUnits B ⌈v⌉₊`). Then
`U_v ^ p ⊆ U_{pv}` if `v ≤ e / (p - 1)`, and `U_v ^ p = U_{v + e}` if `v > e / (p - 1)`.

As background, not proved here: for the ring of integers `B` of a complete discretely valued field
`K` with normalized valuation `v_K`, the hypothesis says `e = v_K(p)`, and `U_v` is the group of
units `u` with `v_K(u - 1) ≥ v`, the form in which Fontaine–Ouyang use these facts. -/
theorem pow_principalUnits_properties [IsAdicComplete (maximalIdeal B) B] {p : ℕ}
    (hp : p.Prime) {e : ℕ} (hpe : Ideal.span {(p : B)} = maximalIdeal B ^ e) (v : ℝ) :
    (v ≤ (e : ℝ) / ((p : ℝ) - 1) →
      (principalUnits B ⌈v⌉₊).map (powMonoidHom p) ≤ principalUnits B ⌈(p : ℝ) * v⌉₊) ∧
    ((e : ℝ) / ((p : ℝ) - 1) < v →
      (principalUnits B ⌈v⌉₊).map (powMonoidHom p) = principalUnits B ⌈v + e⌉₊) := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    rw [sub_pos]
    exact_mod_cast hp.one_lt
  have hmem : (p : B) ∈ maximalIdeal B ^ e := (Ideal.span_singleton_le_iff_mem _).mp hpe.le
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have hv' : ((p : ℝ) - 1) * v ≤ e := by
      rw [le_div_iff₀ hp1] at hv
      linarith
    have hceil := Nat.le_ceil v
    refine map_pow_principalUnits_le_of_le hp hmem (Nat.ceil_le.mpr ?_) (Nat.ceil_le.mpr ?_)
    · push_cast
      exact mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg p)
    · push_cast
      linarith
  · have hv0 : 0 ≤ v := (div_nonneg (Nat.cast_nonneg e) hp1.le).trans hv.le
    rw [Nat.ceil_add_natCast hv0]
    refine map_pow_principalUnits_eq hp hpe ?_
    have h1 : (e : ℝ) < ((p : ℝ) - 1) * v := by
      rw [div_lt_iff₀ hp1] at hv
      linarith
    have h2 : ((p : ℝ) - 1) * v ≤ ((p : ℝ) - 1) * ⌈v⌉₊ :=
      mul_le_mul_of_nonneg_left (Nat.le_ceil v) hp1.le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    have h4 : (e : ℝ) < ((p - 1 : ℕ) : ℝ) * (⌈v⌉₊ : ℝ) := by
      rw [h3]
      linarith
    exact_mod_cast h4

end IsDiscreteValuationRing
