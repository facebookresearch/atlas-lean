/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceScales
import Mathlib.Tactic

/-!
# Restriction to primes in one progression

Discarding nonprimes costs at most `1/X` at large scales. To impose a congruence, use
additive character orthogonality. Each character rotates a frequency by a root of unity,
so an infinite order frequency still has infinite order after each rotation.
-/

open Finset Filter
open scoped Topology

namespace MathlibExt.Combinatorics.PrimeWalk
noncomputable section

variable {q : ℕ} {a : ZMod q} {X : ℝ} {z : ℂ}

/-- The mass of order 200 on primes in the specified class. -/
@[expose] public def primeMass (a : ZMod q) (X : ℝ) (n : ℕ) : ℝ :=
  if (n : ZMod q) = a ∧ n.Prime then mass X 200 n else 0

/-- The total prime mass in a single residue class at scale `X`. -/
@[expose] public def classMass (a : ZMod q) (X : ℝ) := ∑' n, primeMass a X n

/-- The limiting mass for a unit class modulo a positive integer `q`. -/
@[expose] public def classLimit (q : ℕ) : ℝ := 1 / 201 / q.totient

/-- For every positive modulus the limiting constant is positive. -/
public lemma classLimit_pos (q : ℕ) [NeZero q] : 0 < classLimit q := by
  have := Nat.totient_pos.mpr (NeZero.pos q)
  unfold classLimit
  positivity

/-- At positive scale the weight on primes in any class is nonnegative. -/
public lemma primeMass_nonneg (hx : 0 < X) (a : ZMod q) (n : ℕ) : 0 ≤ primeMass a X n :=
  ite_nonneg (mass_nonneg hx ..) le_rfl

/-- At positive scale the weight on primes in any class is summable. -/
public lemma summable_primeMass (hx : 0 < X) (a : ZMod q) : Summable (primeMass a X) := by
  apply (summable_mass hx 200).of_nonneg_of_le (primeMass_nonneg hx a)
  intro n
  unfold primeMass
  split
  · exact le_rfl
  exact mass_nonneg hx ..

private lemma discard (a : ZMod q) :
    ∀ᶠ X : ℝ in atTop, ∀ S : Finset ℕ,
      ∑ n ∈ S, |(if (n : ZMod q) = a then mass X 200 n else 0) - primeMass a X n| ≤ X⁻¹ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), exceptional_mass] with X hx h
  intro S
  refine le_trans ?_ (h 200 (S.filter fun n => ¬n.Prime)
    (fun _ hn hp => ((mem_filter.mp hn).2 hp).elim))
  rw [sum_filter]
  apply sum_le_sum
  intro n _
  have hm := mass_nonneg hx 200 n
  by_cases hn : n.Prime
  · simp [primeMass, hn]
  by_cases ha : (n : ZMod q) = a <;> simp [primeMass, ha, hn, abs_of_nonneg hm, hm]

variable [NeZero q]

/-- For a unit residue class modulo a positive integer, the total weight on primes
tends to `1 / (201 φ(q))` at positive infinity. -/
public theorem tendsto_classMass (ha : IsUnit a) :
    Tendsto (classMass a) atTop (𝓝 (classLimit q)) := by
  have ht := tendsto_mass_class ha 200
  have hd : Tendsto (fun X => (∑' n : ℕ, if (n : ZMod q) = a then mass X 200 n else 0) -
      classMass a X) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ), discard a] with X hx h
    have hs : Summable fun n : ℕ => if (n : ZMod q) = a then mass X 200 n else 0 := by
      refine (summable_mass hx 200).of_norm_bounded fun n => ?_
      split <;> simp [abs_of_nonneg (mass_nonneg hx 200 n), mass_nonneg hx 200 n]
    apply le_of_tendsto (hs.hasSum.tendsto_sum_nat.sub
      (summable_primeMass hx a).hasSum.tendsto_sum_nat).norm
    filter_upwards with N
    rw [← sum_sub_distrib]
    exact (norm_sum_le ..).trans (h _)
  have h := ht.sub hd
  norm_num [classLimit] at h ⊢
  exact h

private def restricted (a : ZMod q) (X : ℝ) (z : ℂ) :=
  ∑' n : ℕ, if (n : ZMod q) = a then (mass X 200 n : ℂ) * z ^ n else 0

private lemma orthogonality (hx : 0 < X) (hz : ‖z‖ = 1) (a : ZMod q) :
    (q : ℂ) * restricted a X z =
      ∑ b : ZMod q, ZMod.stdAddChar (-(b * a)) * twist X (z * ZMod.stdAddChar b) := by
  classical
  have hs (b : ZMod q) : Summable fun n => ZMod.stdAddChar (-(b * a)) *
      ((mass X 200 n : ℂ) * (z * ZMod.stdAddChar b) ^ n) :=
    (summable_twist hx (by rw [norm_mul, hz, AddChar.norm_apply, one_mul])).mul_left _
  simp only [restricted, twist, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun b _ => hs b)]
  apply tsum_congr
  intro n
  have he (b : ZMod q) : ZMod.stdAddChar (-(b * a)) *
      ((mass X 200 n : ℂ) * (z * ZMod.stdAddChar b) ^ n) =
      ((mass X 200 n : ℂ) * z ^ n) * ZMod.stdAddChar (b * ((n : ZMod q) - a)) := by
    rw [mul_pow, ← std_power, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [he, ← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  simp only [sub_eq_zero, ZMod.card]
  split <;> simp [mul_comm]


/-- The twisted mass of order 200 restricted to primes in the indicated class. -/
@[expose] public def primeTwist (a : ZMod q) (X : ℝ) (z : ℂ) :=
  ∑' n, (primeMass a X n : ℂ) * z ^ n

omit [NeZero q] in
/-- For a unit complex frequency at positive scale the terms of the twisted prime sum
in any residue class are summable. -/
public lemma summable_primeTwist (hx : 0 < X) (hz : ‖z‖ = 1) (a : ZMod q) :
    Summable fun n => (primeMass a X n : ℂ) * z ^ n := by
  refine (summable_primeMass hx a).of_norm_bounded fun n => ?_
  rw [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (primeMass_nonneg hx ..)]

omit [NeZero q] in
private lemma error_bound (hz : ‖z‖ = 1) (a : ZMod q) :
    ∀ᶠ X : ℝ in atTop, ‖restricted a X z - primeTwist a X z‖ ≤ X⁻¹ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), discard a] with X hx h
  have hs : Summable fun n : ℕ =>
      if (n : ZMod q) = a then (mass X 200 n : ℂ) * z ^ n else 0 := by
    refine (summable_twist hx hz).norm.of_norm_bounded fun n => ?_
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _
  apply le_of_tendsto (hs.hasSum.tendsto_sum_nat.sub
    (summable_primeTwist hx hz a).hasSum.tendsto_sum_nat).norm
  filter_upwards with N
  rw [← sum_sub_distrib]
  refine (norm_sum_le_of_le _ ?_).trans (h (range N))
  intro n _
  rw [← ite_zero_mul, ← mul_sub_right_distrib, norm_mul, norm_pow, hz, one_pow, mul_one]
  by_cases he : (n : ZMod q) = a
  · rw [ite_eq_left he, ite_eq_left he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [ite_eq_right he, ite_eq_right he, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    zero_sub, abs_neg]

private lemma rotate_infinite (hn : ¬ IsOfFinOrder z) (b : ZMod q) :
    ¬ IsOfFinOrder (z * ZMod.stdAddChar b) := by
  rintro h
  obtain ⟨d, hd, he⟩ := h.exists_pow_eq_one
  apply hn
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨d * q, Nat.mul_pos hd (NeZero.pos _), ?_⟩
  have ht := congrArg (· ^ q) he
  rw [← pow_mul, mul_pow, Nat.mul_comm d q, pow_mul _ q, pow_mul _ q, std_root, one_pow,
    mul_one, one_pow] at ht
  rwa [Nat.mul_comm, pow_mul]

private lemma shifted_bound (hz : ‖z‖ = 1) (hn : ¬ IsOfFinOrder z) (a : ZMod q) (K : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∑ i ∈ range K, ‖restricted a (scale i t) z‖ ≤ 3 := by
  have ht : ∀ᶠ t : ℝ in atTop, ∀ b : ZMod q,
      ∑ i ∈ range K, ‖twist (scale i t) (z * ZMod.stdAddChar b)‖ ≤ 3 :=
    eventually_all.mpr fun b => scales_bound (by rw [norm_mul, hz, AddChar.norm_apply, one_mul])
      (rotate_infinite hn b) K
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht] with t ht h
  apply le_of_mul_le_mul_left _ (show 0 < (q : ℝ) by exact_mod_cast NeZero.pos q)
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ range K, ∑ b : ZMod q, ‖twist (scale i t) (z * ZMod.stdAddChar b)‖ := by
      apply sum_le_sum
      intro i _
      rw [← Complex.norm_natCast (n := q), ← norm_mul, orthogonality (by
        unfold scale; positivity) hz]
      exact norm_sum_le_of_le _ fun b _ => by rw [norm_mul, AddChar.norm_apply, one_mul]
    _ ≤ _ := by
      rw [sum_comm]
      have he := sum_le_sum (s := univ) (fun b _ => h b)
      simpa [ZMod.card] using he

/-- For any class modulo a fixed positive integer and any infinite order unit frequency,
the sum of the first `K` norms of the prime twists is eventually at most four, for each
fixed `K`. -/
public theorem progression_bound (hz : ‖z‖ = 1) (hn : ¬ IsOfFinOrder z)
    (a : ZMod q) (K : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∑ i ∈ range K, ‖primeTwist a (scale i t) z‖ ≤ 4 := by
  let ε := ((K : ℝ) + 1)⁻¹
  have ht : ∀ᶠ t : ℝ in atTop, ∀ i ∈ range K,
      ‖restricted a (scale i t) z - primeTwist a (scale i t) z‖ ≤ ε := by
    apply (eventually_all_finset _).mpr
    intro i _
    filter_upwards [(tendsto_scale i).eventually (error_bound hz a),
      (tendsto_scale i).eventually (tendsto_inv_atTop_zero.eventually
        (gt_mem_nhds (show 0 < ε by unfold ε; positivity)))] with t h hε
    exact h.trans hε.le
  filter_upwards [shifted_bound hz hn a K, ht] with t h he
  calc
    _ ≤ ∑ i ∈ range K, (ε + ‖restricted a (scale i t) z‖) := by
      apply sum_le_sum
      intro i hi
      refine (norm_le_norm_sub_add ..).trans (add_le_add ?_ le_rfl)
      rw [norm_sub_rev]
      exact he i hi
    _ ≤ 1 + 3 := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      apply add_le_add _ h
      unfold ε
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    _ = 4 := by norm_num

end
end MathlibExt.Combinatorics.PrimeWalk
