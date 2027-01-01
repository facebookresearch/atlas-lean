/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.VinogradovMeanValue.Budget
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Uniform decoupling bounds

We formulate the estimate for the moment itself. The constant is uniform over all finite
sample spaces, all depths and all arrays, even those with repeated labels. The triangle
inequality gives the starting exponent. In degree one the phase permutations force exact
orthogonality between classes.
-/

open Finset Polynomial
open scoped BigOperators ComplexConjugate

noncomputable section

namespace VinogradovMeanValue

variable {p k a n : ℕ} [Fact p.Prime] {u v C₀ : ℝ}
  {ι Ω : Type} [Fintype Ω] [Nonempty Ω] {t : ι → ℤ} {f : ι → Ω → ℂ} {A T : Finset ι}

/-- At prime `p`, the critical moment of every degree-`k` system at depth `n` on a finite
nonempty sample space is at most `C₀ * p ^ (P k * u * n)` times the square budget raised to
`q k`. -/
@[expose] public def Bound (p : ℕ) [Fact p.Prime] (k n : ℕ) (u C₀ : ℝ) : Prop :=
  ∀ {ι Ω : Type} [Fintype Ω] [Nonempty Ω] (t : ι → ℤ) (f : ι → Ω → ℂ) (A : Finset ι),
    System p k n t f A → moment k f A ≤
      C₀ * (p : ℝ) ^ ((P k : ℝ) * u * n) * budget p k n t f A ^ q k

/-- A single constant at least one gives the degree-`k` bound at prime `p` and exponent `u`
simultaneously at all depths. -/
@[expose] public def Decouples (p : ℕ) [Fact p.Prime] (k : ℕ) (u : ℝ) : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ n, Bound p k n u C₀

/-- Transfer a bound from depth `n - a` to a subset of a system of degree `1 ≤ k < p`
inside one depth-`a` class, for `1 ≤ a ≤ n`, keeping the depth-`n` budget. -/
public lemma Bound.onCap (H : Bound p k (n - a) u C₀) (hk : 1 ≤ k) (hp : k < p)
    (hT : System p k n t f T) (hAT : A ⊆ T) {c : ℤ} (hA : OnCap p a t A c)
    (ha : 1 ≤ a) (han : a ≤ n) :
    moment k f A ≤ C₀ * (p : ℝ) ^ ((P k : ℝ) * u * (n - a : ℕ)) * budget p k n t f A ^ q k := by
  have h := H _ _ _ (hT.restrict hp hAT hA ha han)
  unfold budget at h
  rw [hA.sum_zoom han (square k f) (square_empty hk f)] at h
  exact h

/-- Increasing the exponent preserves a uniform bound. -/
public lemma Decouples.mono (H : Decouples p k u) (huv : u ≤ v) : Decouples p k v := by
  obtain ⟨C₀, hC, h⟩ := H
  refine ⟨C₀, hC, fun n _ _ _ _ t f A hA ↦ (h n t f A hA).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC))
    (pow_nonneg budget_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huv (by positivity)) (by positivity))

omit [Nonempty Ω] in
private lemma triangle {γ : Type} (s : Finset γ) (z : γ → Ω → ℂ) {r : ℕ} (hr : 1 ≤ r) :
    (𝔼 w, ‖∑ i ∈ s, z i w‖ ^ r) ^ (1 / (r : ℝ)) ≤
      ∑ i ∈ s, (𝔼 w, ‖z i w‖ ^ r) ^ (1 / (r : ℝ)) := by
  classical
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hx : 0 < 1 / (r : ℝ) := by positivity
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, norm_zero, zero_pow (show r ≠ 0 by omega), expect_const_zero,
      Real.zero_rpow hx.ne', le_refl]
  | @insert i s hi ih =>
    let g w := ∑ j ∈ s, z j w
    simp only [sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    refine le_trans (Real.rpow_le_rpow (expect_nonneg fun _ _ ↦ by positivity)
      (expect_le_expect fun w _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (z i w) (g w)) r) hx.le) ?_
    have h := Real.Lp_add_le_of_nonneg univ hr'
      (fun w _ ↦ norm_nonneg (z i w)) (fun w _ ↦ norm_nonneg (g w))
    simp only [Real.rpow_natCast] at h
    simp only [expect_eq_sum_div_card]
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity), ← add_div]
    exact div_le_div_of_nonneg_right h (by positivity)

/-- For positive degree and prime `p` the triangle inequality and Cauchy give a uniform
bound with exponent `1 / 2`. -/
public theorem decouples_half (p : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    Decouples p k (1 / 2) := by
  refine ⟨1, le_rfl, fun n ι Ω _ _ t f A _ ↦ ?_⟩
  have hP : 0 < P k := Nat.mul_pos hk (Nat.succ_pos k)
  let F (r : ZMod (p ^ n)) := total f (cap p n t A r)
  let N (r : ZMod (p ^ n)) := moment k f (cap p n t A r) ^ (1 / (P k : ℝ))
  have ht : moment k f A ^ (1 / (P k : ℝ)) ≤ ∑ r, N r := by
    simpa only [N, moment, F, sum_total] using triangle univ F hP
  have hN (r : ZMod (p ^ n)) : N r ^ 2 = square k f (cap p n t A r) := by
    unfold N square
    rw [← Real.rpow_mul_natCast moment_nonneg]
    congr 1
    push_cast
    ring
  have hs : (moment k f A ^ (1 / (P k : ℝ))) ^ 2 ≤ (p : ℝ) ^ n * budget p k n t f A := by
    refine (pow_le_pow_left₀ (Real.rpow_nonneg moment_nonneg _) ht 2).trans ?_
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ,
      ZMod.card, Nat.cast_pow, hN, budget] using sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ 1) N
  have h := pow_le_pow_left₀ (sq_nonneg _) hs (q k)
  rw [← pow_mul, two_q, one_div, Real.rpow_inv_natCast_pow moment_nonneg hP.ne', mul_pow,
    ← pow_mul] at h
  rw [one_mul, show (P k : ℝ) * (1 / 2) * n = ((n * q k : ℕ) : ℝ) by
    rw [← two_q]; push_cast; ring, Real.rpow_natCast]
  exact h

private lemma lift_separates {Q : ℤ[X]} (hQ : Q.map (Int.castRingHom (ZMod p)) = X)
    {x y : ℤ} (h : phase p n (Q.eval x) = phase p n (Q.eval y)) :
    (x : ZMod (p ^ n)) = y := by
  have hd : C (p : ℤ) ∣ Q - X := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hz : (Q - X).map (Int.castRingHom (ZMod p)) = 0 := by simp [hQ]
    simpa only [coeff_map, Int.coe_castRingHom, coeff_zero] using
      congrArg (fun R : (ZMod p)[X] ↦ R.coeff i) hz
  obtain ⟨R, hR⟩ := hd
  obtain ⟨z, hz⟩ := sub_dvd_eval_sub x y R
  rw [same_cap]
  apply (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).pow_dvd_of_dvd_mul_right n
    (b := 1 + (p : ℤ) * z)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  rw [phase_eq_iff, sub_eq_iff_eq_add.mp hR, eval_add, eval_add, eval_mul, eval_mul,
    eval_C, eval_C, eval_X, eval_X] at h
  convert h using 1
  linear_combination -(p : ℤ) * hz

omit [Nonempty Ω] in
private lemma cross_zero (H : System p 1 n t f A) {i j : ι} (hi : i ∈ A) (hj : j ∈ A)
    (hne : (t i : ZMod (p ^ n)) ≠ t j) : (𝔼 w, f i w * conj (f j w)) = 0 := by
  obtain ⟨Q, h, hQ⟩ := H X (by simp)
  rw [one_mul] at h
  obtain ⟨σ, z, hz, hσ⟩ := h
  let u := z * phase p n (Q.eval (t i))
  let v := z * phase p n (Q.eval (t j))
  have hv : v * conj v = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [v, hz]
  have he : u * (𝔼 w, f i w * conj (f j w)) = v * (𝔼 w, f i w * conj (f j w)) := by
    rw [mul_expect, mul_expect]
    refine Fintype.expect_equiv σ _ _ fun w ↦ ?_
    rw [hσ i hi, hσ j hj, map_mul]
    change u * _ = v * (u * _ * (conj v * _))
    linear_combination -u * f i w * conj (f j w) * hv
  by_contra hn
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
  exact hne (lift_separates hQ (mul_left_cancel₀ hz' (mul_right_cancel₀ hn he)))

omit [Nonempty Ω] in
private lemma degree_one (H : System p 1 n t f A) : moment 1 f A = budget p 1 n t f A := by
  let F (r : ZMod (p ^ n)) := total f (cap p n t A r)
  have hc {r s : ZMod (p ^ n)} (hne : s ≠ r) : (𝔼 w, F r w * conj (F s w)) = 0 := by
    simp only [F, total, map_sum, sum_mul_sum, expect_sum_comm]
    refine sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦
      cross_zero H (cap_subset _ hi) (cap_subset _ hj) ?_
    rw [(mem_filter.mp hi).2, (mem_filter.mp hj).2]
    exact hne.symm
  have he (B : Finset ι) : (moment 1 f B : ℂ) =
      𝔼 w, total f B w * conj (total f B w) := by
    simp only [moment, show P 1 = 2 by rfl, Complex.ofReal_expect, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  have hsq (B : Finset ι) : square 1 f B = moment 1 f B := by
    simpa only [show q 1 = 1 by rfl, pow_one] using square_pow (k := 1) (f := f) (A := B) le_rfl
  simp only [budget, hsq, Complex.ofReal_sum, he]
  conv_lhs => simp only [← sum_total p n t f A, map_sum, sum_mul_sum, expect_sum_comm]
  exact sum_congr rfl fun r _ ↦ sum_eq_single r (fun _ _ hs ↦ hc hs) (by simp)

/-- Degree one admits every nonnegative exponent at each prime `p`. -/
public theorem decouples_one (p : ℕ) [Fact p.Prime] (hu : 0 ≤ u) : Decouples p 1 u := by
  apply Decouples.mono (u := 0) _ hu
  refine ⟨1, le_rfl, fun n _ _ _ _ t f A H ↦ ?_⟩
  simpa only [mul_zero, zero_mul, Real.rpow_zero, one_mul, show q 1 = 1 by rfl, pow_one]
    using (show moment 1 f A ≤ budget p 1 n t f A from (degree_one H).le)

end VinogradovMeanValue
