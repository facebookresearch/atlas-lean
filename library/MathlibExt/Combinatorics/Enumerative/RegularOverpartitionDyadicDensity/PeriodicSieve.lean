/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simple prime factors and natural density

The indicator for a prime occurring once is the difference of two divisibility
indicators. Counting multiples gives their limiting means, and coprimality gives
the pairwise moments. A second-moment bound then controls the exceptional indices.
All averages include zero and divide by the upper endpoint.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open Filter Finset
open scoped Topology

private noncomputable def avg (X : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ n ∈ range (X + 1), f n) / X
  map_add' f g := by simp only [Pi.add_apply, sum_add_distrib, add_div]
  map_smul' r f := by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc,
    RingHom.id_apply]

private noncomputable def multiple (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

private theorem avg_multiple (d : ℕ) :
    Tendsto (fun X => avg X (multiple d)) atTop (𝓝 (1 / (d : ℝ))) := by
  have h := (tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ 1 / (d : ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := h.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at ht
  refine ht.congr fun X => ?_
  change ↑⌊1 / (d : ℝ) * X⌋₊ / (X : ℝ) + 1 / X =
    (∑ n ∈ range (X + 1), multiple d n) / X
  rw [one_div, inv_mul_eq_div, Nat.floor_div_natCast, Nat.floor_natCast, ← add_div, sum_range_succ']
  simp only [multiple, sum_boole, Nat.card_multiples, dvd_zero, ite_true]

private theorem avg_one : Tendsto (fun X => avg X 1) atTop (𝓝 1) := by
  have he : multiple 1 = 1 := by ext; simp [multiple]
  simpa only [he, Nat.cast_one, div_one] using avg_multiple 1

private noncomputable def once (p : ℕ) : ℕ → ℝ := multiple p - multiple (p ^ 2)
private noncomputable def rate (p : ℕ) : ℝ := 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2

private theorem once_apply (p n : ℕ) : once p n = if p ∣ n ∧ ¬p ^ 2 ∣ n then 1 else 0 := by
  by_cases h : p ^ 2 ∣ n
  · have hd := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h
    simp [once, multiple, h, hd]
  · simp [once, multiple, h]

private theorem avg_once (p : ℕ) : Tendsto (fun X => avg X (once p)) atTop (𝓝 (rate p)) := by
  rw [rate, ← Nat.cast_pow]
  simpa only [once, map_sub] using (avg_multiple p).sub (avg_multiple (p ^ 2))

private theorem multiple_mul {p q : ℕ} (h : p.Coprime q) :
    multiple p * multiple q = multiple (p * q) := by
  funext n
  have he : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
    ⟨fun hn => ⟨dvd_trans (dvd_mul_right _ _) hn, dvd_trans (dvd_mul_left _ _) hn⟩,
      fun hn => h.mul_dvd_of_dvd_of_dvd hn.1 hn.2⟩
  simp only [Pi.mul_apply, multiple, he]
  split_ifs <;> simp_all

private theorem avg_pair {p q : ℕ} (h : p.Coprime q) :
    Tendsto (fun X => avg X (once p * once q)) atTop (𝓝 (rate p * rate q)) := by
  have ht := ((avg_multiple (p * q)).sub (avg_multiple (p ^ 2 * q))).sub
    ((avg_multiple (p * q ^ 2)).sub (avg_multiple (p ^ 2 * q ^ 2)))
  simp only [once, sub_mul, mul_sub, multiple_mul h, multiple_mul (h.pow_right 2),
    multiple_mul (h.pow_left 2), multiple_mul ((h.pow_left 2).pow_right 2), map_sub]
  simpa only [rate, sub_mul, mul_sub, Nat.cast_mul, one_div, mul_inv, ← Nat.cast_pow] using ht

private noncomputable def centered (p : ℕ) : ℕ → ℝ := once p - rate p • (1 : ℕ → ℝ)

private theorem avg_centered {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    Tendsto (fun X => avg X (centered p * centered q)) atTop
      (𝓝 (if q = p then rate p - rate p ^ 2 else 0)) := by
  have h : Tendsto (fun X => avg X (once p * once q)) atTop
      (𝓝 (if q = p then rate p else rate p * rate q)) := by
    split
    · subst q
      have he : once p * once p = once p := by
        ext n
        simp only [Pi.mul_apply, once_apply]
        split <;> simp
      rw [he]
      exact avg_once _
    · exact avg_pair ((Nat.coprime_primes hp hq).mpr (Ne.symm ‹q ≠ p›))
  have he : centered p * centered q = once p * once q - rate p • once q -
      rate q • once p + (rate p * rate q) • (1 : ℕ → ℝ) := by
    ext n
    simp only [centered, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul]
    ring
  have ht := ((h.sub ((avg_once q).const_mul (rate p))).sub
    ((avg_once p).const_mul (rate q))).add (avg_one.const_mul (rate p * rate q))
  simp only [he, map_add, map_sub, map_smul, smul_eq_mul]
  convert ht using 2
  split <;> first | subst q; ring | ring

private theorem variance (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    Tendsto (fun X => avg X ((∑ p ∈ P, centered p) ^ 2)) atTop
      (𝓝 (∑ p ∈ P, (rate p - rate p ^ 2))) := by
  have ht := tendsto_finsetSum (f := fun p X => ∑ q ∈ P, avg X (centered p * centered q))
    (a := fun p => rate p - rate p ^ 2) (x := atTop) P (by
      intro p h
      have hq := tendsto_finsetSum (f := fun q X => avg X (centered p * centered q))
        (a := fun q => if q = p then rate p - rate p ^ 2 else 0) P
        (fun q h' => avg_centered (hp p h) (hp q h'))
      simpa only [sum_ite_eq', ite_eq_left h] using hq)
  simpa only [sq, sum_mul_sum, map_sum] using ht

private theorem large_mean (C : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ p.Coprime 6) ∧ C < ∑ p ∈ P, rate p := by
  by_contra! h
  apply not_summable_one_div_on_primes
  apply (summable_nat_add_iff 7).mp
  refine summable_of_sum_le (c := 2 * C) (fun n => ?_) ?_
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split <;> positivity
  intro u
  let s := u.filter fun n => Nat.Prime (n + 7)
  let P := s.image (· + 7)
  have hp : ∀ p ∈ P, Nat.Prime p ∧ p.Coprime 6 := by
    intro p h
    obtain ⟨n, hn, rfl⟩ := mem_image.mp h
    have hpr := (mem_filter.mp hn).2
    exact ⟨hpr, Nat.coprime_of_lt_prime (by decide) (by omega) hpr⟩
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← sum_filter]
  have he : ∑ n ∈ s, 1 / (↑(n + 7) : ℝ) = ∑ p ∈ P, 1 / (p : ℝ) := by
    symm
    exact sum_image (fun i _ j _ hij => Nat.add_right_cancel hij)
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h P hp) (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun p hmem => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hmem).1.two_le
  have h0 : 0 < (p : ℝ) := by linarith
  rw [rate]
  field_simp
  linarith

private theorem avg_mono (X : ℕ) {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) :
    avg X f ≤ avg X g :=
  div_le_div_of_nonneg_right (sum_le_sum fun n _ => h n) (by positivity)

private theorem exceptional_bound {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p ∧ p.Coprime 6)
    (k : ℕ) (hμ : (k : ℝ) < ∑ p ∈ P, rate p) (n : ℕ)
    (h : ¬∃ S : Finset ℕ, k ≤ S.card ∧
      ∀ p ∈ S, Nat.Prime p ∧ p.Coprime 6 ∧ p ∣ n ∧ ¬p ^ 2 ∣ n) :
    ((∑ p ∈ P, rate p) - k) ^ 2 ≤ ((∑ p ∈ P, centered p) n) ^ 2 := by
  let S := P.filter fun p => p ∣ n ∧ ¬p ^ 2 ∣ n
  have hc : (S.card : ℝ) < k := by
    apply Nat.cast_lt.mpr
    by_contra! he
    apply h
    refine ⟨S, he, fun p hps => ?_⟩
    obtain ⟨h1, h2⟩ := mem_filter.mp hps
    exact ⟨(hp _ h1).1, (hp _ h1).2, h2⟩
  have he : (∑ p ∈ P, centered p) n = S.card - ∑ p ∈ P, rate p := by
    rw [Finset.sum_apply]
    simp only [centered, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one, once_apply, sum_sub_distrib, sum_boole, S]
  rw [he, ← neg_sq ((S.card : ℝ) - _), neg_sub]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hμ.le) (sub_le_sub_left hc.le _) _

/-- Suppose a decidable predicate on the naturals holds at every index with at least
`k` distinct prime divisors coprime to six occurring to exponent one, for a fixed
natural `k`. The count of successes on `0,…,X` divided by `X` tends to one. -/
public theorem simple_prime_density (k : ℕ) (R : ℕ → Prop) [DecidablePred R]
    (hR : ∀ n : ℕ, ∀ P : Finset ℕ, k ≤ P.card →
      (∀ p ∈ P, Nat.Prime p ∧ p.Coprime 6 ∧ p ∣ n ∧ ¬p ^ 2 ∣ n) → R n) :
    Tendsto (fun X : ℕ => (((range (X + 1)).filter R).card : ℝ) / X) atTop (𝓝 1) := by
  let f (n : ℕ) : ℝ := if R n then 1 else 0
  suffices Tendsto (fun X => avg X f) atTop (𝓝 1) by
    simpa only [avg, LinearMap.coe_mk, AddHom.coe_mk, f, sum_boole] using this
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨P, hp, hP⟩ := large_mean (max (2 * k : ℝ) (4 / (1 - a)))
    let μ := ∑ p ∈ P, rate p
    let V := ∑ p ∈ P, (rate p - rate p ^ 2)
    let D := (μ - k) ^ 2
    have hk : 2 * (k : ℝ) < μ := (le_max_left _ _).trans_lt hP
    have hε : 4 < μ * (1 - a) :=
      (div_lt_iff₀ (by linarith : 0 < 1 - a)).mp ((le_max_right _ _).trans_lt hP)
    have hk' : (k : ℝ) < μ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hD : 0 < D := pow_pos (sub_pos.mpr hk') _
    have hV : V ≤ μ := sum_le_sum fun p _ => sub_le_self _ (sq_nonneg _)
    have hb : a < 1 - D⁻¹ * V := by
      rw [inv_mul_eq_div, lt_sub_comm, div_lt_iff₀ hD]
      have hμ : 0 < μ := lt_of_le_of_lt (by positivity) hk'
      have hs : μ ^ 2 ≤ 4 * D := by
        dsimp [D]
        nlinarith [mul_nonneg (show 0 ≤ μ - 2 * k by linarith)
          (show 0 ≤ 3 * μ - 2 * k by linarith)]
      nlinarith [mul_lt_mul_of_pos_left hε hμ, mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha.le)]
    have ht := avg_one.sub ((variance P (fun p h => (hp p h).1)).const_mul D⁻¹)
    filter_upwards [ht.eventually (lt_mem_nhds hb)] with X hX
    refine lt_of_lt_of_le hX ?_
    rw [← smul_eq_mul, ← map_smul, ← map_sub]
    refine avg_mono X (fun n => ?_)
    simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, f]
    by_cases h : R n
    · rw [ite_eq_left h]
      exact sub_le_self _ (by positivity)
    rw [ite_eq_right h, sub_nonpos, inv_mul_eq_div, le_div_iff₀ hD, one_mul]
    apply exceptional_bound hp k hk'
    rintro ⟨S, hc, hs⟩
    exact h (hR n S hc hs)
  · filter_upwards [avg_one.eventually (gt_mem_nhds hb)] with X hX
    exact lt_of_le_of_lt (avg_mono X (f := f) (g := 1) (fun n => by
      simp only [f, Pi.one_apply]; split <;> norm_num)) hX

end MetaMathlibExt.RegularOverpartitionDyadicDensity
