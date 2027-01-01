/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.RandomResidues
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-!
# Joint survival through large prime moduli

The local fraction at a prime differs from the independent-point prediction
by a quadratic error, except when some difference is divisible by the prime.
The number of such primes is controlled by the size and diameter of the set.
-/

open Finset Real
open scoped BigOperators

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

private def collisions (T : Finset ℕ) : Finset ℕ :=
  (T ×ˢ T).biUnion fun t => (t.1 - t.2).primeFactors

private lemma collision_size {Y : ℕ} (T : Finset ℕ) (hT : ∀ t ∈ T, t ≤ Y) :
    ((collisions T).card : ℝ) ≤ (T.card : ℝ) ^ 2 * (log Y / log 2) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h (n : ℕ) (hn : n ≤ Y) : (n.primeFactors.card : ℝ) ≤ log Y / log 2 := by
    by_cases hn' : n = 0
    · simp only [hn', Nat.primeFactors_zero, card_empty, Nat.cast_zero]
      exact div_nonneg (log_natCast_nonneg _) hl.le
    have hd : 2 ^ n.primeFactors.card ≤ Y := calc
      _ = ∏ _p ∈ n.primeFactors, 2 := (prod_const ..).symm
      _ ≤ ∏ p ∈ n.primeFactors, p :=
        prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn') (Nat.prod_primeFactors_dvd _)
      _ ≤ Y := hn
    rw [le_div_iff₀ hl, ← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hd)
  refine (Nat.cast_le (α := ℝ) |>.mpr (card_biUnion_le (s := T ×ˢ T)
    (t := fun t => (t.1 - t.2).primeFactors))).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (log Y / log 2) (fun t ht =>
    h _ ((Nat.sub_le _ _).trans (hT _ (mem_product.mp ht).1)))).trans_eq ?_
  simp [sq]

private lemma collision_free {T : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hc : p ∉ collisions T) : (T.image (· % p)).card = T.card := by
  apply card_image_iff.mpr
  have h (m n : ℕ) (hm : m ∈ T) (hn : n ∈ T) (hlt : n < m) (he : m % p = n % p) :
      False := by
    have hd : p ∣ m - n := (Nat.modEq_iff_dvd' hlt.le).mp (show n ≡ m [MOD p] from he.symm)
    exact hc (mem_biUnion.mpr ⟨(m, n), mem_product.mpr ⟨hm, hn⟩,
      Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.sub_ne_zero_of_lt hlt⟩⟩)
  intro m hm n hn he
  exact le_antisymm (le_of_not_gt (fun h' => h m n hm hn h' he))
    (le_of_not_gt (fun h' => h n m hn hm h' he.symm))

private lemma log_fraction {x : ℝ} (hu : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ log (1 - x) ∧ log (1 - x) ≤ -x := by
  have hp : 0 < 1 - x := by linarith
  refine ⟨le_trans ?_ (one_sub_inv_le_log_of_pos hp), by linarith [log_le_sub_one_of_pos hp]⟩
  rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg x)]

private lemma local_error {k p w : ℕ} (T : Finset ℕ) (ht : T.card ≤ k)
    (hp : p.Prime) (hw : 0 < w) (hl : w < p) (hk : 2 * k ≤ w) :
    let t := (T.card : ℝ)
    let d := ((T.image (· % p)).card : ℝ)
    |log (1 - d / p) - t * log (1 - 1 / (p : ℝ))| ≤
      2 * ((k : ℝ) ^ 2 + k) * (1 / (p : ℝ) ^ 2) +
        if p ∈ collisions T then (k : ℝ) / w else 0 := by
  intro t d
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp₂ : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hw' : 0 < (w : ℝ) := by positivity
  have ht' : t ≤ k := Nat.cast_le.mpr ht
  have hd : d ≤ t := Nat.cast_le.mpr card_image_le
  have hd' : 0 ≤ d := Nat.cast_nonneg _
  have ht₀ : 0 ≤ t := Nat.cast_nonneg _
  have hkp : 2 * (k : ℝ) ≤ p := by exact_mod_cast hk.trans hl.le
  have h₁ := log_fraction (x := d / p) (by rw [div_le_iff₀ hp']; linarith)
  have h₂ := log_fraction (x := 1 / (p : ℝ)) (by rw [div_le_iff₀ hp']; linarith)
  have h₃ : t / p - d / p ≤ if p ∈ collisions T then (k : ℝ) / w else 0 := by
    split
    · exact (sub_le_self _ (by positivity)).trans
        (by gcongr)
    · rename_i h
      simp [d, t, collision_free hp h]
  have h₄ : (d / p) ^ 2 ≤ (k : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by
    rw [div_pow, mul_one_div]
    gcongr
    exact hd.trans ht'
  have h₅ : t * (1 / (p : ℝ)) ^ 2 ≤ (k : ℝ) * (1 / (p : ℝ) ^ 2) := by
    rw [div_pow, one_pow]
    gcongr
  have h₆ : d / p ≤ t / p := by gcongr
  have h₇ : 0 ≤ if p ∈ collisions T then (k : ℝ) / w else 0 := by split <;> positivity
  rw [abs_le]
  obtain ⟨h₁a, h₁b⟩ := h₁
  have h₂a := mul_le_mul_of_nonneg_left h₂.1 ht₀
  have h₂b := mul_le_mul_of_nonneg_left h₂.2 ht₀
  simp only [div_eq_mul_inv] at h₁a h₁b h₂a h₂b h₃ h₄ h₅ h₆ h₇ ⊢
  constructor <;> linarith [show 0 ≤ (d * (p : ℝ)⁻¹) ^ 2 by positivity,
    show 0 ≤ t * (1 * (p : ℝ)⁻¹) ^ 2 by positivity]

/-- Let `S` consist of primes above `w > 0`, with `2 k ≤ w`, and let `T` contain at most `k`
points in `[0,Y]` and no others. Assume `ε ≤ 1` and
`2 (k² + k) (∑ p ∈ S, 1/p²) + k² (log Y / log 2) (k/w) ≤ ε/2`.
Then the probability that a uniform draw on `S` avoids `T` differs from `survival S ^ |T|`
by at most `ε` times that quantity. -/
public theorem joint_survival {S T : Finset ℕ} {w k Y : ℕ} {ε : ℝ}
    (hS : ∀ p ∈ S, p.Prime ∧ w < p) (hw : 0 < w) (hk : 2 * k ≤ w)
    (ht : T.card ≤ k) (hT : ∀ t ∈ T, t ≤ Y) (hε : ε ≤ 1)
    (hs : 2 * ((k : ℝ) ^ 2 + k) * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) +
      (k : ℝ) ^ 2 * (log Y / log 2) * (k / (w : ℝ)) ≤ ε / 2) :
    |(𝔼 a : Draw S, avoids a T) - survival S ^ T.card| ≤ ε * survival S ^ T.card := by
  let f (p : ℕ) := 1 - (T.image (· % p)).card / (p : ℝ)
  let g (p : ℕ) := 1 - 1 / (p : ℝ)
  have hf (p : ℕ) (hp : p ∈ S) : 0 < f p := by
    have h := hS p hp
    have h' : 0 < (p : ℝ) := by exact_mod_cast h.1.pos
    refine sub_pos.mpr ((div_lt_one h').mpr (Nat.cast_lt.mpr ?_))
    exact lt_of_le_of_lt (card_image_le.trans ht) (by omega)
  have hg (p : ℕ) (hp : p ∈ S) : 0 < g p := by
    have h : 1 < (p : ℝ) := by exact_mod_cast (hS p hp).1.one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)
  have ho : 0 < ∏ p ∈ S, f p := prod_pos hf
  have hσ : 0 < survival S := prod_pos hg
  have hE : (𝔼 a : Draw S, avoids a T) = ∏ p ∈ S, f p :=
    expect_avoids (fun p hp => (hS p hp).1.pos) _
  rw [hE]
  have hl : |log (∏ p ∈ S, f p) - log (survival S ^ T.card)| ≤ ε / 2 := by
    change |log (∏ p ∈ S, f p) - log ((∏ p ∈ S, g p) ^ T.card)| ≤ _
    rw [log_pow, log_prod (fun p hp => (hf p hp).ne'), log_prod (fun p hp => (hg p hp).ne'),
      mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine (sum_le_sum (fun p hp => local_error T ht (hS p hp).1 hw (hS p hp).2 hk)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))) hs
    refine le_trans (b := ((collisions T).card : ℝ)) ?_ ((collision_size T hT).trans ?_)
    · exact Nat.cast_le.mpr (card_le_card (fun p hp => (mem_filter.mp hp).2))
    · have h₂ : 0 < log 2 := log_pos (by norm_num)
      have hy := log_natCast_nonneg Y
      gcongr
  have he := (abs_exp_sub_one_le (hl.trans (by linarith))).trans
    (show 2 * |log (∏ p ∈ S, f p) - log (survival S ^ T.card)| ≤ ε by linarith)
  rw [exp_sub, exp_log ho, exp_log (by positivity : 0 < survival S ^ T.card)] at he
  have ht' : 0 < survival S ^ T.card := by positivity
  rw [div_sub_one ht'.ne', abs_div, abs_of_pos ht', div_le_iff₀ ht'] at he
  exact he

end

end MathlibExt.NumberTheory.GapCover
