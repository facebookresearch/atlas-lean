/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareInterval.Costs
import MathlibExt.NumberTheory.SquareInterval.Base
import MathlibExt.NumberTheory.SquareInterval.Envelope
import MathlibExt.NumberTheory.SquareInterval.Squares
import MathlibExt.NumberTheory.SquareInterval.Tail
import MathlibExt.NumberTheory.SquareInterval.Transfer
import MathlibExt.NumberTheory.SquareInterval.Uniform
import MathlibExt.NumberTheory.SquareInterval.Weights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the weighted sieve bounds

The prime `p` advances the normalized reciprocal-density coordinate from `x` to `y`,
where `(y - x) / y = 1 / p`. The envelope estimate is therefore paid for by a difference
of a bounded increasing function. Summing these differences gives an estimate independent
of how many primes occur in the sum.
-/

namespace Nat.SquareInterval

open Finset

private lemma active_info
    (hprod : ∀ n : ℕ, 10 ≤ n → (n + 1).Prime →
      0.518 ≤ density n * Real.log (n + 1 : ℝ) ∧ density n * Real.log (n + 1 : ℝ) ≤ 0.585)
    {k B p : ℕ} {L : ℝ} (hl : 0 < L) (hk : 89 ≤ k)
    (hkl : 0.13 * L ≤ height k) (hp : p ∈ active L k B) :
    p.Prime ∧ 89 ≤ p ∧ 0.115 * L ≤ Real.log p ∧ Real.log p < 0.84 * L := by
  obtain ⟨hpr, hkp, hpL⟩ := mem_filter.mp hp
  have h := prime_of_mem_primesLE hpr
  have he := (log_vs_height h (by omega) hprod).1
  refine ⟨h, by omega, ?_, hpL⟩
  linarith [height_mono (by omega : k ≤ p - 1)]

private lemma prime_charge
    (hprod : ∀ n : ℕ, 10 ≤ n → (n + 1).Prime →
      0.518 ≤ density n * Real.log (n + 1 : ℝ) ∧ density n * Real.log (n + 1 : ℝ) ≤ 0.585)
    {k B p : ℕ} {a h L : ℝ} (ha : 0 ≤ a) (hh : 1 < h)
    (hl : L = Real.log h) (hk : 89 ≤ k) (hkl : 0.13 * L ≤ height k)
    (hku : height k ≤ 0.132 * L) (hp : p ∈ active L k B)
    (F : ℝ → ℝ) (hF : ∀ x y : ℝ, 0.13 ≤ x → x < 0.95 → x ≤ y → y ≤ x * 89 / 88 →
      env x * ((y - x) / y) ≤ F y - F x) :
    wt L p * (#{m ∈ rough a h k | p ∣ m} : ℝ) ≤
      h * density k * (F (height p / L) - F (height (p - 1) / L)) := by
  have hL : 0 < L := hl.symm ▸ Real.log_pos hh
  obtain ⟨hpr, h89, _, hlog⟩ := active_info hprod hL hk hkl hp
  have hkp := (mem_filter.mp hp).2.1
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
  have hp89 : (89 : ℝ) ≤ p := by exact_mod_cast h89
  let x := height (p - 1) / L
  let y := height p / L
  have hx : 0.13 ≤ x := (le_div_iff₀ hL).mpr
    (hkl.trans (height_mono (by omega : k ≤ p - 1)))
  have hxl : x * L = height (p - 1) := div_mul_cancel₀ _ hL.ne'
  obtain ⟨hlp, hup⟩ := log_vs_height hpr (by omega) hprod
  rw [← hxl] at hlp hup
  have hx' : x < 0.95 := lt_of_mul_lt_mul_right (by linarith : x * L < 0.95 * L) hL.le
  have hxy : x ≤ y := div_le_div_of_nonneg_right (height_mono (Nat.sub_le _ _)) hL.le
  have hs : y * (1 - 1 / (p : ℝ)) = x := by
    have hp' : p - 1 + 1 = p := by omega
    have he := height_succ_prime (n := p - 1) (by rwa [hp'])
    rw [hp'] at he
    have hne : 0 < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_one hp0]
      linarith
    unfold x y
    rw [he, div_mul_eq_mul_div, div_mul_cancel₀ _ hne.ne']
  have hy0 : 0 < y := by linarith
  have hy : y ≤ x * 89 / 88 := by
    have hi : 1 / (p : ℝ) ≤ 1 / 89 := one_div_le_one_div_of_le (by norm_num) hp89
    linarith [mul_le_mul_of_nonneg_left hi hy0.le]
  have hd : (y - x) / y = 1 / (p : ℝ) := by
    rw [div_eq_iff hy0.ne']
    linarith
  have hf := hF x y hx hx' hxy hy
  rw [hd] at hf
  have hdiv : 1 < h / (p : ℝ) := by
    rw [one_lt_div hp0]
    exact (Real.log_lt_log_iff hp0 (by linarith : 0 < h)).mp (by linarith)
  have hun := uniform_of_height (fun q hq hq' => (log_vs_height hq hq' hprod).2)
    k (by omega) (a / p) (h / p) (by positivity) hdiv
  rw [num_mul a h ha (by linarith) k p hpr hkp]
  have he := weighted_envelope hL (height_pos k) (density_pos k) hdiv hku hup hlp hlog
    (by rw [Real.log_div (by linarith) hp0.ne', hl]) (density_mul_height k) hun
  refine he.trans ?_
  calc
    _ = h * density k * (env x * (1 / (p : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hf (mul_nonneg (by linarith) (density_pos k).le)

private lemma charge_sum
    (hprod : ∀ n : ℕ, 10 ≤ n → (n + 1).Prime →
      0.518 ≤ density n * Real.log (n + 1 : ℝ) ∧ density n * Real.log (n + 1 : ℝ) ≤ 0.585)
    {k B : ℕ} {a h L : ℝ} (ha : 0 ≤ a) (hh : 1 < h)
    (hl : L = Real.log h) (hk : 89 ≤ k) (hkl : 0.13 * L ≤ height k)
    (hku : height k ≤ 0.132 * L) :
    (∑ p ∈ active L k B, wt L p * (#{m ∈ rough a h k | p ∣ m} : ℝ)) ≤
      h * density k * 1.498 := by
  obtain ⟨F, hm, h0, h1, hf⟩ := envelope_potential
  let g (p : ℕ) := F (height (p - 1) / L)
  have hL : 0 < L := hl.symm ▸ Real.log_pos hh
  have hg : Monotone g := fun _ _ hle => hm (div_le_div_of_nonneg_right
    (height_mono (Nat.sub_le_sub_right hle 1)) hL.le)
  have hsub : active L k B ⊆ range (B + 1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_primesLE.mp (mem_filter.mp hp).1).1)
  calc
    _ ≤ ∑ p ∈ active L k B, h * density k * (g (p+1) - g p) := by
      apply sum_le_sum
      intro p hp
      simpa only [g, Nat.add_sub_cancel] using prime_charge hprod ha hh hl hk hkl hku hp F hf
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) (density_pos k).le)
      refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
        sub_nonneg.mpr (hg (Nat.le_succ i)))).trans ?_
      rw [sum_range_sub]
      exact (sub_le_self _ (h0 _)).trans (h1 _)

/-- Assuming the stated prime-product bounds, every interval `(a,a+h]` of logarithmic
length `log h ≥ 37` contained in `[0,h²]` contains an integer with at most three prime
factors counted with multiplicity. Only the integer endpoint `⌊a + h⌋₊` needs to be at most
`h²`, expressed here by an upper bound on its logarithm. -/
public theorem long_interval_of_product
    (hprod : ∀ n : ℕ, 10 ≤ n → (n + 1).Prime →
      0.518 ≤ density n * Real.log (n + 1 : ℝ) ∧ density n * Real.log (n + 1 : ℝ) ≤ 0.585)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 1 < h)
    (hlarge : 37 ≤ Real.log h) (hsize : Real.log (⌊a + h⌋₊ : ℕ) ≤ 2 * Real.log h) :
    ∃ m ∈ Ioc ⌊a⌋₊ ⌊a + h⌋₊, IsAtMostAlmostPrime 3 m := by
  let L := Real.log h
  let B := ⌊a + h⌋₊
  have hl : 0 < L := Real.log_pos hh
  have hlog : ∀ p : ℕ, p.Prime → 11 ≤ p → Real.log p ≤ height (p - 1) :=
    fun _ hp hp' => (log_vs_height hp hp' hprod).2
  obtain ⟨k, hk, hkl, hku⟩ := exists_cutoff hlog L hlarge
  let V := density k
  have hv : 0 < V := density_pos k
  have ht := height_pos k
  have hh0 : 0 < h := by linarith
  have hlo : h * V * (1 - 104 * (0.132 : ℝ) ^ 4) ≤ num a h k := by
    have hr := (div_le_iff₀ hl).mpr hku
    have hp := pow_le_pow_left₀ (div_nonneg ht.le hl.le) hr 4
    apply le_trans _ (uniform_of_height hlog k (by omega) a h ha hh).1
    exact mul_le_mul_of_nonneg_left (by change _ ≤ 1 - 104 * (height k / L) ^ 4; linarith)
      (mul_pos hh0 hv).le
  let R := ∑ p ∈ active L k B, (#{m ∈ Ioc ⌊a⌋₊ ⌊a + h⌋₊ | p ^ 2 ∣ m} : ℝ)
  have hR : L * R ≤ 0.19 * h :=
    squares_bound ha hh rfl hlarge _ (fun _ hp => active_info hprod hl hk hkl hp)
  have hsmall : 0.585 * R ≤ 0.132 * 0.19 * (h * V) := by
    have h1 : 0.585 ≤ V * (0.132 * L) := by
      rw [← density_mul_height k]
      exact mul_le_mul_of_nonneg_left hku hv.le
    have hr0 : 0 ≤ R := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith only [mul_le_mul_of_nonneg_right h1 hr0, mul_le_mul_of_nonneg_left hR hv.le]
  have hcost := charge_sum (B := B) hprod ha hh (show L = Real.log h from rfl) hk hkl hku
  have hgap : h * V * 1.498 + 1.619 * R < 1.619 * num a h k := by
    linarith only [hsmall, hlo, mul_pos hh0 hv]
  obtain ⟨m, hm, h3⟩ := weighted_extract (k := k) ha hh (show L = Real.log h from rfl)
    le_rfl hsize ((_root_.add_le_add hcost le_rfl).trans_lt hgap)
  exact ⟨m, (mem_filter.mp hm).1, h3⟩

end Nat.SquareInterval
