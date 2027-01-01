/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Classes
public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Estimates
public import MathlibExt.NumberTheory.PrimeGapBoundsHypothesesDefs
import Mathlib.Tactic

/-!
# Summed class errors under Elliott–Halberstam

A single application at level `99/100` bounds the unweighted discrepancy sum.
Cauchy–Schwarz and a divisor moment absorb the divisor weights. The correction
for the missing mass in the mean is estimated separately.
-/

namespace MetaMathlibExt.SmoothPrimePairsEH

open Finset Real Filter Topology DirichletPolynomial
open MathlibExt.NumberTheory.PrimeDistribution WantedExt.NumberTheory.Polymath8b

noncomputable section

variable {W N : ℕ}

private theorem eh_sum (h : ElliottHalberstam) (hw : 0 < W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (∑ r ∈ Icc 1 ⌊radius N ^ 2⌋₊, dev N (W * r)) ≤ C * N / log N ^ 3000 := by
  have hq : SubpowerBound (fun x => (level x : ℝ)) (fun x => x ^ (99 / 100 : ℝ)) := by
    intro δ hδ
    apply Asymptotics.IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx' : 0 < x := by linarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact (Nat.floor_le (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_rpow hx hδ.le))
  obtain ⟨C, hc, hC⟩ := h (99 / 100) (by norm_num) (by norm_num) level hq
    ((3000 : ℕ) : ℝ) (by norm_num)
  refine ⟨C, hc, ?_⟩
  filter_upwards [fits W, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hC] with N hf hh
  rw [Real.rpow_natCast] at hh
  apply le_trans _ hh
  change _ ≤ ∑ q ∈ Icc 1 (level N), dev N q
  refine sum_le_sum_of_injOn (fun r => W * r) ?_ ?_ (fun _ _ => le_rfl)
    (fun q _ _ => dev_nonneg N q)
  · exact (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hw h)
  · intro q hq'
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hq'
    exact mem_Icc.mpr ⟨mul_pos hw (mem_Icc.mp hr).1,
      (Nat.mul_le_mul_left W (mem_Icc.mp hr).2).trans hf.1⟩

private theorem weighted_cs (M : ℕ) (D : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hD : ∀ r ∈ Icc 1 M, 0 ≤ D r)
    (ht : ∀ r ∈ Icc 1 M, D r ≤ C * ((r.divisors.card : ℝ) / r)) :
    (∑ r ∈ Icc 1 M, (r.divisors.card : ℝ) ^ 5 * D r) ^ 2 ≤
      (∑ r ∈ Icc 1 M, D r) * (C * (1 + log M) ^ (2 ^ 11 : ℕ)) := by
  let f (r : ℕ) := √(D r)
  let g (r : ℕ) := (r.divisors.card : ℝ) ^ 5 * f r
  have hf (r : ℕ) (hr : r ∈ Icc 1 M) : f r ^ 2 = D r := Real.sq_sqrt (hD r hr)
  have hf' : (∑ r ∈ Icc 1 M, f r ^ 2) = ∑ r ∈ Icc 1 M, D r := sum_congr rfl hf
  have hfg : (∑ r ∈ Icc 1 M, f r * g r) =
      ∑ r ∈ Icc 1 M, (r.divisors.card : ℝ) ^ 5 * D r := by
    apply sum_congr rfl
    intro r hr
    dsimp only [g]
    rw [← hf r hr]
    ring
  have he := sum_mul_sq_le_sq_mul_sq (Icc 1 M) f g
  rw [hfg, hf'] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg hD)
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_divisor_pow_div_le 11 M) hC)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro r hr
  dsimp only [g]
  rw [mul_pow, hf r hr]
  apply (mul_le_mul_of_nonneg_left (ht r hr) (sq_nonneg _)).trans
  exact le_of_eq (by ring)

private theorem log_majorant (hx : 1 < radius N) (hb : 1 + 2 * log (radius N) ≤ log N) :
    0 ≤ 1 + log (⌊radius N ^ 2⌋₊ : ℝ) ∧ 1 + log (⌊radius N ^ 2⌋₊ : ℝ) ≤ log N := by
  have h : 1 ≤ ⌊radius N ^ 2⌋₊ := Nat.floor_pos.mpr (one_le_pow₀ hx.le)
  have h' : (1 : ℝ) ≤ ⌊radius N ^ 2⌋₊ := by exact_mod_cast h
  have hl := log_le_log (by positivity : (0 : ℝ) < ⌊radius N ^ 2⌋₊)
    (Nat.floor_le (sq_nonneg (radius N)))
  rw [log_pow, Nat.cast_ofNat] at hl
  exact ⟨add_nonneg zero_le_one (log_nonneg h'), by linarith⟩

private theorem err_nonneg {X : ℝ} {G : ℕ → ℝ} (hG : ∀ r, 0 ≤ G r) : 0 ≤ totalError X G := by
  exact mul_nonneg (by norm_num) (mul_nonneg (sum_nonneg fun r _ => mul_nonneg
    (by positivity) (hG r)) (by positivity))

private theorem eh_limit (h : ElliottHalberstam) (hw : 0 < W) :
    Tendsto (fun N : ℕ => totalError (radius N) (fun r => dev N (W * r)) / N) atTop (𝓝 0) := by
  obtain ⟨C, hc, hC⟩ := eh_sum h hw
  have ht := ((tendsto_pow_atTop (by decide : (887 : ℕ) ≠ 0)).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_div_atTop
      (169 ^ 2 * 8 * C)
  have ht' := ht.sqrt
  rw [Real.sqrt_zero] at ht'
  apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg
    (err_nonneg fun _ => dev_nonneg ..) (by positivity)) _ ht'
  filter_upwards [hC, log_bounds, fits W, eventually_gt_atTop 0] with N hh hl hf hn
  obtain ⟨hx, hl, h1, h2⟩ := hl
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hlog : 0 < log N := by linarith
  have hlog' := log_pos hx
  let M := ⌊radius N ^ 2⌋₊
  let D (r : ℕ) := dev N (W * r)
  have hD : ∀ r ∈ Icc 1 M, D r ≤ 8 * N * log N * ((r.divisors.card : ℝ) / r) := by
    intro r hr
    have hlt := (Nat.mul_le_mul_left W (mem_Icc.mp hr).2).trans_lt (hf.1.trans_lt hf.2)
    apply (dev_bound hw (mem_Icc.mp hr).1 hlt).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h2 hn'.le]
  have hcs := weighted_cs M D (8 * N * log N) (by positivity) (fun _ _ => dev_nonneg ..) hD
  have hm := log_majorant hx h1
  have hp : (1 + log M) ^ (2 ^ 11 : ℕ) ≤ log N ^ (2048 : ℕ) :=
    pow_le_pow_left₀ hm.1 hm.2 2048
  have hs := hcs.trans (mul_le_mul hh (mul_le_mul_of_nonneg_left hp (by positivity))
    (by positivity) (by positivity))
  apply Real.le_sqrt_of_sq_le
  rw [totalError, div_pow, mul_pow, mul_pow]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hs
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 32) 2)
      (sq_nonneg _) (by positivity)) (by positivity)) (by positivity))
  change _ ≤ 169 ^ 2 * 8 * C / log N ^ (887 : ℕ)
  apply le_of_eq
  field_simp

private theorem correction_limit (hw : 0 < W) :
    Tendsto (fun N : ℕ => totalError (radius N) (fun r => powerLoss N / (W * r).totient) / N)
      atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (log_error_limit (169 * (4 * √2)) 97 (show (1 / 2 : ℝ) < 1 by norm_num))
  · filter_upwards [eventually_gt_atTop 0] with N hn
    have hp : 0 ≤ powerLoss N := (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans
      (nonprime_le hn)
    exact div_nonneg (err_nonneg fun _ => div_nonneg hp (by positivity)) (by positivity)
  filter_upwards [powerLoss_bound, log_bounds, eventually_gt_atTop 0] with N hb hl hn
  obtain ⟨hx, hl, h1, _⟩ := hl
  have hlog : 0 < log N := by linarith
  have hlog' := log_pos hx
  have hm := log_majorant hx h1
  have hp : 0 ≤ powerLoss N := (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans
    (nonprime_le hn)
  let M := ⌊radius N ^ 2⌋₊
  have hs : (∑ r ∈ Icc 1 M,
      (r.divisors.card : ℝ) ^ 5 * (powerLoss N / (W * r).totient)) ≤ powerLoss N * log N ^ 64 := by
    have hu := (sum_divisor_pow_div_le 6 M).trans (pow_le_pow_left₀ hm.1 hm.2 64)
    apply le_trans _ (mul_le_mul_of_nonneg_left hu hp)
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro r hr
    have hr' : 0 < r := (mem_Icc.mp hr).1
    have ht := Nat.totient_pos.mpr (mul_pos hw hr')
    have he : powerLoss N / (W * r).totient ≤ powerLoss N * r.divisors.card / r := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc (powerLoss N)]
      exact mul_le_mul_of_nonneg_left (le_tau_totient hw hr') hp
    apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
    exact le_of_eq (by ring)
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold totalError
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hs'
    (pow_le_pow_left₀ (by positivity) h1 32) (by positivity) (by positivity)) (by norm_num))
  exact le_of_eq (by ring)

/-- For the sieve cutoff `N^(49/100)`, the total ordinary progression error divided by `N`
tends to zero. -/
public theorem counting_limit :
    Tendsto (fun N : ℕ => totalError (radius N) (fun _ => 2) / N) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg
    (err_nonneg fun _ => by norm_num) (by positivity)) _
    (log_error_limit 338 64 (show (98 / 100 : ℝ) < 1 by norm_num))
  filter_upwards [log_bounds] with N hl
  obtain ⟨hx, hl, h1, _⟩ := hl
  have hlog : 0 < log N := by linarith
  have hlog' := log_pos hx
  have hm := log_majorant hx h1
  let M := ⌊radius N ^ 2⌋₊
  have hs : (∑ r ∈ Icc 1 M, (r.divisors.card : ℝ) ^ 5 * 2) ≤
      2 * radius N ^ 2 * log N ^ 32 := by
    have hu := (sum_divisor_pow_div_le 5 M).trans (pow_le_pow_left₀ hm.1 hm.2 32)
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro r hr
    have hr' : 0 < r := (mem_Icc.mp hr).1
    have he := (Nat.le_floor_iff' hr'.ne').mp (mem_Icc.mp hr).2
    calc
      _ = 2 * r * ((r.divisors.card : ℝ) ^ 5 / r) := by field_simp
      _ ≤ _ := by gcongr
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold totalError
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hs
    (pow_le_pow_left₀ (by positivity) h1 32) (by positivity) (by positivity)) (by norm_num))
  rw [radius, ← Real.rpow_mul_natCast (Nat.cast_nonneg N),
    show (49 / 100 : ℝ) * (↑(2 : ℕ)) = 98 / 100 by norm_num]
  exact le_of_eq (by ring)

/-- Under dyadic Elliott–Halberstam, for fixed positive `W` the total error using the full
von Mangoldt mass, divided by `N`, tends to zero at cutoff `N^(49/100)`. -/
public theorem discrepancy_limit (h : ElliottHalberstam) (hw : 0 < W) :
    Tendsto (fun N : ℕ => totalError (radius N) (primeError W N) / N) atTop (𝓝 0) := by
  have hh := (eh_limit h hw).add (correction_limit hw)
  rw [zero_add] at hh
  apply hh.congr
  intro N
  simp only [totalError, primeError, mul_add, sum_add_distrib, add_mul, add_div]

end

end MetaMathlibExt.SmoothPrimePairsEH
