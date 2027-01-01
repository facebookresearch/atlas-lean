/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import MathlibExt.NumberTheory.OneModDivisorDensity.UniformLSeries
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import MathlibExt.NumberTheory.PrimeCounting.PrimeZetaTailBound
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A uniform estimate for prime sums of a nonprincipal character

The Euler product slightly to the right of one controls a sharp cutoff. The logarithmic loss
from removing the smoothing is bounded independently of the character and the cutoff.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Finset Filter Real
open scoped Topology LSeries.notation

private theorem re_le_factor_log {z : ℂ} (hz : ‖z‖ < 1) :
    z.re ≤ log ‖(1 - z)⁻¹‖ + ‖z‖ ^ 2 / 2 := by
  have hn : 1 - z ≠ 0 := sub_ne_zero.mpr (fun e ↦ by simp [← e] at hz)
  have hp : 0 < ‖1 - z‖ := norm_pos_iff.mpr hn
  have h := log_le_sub_one_of_pos (sq_pos_of_pos hp)
  rw [log_pow] at h
  rw [norm_inv, log_inv]
  have he : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    rw [sub_eq_add_neg, Complex.sq_norm, Complex.normSq_add, Complex.normSq_one,
      Complex.normSq_eq_norm_sq, norm_neg, one_mul, Complex.conj_re, Complex.neg_re]
    ring
  rw [he] at h
  norm_num at h
  linarith

private noncomputable def eulerTerm {m : ℕ} (χ : DirichletCharacter ℂ m) (σ : ℝ) (p : ℕ) : ℂ :=
  χ p * (((p : ℝ) ^ (-σ) : ℝ) : ℂ)

private theorem eulerTerm_norm {m p : ℕ} (χ : DirichletCharacter ℂ m) {σ : ℝ}
    (hp : p.Prime) (hσ : 1 ≤ σ) : ‖eulerTerm χ σ p‖ ≤ (p : ℝ)⁻¹ := by
  have hpow : 0 ≤ (p : ℝ) ^ (-σ) := rpow_nonneg (Nat.cast_nonneg _) _
  rw [eulerTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpow]
  apply (mul_le_of_le_one_left hpow (χ.norm_le_one _)).trans
  simpa only [rpow_neg_one] using rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ p) (show -σ ≤ -1 by linarith)

private theorem weighted_re_le {m p : ℕ} (χ : DirichletCharacter ℂ m) {σ : ℝ} (hp : p.Prime)
    (hσ : 1 ≤ σ) : (χ p).re * (p : ℝ) ^ (-σ) ≤
      log ‖(1 - eulerTerm χ σ p)⁻¹‖ + ((p : ℝ) ^ 2)⁻¹ := by
  have hn := eulerTerm_norm χ hp hσ
  have hu := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt : 1 < (p : ℝ))
  have h := re_le_factor_log (hn.trans_lt hu)
  simp only [eulerTerm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] at h
  apply h.trans
  apply add_le_add le_rfl
  change ‖eulerTerm χ σ p‖ ^ 2 / 2 ≤ ((p : ℝ) ^ 2)⁻¹
  rw [← inv_pow]
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg ‖eulerTerm χ σ p‖]

private theorem desmooth_one {m p : ℕ} (χ : DirichletCharacter ℂ m) (hp : p.Prime) {a : ℝ}
    (ha : 0 ≤ a) : (χ p).re / p ≤ (χ p).re * (p : ℝ) ^ (-(1 + a)) + a * (log p / p) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hx : (p : ℝ) ^ (-(1 + a)) = exp (-(a * log p)) / p := by
    rw [show -(1 + a) = -a - 1 by ring, rpow_sub_one hp0.ne', rpow_def_of_pos hp0]
    ring_nf
  rw [hx]
  have hnonneg : 0 ≤ 1 - exp (-(a * log p)) := sub_nonneg.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg ha (log_natCast_nonneg p))))
  have hr := (Complex.re_le_norm (χ p)).trans (χ.norm_le_one p)
  have hmul := mul_le_mul_of_nonneg_right hr hnonneg
  have he := add_one_le_exp (-(a * log p))
  field_simp [hp0.ne']
  nlinarith

private theorem prime_sq_sum_le_one (N : ℕ) : ∑ p ∈ N.primesLE, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  calc
    _ ≤ ∑ n ∈ Ioc 1 N, ((n : ℝ) ^ 2)⁻¹ := sum_le_sum_of_subset_of_nonneg
      (fun p hp ↦ mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_lt, (Nat.mem_primesLE.mp hp).1⟩)
      (fun _ _ _ ↦ by positivity)
    _ ≤ _ := (sum_Ioc_inv_sq_le_sub (α :=
      ℝ) (by decide : 1 ≠ 0) (Nat.one_le_iff_ne_zero.mpr hN)).trans
      (by simp [inv_nonneg.mpr (Nat.cast_nonneg N : 0 ≤ (N : ℝ))])

private theorem sharp_to_smoothed {m : ℕ} (χ : DirichletCharacter ℂ m) {Y a : ℝ} (ha : 0 ≤ a)
    (hY : 3 ≤ Y) (haY : a * log Y = 1) :
    (∑ p ∈ (⌊Y⌋₊).primesLE, (χ p).re / p) ≤
      (∑ p ∈ (⌊Y⌋₊).primesLE, (χ p).re * (p : ℝ) ^ (-(1 + a))) + 8 := by
  have h := sum_le_sum (s := (⌊Y⌋₊).primesLE) fun p hp ↦
    desmooth_one χ (Nat.prime_of_mem_primesLE hp) ha
  rw [sum_add_distrib, ← mul_sum] at h
  apply h.trans
  apply add_le_add le_rfl
  have hle := Nat.sum_primesLE_log_div_le ⌊Y⌋₊
  have hfloor : (0 : ℝ) < ⌊Y⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr (by linarith))
  have hlog := log_le_log hfloor (Nat.floor_le (by linarith : 0 ≤ Y))
  nlinarith [mul_le_mul_of_nonneg_left hle ha, mul_le_mul_of_nonneg_left hlog ha]

private theorem smoothed_tail (s : Finset ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : ∀ p ∈ s, p.Prime ∧ exp (1 / a) < p) : (∑ p ∈ s, (p : ℝ) ^ (-(1 + a))) ≤ 1 := by
  classical
  let S := {p : ℕ | p.Prime ∧ exp (1 / a) < p}
  let f (p : ℕ) := (p : ℝ) ^ (-(1 + a))
  let j : s ↪ S := ⟨fun i ↦ ⟨i.val, hs i i.prop⟩,
    fun i k h ↦ Subtype.ext (congrArg (fun x : S ↦ x.val) h)⟩
  have hsum : Summable (fun x : S ↦ f x.val) := (Real.summable_nat_rpow.mpr
    (show -(1 + a) < -1 by linarith)).subtype _
  calc
    _ = ∑ i ∈ univ.map j, f i.val := by
      rw [sum_map]
      exact (sum_attach s f).symm
    _ ≤ _ := hsum.sum_le_tsum _ (fun _ _ ↦ rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ 1 := (MetaMathlibExt.tsum_rpow_neg_primes_gt_exp_inv_le ha ha1).trans (by norm_num)

private theorem finite_comparison {m : ℕ} (χ : DirichletCharacter ℂ m) {Y a : ℝ} (hY : 3 ≤ Y)
    (ha : 0 < a) (ha1 : a ≤ 1) (haY : a * log Y = 1) (heY : exp (1 / a) = Y)
    {N : ℕ} (hN : ⌊Y⌋₊ ≤ N) :
    (∑ p ∈ (⌊Y⌋₊).primesLE, (χ p).re / p) ≤
      (∑ p ∈ N.primesLE, log ‖(1 - eulerTerm χ (1 + a) p)⁻¹‖) + 10 := by
  let A := (⌊Y⌋₊).primesLE
  let B := N.primesLE
  let f (p : ℕ) := (χ p).re * (p : ℝ) ^ (-(1 + a))
  have hAB : A ⊆ B := Nat.primesLE_mono hN
  have htail := smoothed_tail (B \ A) ha ha1 (fun p hp ↦ by
    obtain ⟨hpB, hpA⟩ := mem_sdiff.mp hp
    have hprime := Nat.prime_of_mem_primesLE hpB
    refine ⟨hprime, ?_⟩
    rw [heY]
    exact lt_of_not_ge (fun hy ↦ hpA (Nat.mem_primesLE.mpr ⟨Nat.le_floor hy, hprime⟩)))
  have hneg : -(∑ p ∈ B \ A, f p) ≤ 1 := by
    rw [← sum_neg_distrib]
    apply le_trans _ htail
    apply sum_le_sum
    intro p _
    have hr : -(χ p).re ≤ 1 :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (χ.norm_le_one _))
    simpa only [f, neg_mul, one_mul] using mul_le_mul_of_nonneg_right hr
      (rpow_nonneg (Nat.cast_nonneg p) (-(1 + a)))
  have hall := sum_le_sum (s := B) fun p hp ↦ weighted_re_le χ (Nat.prime_of_mem_primesLE hp)
    (show 1 ≤ 1 + a by linarith)
  rw [sum_add_distrib] at hall
  have hsmall := sharp_to_smoothed χ ha.le hY haY
  change _ ≤ (∑ p ∈ A, f p) + 8 at hsmall
  change (∑ p ∈ B, f p) ≤ _ at hall
  have hsplit := sum_sdiff hAB (f := f)
  linarith [prime_sq_sum_le_one N]

/-- **Uniform reciprocal prime sum for a nonprincipal character.** For $m\ge2$, a nonprincipal
complex Dirichlet character $\chi$ modulo $m$, and real $Y\ge3$, the sum of
$\operatorname{Re}(\chi(p))/p$ over primes $p\le Y$ is at most $\log(2+\log m)+10$. -/
public theorem sum_re_char_prime_div_le {m : ℕ} (hm : 2 ≤ m) {χ : DirichletCharacter ℂ m}
    (hχ : χ ≠ 1) {Y : ℝ} (hY : 3 ≤ Y) :
    (∑ p ∈ (⌊Y⌋₊).primesLE, (χ p).re / p) ≤ log (2 + log m) + 10 := by
  let a := (log Y)⁻¹
  let σ := 1 + a
  have hY0 : 0 < Y := by linarith
  have hl : 1 ≤ log Y := (le_log_iff_exp_le hY0).mpr (by linarith [exp_one_lt_d9])
  have ha : 0 < a := inv_pos.mpr (zero_lt_one.trans_le hl)
  have hσ : 1 < σ := lt_add_of_pos_right _ ha
  have hs : 1 < (σ : ℂ).re := hσ
  have hn : L ↗χ (σ : ℂ) ≠ 0 := by
    rw [← χ.LSeries_eulerProduct_exp_log hs]
    exact Complex.exp_ne_zero _
  have ht := (χ.LSeries_eulerProduct hs).comp (tendsto_add_atTop_nat 1)
  have hlog := (continuousAt_log (norm_ne_zero_iff.mpr hn)).tendsto.comp ht.norm
  apply le_trans _ (add_le_add_left (log_le_log (norm_pos_iff.mpr hn)
    (norm_LSeries_le_log hm hχ hσ)) 10)
  apply ge_of_tendsto (hlog.add_const 10)
  filter_upwards [eventually_ge_atTop ⌊Y⌋₊] with N hN
  have hfin := finite_comparison χ hY ha (inv_le_one_of_one_le₀ hl)
    (inv_mul_cancel₀ (zero_lt_one.trans_le hl).ne') (by simp [a, exp_log hY0]) hN
  change _ ≤ log ‖∏ p ∈ N.primesLE, (1 - χ p * (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ + 10
  rw [norm_prod, log_prod]
  · convert hfin using 4 with p
    simp [eulerTerm, Complex.ofReal_cpow (Nat.cast_nonneg p), σ]
  · intro p hp
    have hp' := Nat.prime_of_mem_primesLE hp
    have hlt := (eulerTerm_norm χ hp' hσ.le).trans_lt
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp'.one_lt : (1 : ℝ) < p))
    apply norm_ne_zero_iff.mpr
    apply inv_ne_zero
    apply sub_ne_zero.mpr
    intro he
    have he' : eulerTerm χ σ p = 1 := by
      simpa [eulerTerm, Complex.ofReal_cpow (Nat.cast_nonneg p)] using he.symm
    simp [he'] at hlt

end MathlibExt.NumberTheory.OneModDivisorDensity
