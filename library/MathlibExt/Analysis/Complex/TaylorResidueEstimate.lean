/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Taylor estimate for the residue of a simple pole

Let `f` be holomorphic on `|z| < R`, continuous on its closure, and bounded in norm by `B ≥ 1`
on the boundary. Write `bₘ` for the real part of its `m`th Taylor coefficient at zero. Suppose
`bₘ + ρ ≥ 0` for every `m`, `b₀ + ρ ≥ 1`, and `Re(f(t)) ≤ ρ / (t - 1)`. For `1 < t < R` and
any `d : ℕ` with `t^(d+1) ≤ R`, one has `((t - 1) / (2*t))^d * (1 - t/R) ≤ 2*B*ρ^d`.
-/

namespace MathlibExt.Analysis.ComplexTaylor

open Complex Finset

private noncomputable def coeff (f : ℂ → ℂ) (m : ℕ) : ℝ :=
  (iteratedDeriv m f 0).re / (m.factorial : ℝ)

private theorem coeff_hasSum {f : ℂ → ℂ} {t R : ℝ} (ht : 0 ≤ t) (htR : t < R)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R)) :
    HasSum (fun m => coeff f m * t ^ m) (f t).re := by
  have hz : (t : ℂ) ∈ Metric.ball 0 R := by simpa [abs_of_nonneg ht] using htR
  have hh := Complex.hasSum_re (Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hz)
  convert hh using 1
  ext m
  simp only [coeff, sub_zero, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem coeff_bound {f : ℂ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R))
    (hB : ∀ z ∈ Metric.sphere 0 R, ‖f z‖ ≤ B) (m : ℕ) : |coeff f m| ≤ B / R ^ m := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR hf hB
  have hm : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  rw [coeff, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  calc |(iteratedDeriv m f 0).re| ≤ ‖iteratedDeriv m f 0‖ := abs_re_le_norm _
       _ ≤ m.factorial * B / R ^ m := h
       _ = B / R ^ m * m.factorial := by ring

theorem disk_estimate {f : ℂ → ℂ} {ρ t R B : ℝ} (ht : 1 < t) (htR : t < R)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R))
    (hB : ∀ z ∈ Metric.sphere 0 R, ‖f z‖ ≤ B)
    (hpos : ∀ m : ℕ, 0 ≤ (iteratedDeriv m f 0).re / m.factorial + ρ)
    (hfirst : 1 ≤ (f 0).re + ρ) {M : ℕ} (hM : 0 < M) :
    1 - ρ * t ^ M / (t - 1) - B * (t / R) ^ M / (1 - t / R) ≤ (f t).re - ρ / (t - 1) := by
  have ht0 : 0 ≤ t := by linarith
  have hR : 0 < R := by linarith
  let r := t / R
  have hr : 0 ≤ r := div_nonneg ht0 hR.le
  have hr1 : r < 1 := (div_lt_one hR).2 htR
  have htail := (hasSum_nat_add_iff' M).2 (coeff_hasSum ht0 htR hf)
  have hgeo := (hasSum_geometric_of_lt_one hr hr1).mul_left (-(B * r ^ M))
  have hcomp (j : ℕ) : -(B * r ^ M) * r ^ j ≤ coeff f (j + M) * t ^ (j + M) := by
    have hb := (abs_le.mp (coeff_bound hR hf hB (j + M))).1
    calc -(B * r ^ M) * r ^ j = -(B / R ^ (j + M)) * t ^ (j + M) := by
           simp only [r, pow_add, div_pow]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hb (pow_nonneg ht0 _)
  have hlow := hasSum_le hcomp hgeo htail
  have hpfx := Finset.single_le_sum (s := range M) (f := fun m => (coeff f m + ρ) * t ^ m)
    (fun m _ => mul_nonneg (hpos m) (pow_nonneg ht0 m)) (mem_range.2 hM)
  simp only [pow_zero, mul_one] at hpfx
  have h0 : coeff f 0 = (f 0).re := by simp [coeff]
  rw [h0] at hpfx
  simp only [add_mul, sum_add_distrib, ← mul_sum, geom_sum_eq ht.ne' M] at hpfx
  simp only [r] at hlow
  have he : ρ * ((t ^ M - 1) / (t - 1)) = ρ * t ^ M / (t - 1) - ρ / (t - 1) := by ring
  rw [he] at hpfx
  simp only [div_eq_mul_inv] at *
  linarith

private theorem cutoff {A t r : ℝ} {d : ℕ} (hA : 1 ≤ A) (ht : 0 < t) (hr : 0 < r)
    (hr1 : r < 1) (htrade : t ^ d * r ≤ 1) :
    ∃ M : ℕ, 0 < M ∧ A * r ^ M ≤ 1 / 2 ∧ (t ^ M) ^ d ≤ 2 * A * t ^ d := by
  classical
  have hA0 : 0 < A := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (1 / 2 : ℝ) / A by positivity) hr1
  have hex : ∃ n : ℕ, A * r ^ n ≤ 1 / 2 := ⟨n, by linarith [(lt_div_iff₀ hA0).1 hn]⟩
  let M := Nat.find hex
  have hM : A * r ^ M ≤ 1 / 2 := Nat.find_spec hex
  have hMp : 0 < M := by
    by_contra! hn
    rw [show M = 0 by omega, pow_zero, mul_one] at hM
    linarith
  refine ⟨M, hMp, hM, ?_⟩
  have hprev := Nat.find_min hex (show M - 1 < M by omega)
  have hprev' : 1 / 2 < A * r ^ (M - 1) := lt_of_not_ge hprev
  have hprod := pow_le_pow_left₀ (show 0 ≤ t ^ d * r by positivity) htrade (M - 1)
  simp only [mul_pow, one_pow] at hprod
  have hpow : (t ^ d) ^ (M - 1) ≤ 2 * A := by
    apply le_of_mul_le_mul_right (a := r ^ (M - 1)) (by nlinarith only [hprod, hprev'])
    positivity
  calc
    (t ^ M) ^ d = (t ^ d) ^ (M - 1) * t ^ d := by
      rw [← pow_succ, ← pow_mul, ← pow_mul]; congr 1; rw [show M - 1 + 1 = M by omega, Nat.mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (pow_nonneg ht.le _)

/-- Let `f` be holomorphic on `|z| < R`, continuous on its closure, and bounded in norm by
`B ≥ 1` on the boundary. Suppose that adding `ρ` to the real parts of the Taylor coefficients at
zero makes each nonnegative and the constant term at least one. If `1 < t < R` and
`Re(f(t)) ≤ ρ / (t - 1)`, then for any `d : ℕ` with `t^(d+1) ≤ R`,
`((t - 1) / (2*t))^d * (1 - t/R) ≤ 2*B*ρ^d`. -/
public theorem taylor_residue_power_bound {f : ℂ → ℂ} {ρ t R B : ℝ} {d : ℕ}
    (ht : 1 < t) (htR : t < R) (htrade : t ^ (d + 1) ≤ R) (hB1 : 1 ≤ B)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R))
    (hB : ∀ z ∈ Metric.sphere 0 R, ‖f z‖ ≤ B)
    (hpos : ∀ m : ℕ, 0 ≤ (iteratedDeriv m f 0).re / m.factorial + ρ)
    (hfirst : 1 ≤ (f 0).re + ρ) (hsign : (f t).re - ρ / (t - 1) ≤ 0) :
    ((t - 1) / (2 * t)) ^ d * (1 - t / R) ≤ 2 * B * ρ ^ d := by
  have ht0 : 0 < t := by linarith
  have hR : 0 < R := by linarith
  let r := t / R
  have hr : 0 < r := div_pos ht0 hR
  have hr1 : r < 1 := (div_lt_one hR).2 htR
  have hv : 0 < 1 - r := by linarith
  let A := B / (1 - r)
  have hA : 1 ≤ A := (le_div_iff₀ hv).2 (by linarith)
  have htr : t ^ d * r ≤ 1 := by
    rw [show t ^ d * r = t ^ (d + 1) / R by simp [r, pow_succ, mul_div_assoc]]
    exact (div_le_one hR).2 htrade
  obtain ⟨M, hM, hcut, hpow⟩ := cutoff hA ht0 hr hr1 htr
  have hdis := (disk_estimate ht htR hf hB hpos hfirst hM).trans hsign
  have htail : B * (t / R) ^ M / (1 - t / R) = A * r ^ M := by dsimp [r, A]; ring
  rw [htail] at hdis
  have hval : (t - 1) / 2 ≤ ρ * t ^ M := (le_div_iff₀ (show 0 < t - 1 by linarith)).1
    (show 1 / 2 ≤ ρ * t ^ M / (t - 1) by linarith) |> fun h => by linarith
  have hρ : 0 ≤ ρ := nonneg_of_mul_nonneg_left (by linarith [hval] : 0 ≤ ρ * t ^ M) (pow_pos ht0 _)
  have hres := (pow_le_pow_left₀ (by positivity : 0 ≤ (t - 1) / 2) hval d).trans
    (mul_pow ρ (t ^ M) d ▸ mul_le_mul_of_nonneg_left hpow (pow_nonneg hρ _))
  have htd := pow_pos ht0 d
  have hh : ((t - 1) / (2 * t)) ^ d ≤ ρ ^ d * (2 * A) := by
    rw [← div_div, div_pow, div_le_iff₀ htd]
    simpa only [mul_assoc] using hres
  have hh' := mul_le_mul_of_nonneg_right hh hv.le
  have hcancel : A * (1 - r) = B := div_mul_cancel₀ _ hv.ne'
  change _ * (1 - r) ≤ _
  linarith only [hh', congrArg (fun v => 2 * ρ ^ d * v) hcancel]

end MathlibExt.Analysis.ComplexTaylor
