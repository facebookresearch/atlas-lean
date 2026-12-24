/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.BinaryReedMullerParameters
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import MathlibExt.InformationTheory.HammingBallVolume
import Mathlib.Tactic

/-!
# Binary Reed–Muller codes at proportional order

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§9.3, remark after Theorem 9.3.3, p. 178 (not read; unverified), and §9.5, Exercise 9.8, p. 185.
The exercise asks for a binary Reed–Muller family with powers of the
length specified for its rate and relative distance. Here proportional order is rounded down and
the powers are proved as logarithmic limits, not exact finite equalities. The dimension and
distance come from `Cslib.CodingTheory.ReedMuller.binary_parameters`. -/

public section

namespace Cslib.CodingTheory.ProportionalBinaryReedMuller

open LinearCode Module Finset Real Filter Topology
open scoped ENat

private abbrev B := ZMod 2

-- The binary Reed–Muller code `RM(2, m, r)`.
private noncomputable abbrev RM (m r : ℕ) := ReedMuller.code B (Fin m) r

open MathlibExt.InformationTheory.HammingBallVolume

private theorem floor_le_self {τ : ℝ} (hhalf : τ < 1 / 2) (m : ℕ) :
    ⌊τ * m⌋₊ ≤ m :=
  Nat.floor_le_of_le (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)] : τ * m ≤ m)

private theorem dimension {τ : ℝ} (hhalf : τ < 1 / 2) (m : ℕ) :
    finrank B (RM m ⌊τ * m⌋₊) = ∑ i ∈ range (⌊τ * m⌋₊ + 1), m.choose i :=
  (ReedMuller.binary_parameters m _ (floor_le_self hhalf m)).2.2.1

private theorem dim_pos {τ : ℝ} (hhalf : τ < 1 / 2) (m : ℕ) :
    0 < finrank B (RM m ⌊τ * m⌋₊) := by
  change 1 ≤ _
  rw [dimension hhalf]
  simpa only [Nat.choose_zero_right] using single_le_sum (f := m.choose) (fun _ _ ↦ Nat.zero_le _)
    (show 0 ∈ range (⌊τ * m⌋₊ + 1) by simp)

private theorem log_dim_limit {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2) :
    Tendsto (fun m : ℕ ↦ log (finrank B (RM m ⌊τ * m⌋₊)) / m) atTop (𝓝 (binEntropy τ)) := by
  let D (m : ℕ) := finrank B (RM m ⌊τ * m⌋₊)
  have hpos (m : ℕ) : 0 < (D m : ℝ) := Nat.cast_pos.mpr (dim_pos hhalf m)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := sum_choose_mul_pow_ge_exp (q := 2) (by decide) hτ.le
    (show τ ≤ 1 by linarith) (half_pos hε)
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hm)
  have hlo : exp (m * binEntropy τ - ε / 2 * m) ≤ D m := by
    simpa [D, dimension hhalf] using hN m (le_of_max_le_left hm)
  have hhi : (D m : ℝ) ≤ exp (m * binEntropy τ) := by
    have hv := sum_choose_mul_pow_le_exp (q := 2) (n := m) (by decide) hτ.le
      (by norm_num; exact hhalf.le) (Nat.floor_le (mul_nonneg hτ.le hm'.le))
    simpa [D, dimension hhalf] using hv
  change dist (log (D m) / m) (binEntropy τ) < ε
  rw [Real.dist_eq, abs_lt]
  have h1 := (le_log_iff_exp_le (hpos m)).mpr hlo
  have h2 := (log_le_iff_le_exp (hpos m)).mpr hhi
  constructor
  · have := (le_div_iff₀ hm').mpr (show (binEntropy τ - ε / 2) * m ≤ log (D m) by linarith)
    linarith
  · have := (div_le_iff₀ hm').mpr (show log (D m) ≤ binEntropy τ * m by linarith)
    linarith

private theorem floor_limit {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun m : ℕ ↦ (⌊τ * m⌋₊ : ℝ) / m) atTop (𝓝 τ) := by
  have hlow := (tendsto_const_nhds (x := τ)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun m : ℕ ↦ τ - 1 / m)
    (h := fun _ ↦ τ) (by simpa using hlow) tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    apply (le_div_iff₀ hp).mpr
    rw [sub_mul, one_div_mul_cancel hp.ne']; linarith [Nat.lt_floor_add_one (τ * m)]
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (Nat.floor_le (mul_nonneg hτ (Nat.cast_nonneg _)))

/-- **Rate and relative-distance exponents at proportional binary order.** Fix $0<\tau<1/2$.
For $m$ variables let $N=2^m$, $r=\lfloor\tau m\rfloor$, and let $C_m$ be the binary
Reed–Muller code of order $r$: the evaluation tables on $\mathbb F_2^m$ of polynomials over
$\mathbb F_2$ in $m$ variables of total degree at most $r$. Let $R$ be the dimension of $C_m$
over $\mathbb F_2$ divided by $N$, and $\delta$ the minimum Hamming distance of $C_m$ (taken as
a natural number) divided by $N$. As $m\to\infty$, $\ln R/\ln N\to H_2(\tau)-1$ and
$\ln\delta/\ln N\to-\tau$, where $H_2(\tau)$ is the binary entropy of $\tau$ in bits
(natural-log binary entropy divided by $\ln 2$).

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§9.3, remark after Theorem 9.3.3, p. 178 (not read; unverified), and §9.5, Exercise 9.8, p. 185.
Here the order is $\lfloor\tau m\rfloor$ and the rate and relative distance are compared with
powers of $N$ through the limits of $\ln R/\ln N$ and $\ln\delta/\ln N$. -/
theorem proportional_exponents {τ : ℝ} (hτ : 0 < τ) (hhalf : τ < 1 / 2) :
    let C (m : ℕ) := ReedMuller.code (ZMod 2) (Fin m) ⌊τ * m⌋₊
    let N (m : ℕ) := (2 : ℝ) ^ m
    Tendsto (fun m ↦ log (finrank (ZMod 2) (C m) / N m) / log (N m)) atTop
      (𝓝 (binEntropy τ / log 2 - 1)) ∧
    Tendsto (fun m ↦ log ((C m).minDist.toNat / N m) / log (N m)) atTop (𝓝 (-τ)) := by
  have hl : 0 < log 2 := log_pos one_lt_two
  constructor
  · apply (((log_dim_limit hτ hhalf).div_const (log 2)).sub_const 1).congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let K := finrank B (RM m ⌊τ * m⌋₊)
    have hp : (0 : ℝ) < K := Nat.cast_pos.mpr (dim_pos hhalf m)
    change log K / m / log 2 - 1 = log ((K : ℝ) / 2 ^ m) / log (2 ^ m)
    rw [log_div hp.ne' (by positivity), log_pow]; field_simp
  · apply (floor_limit hτ.le).neg.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hr : ⌊τ * m⌋₊ ≤ m := Nat.floor_le_of_le (by nlinarith : τ * m ≤ m)
    let r := ⌊τ * (m : ℝ)⌋₊
    have hd : (RM m r).minDist.toNat = 2 ^ (m - r) :=
      congrArg ENat.toNat (ReedMuller.binary_parameters m r hr).2.2.2
    change -((r : ℝ) / m) = log (((RM m r).minDist.toNat : ℝ) / 2 ^ m) / log (2 ^ m)
    rw [hd, Nat.cast_pow, Nat.cast_ofNat, log_div (by positivity) (by positivity), log_pow,
      log_pow, Nat.cast_sub hr]
    field_simp; dsimp [r]; rw [mul_comm τ]; ring

end Cslib.CodingTheory.ProportionalBinaryReedMuller
