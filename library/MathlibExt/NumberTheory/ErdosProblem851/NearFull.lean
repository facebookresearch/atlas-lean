/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem851.FactorCount
import MathlibExt.NumberTheory.ErdosProblem851.Volume
import MathlibExt.NumberTheory.ErdosProblem851.Scales
import MathlibExt.NumberTheory.ErdosProblem851.Moments
import Mathlib.Tactic

/-! # Almost-full coverage by shifts of numbers with few prime divisors -/

namespace MathlibExt.NumberTheory.Romanoff

open Finset Brun Filter
open scoped Topology

private theorem choose_depth {η : ℝ} (hη : 0 < η) : ∃ b : ℕ,
    let d := Real.exp 288 / 2 ^ b
    d ≤ 1 ∧ Real.exp d ≤ 1 + η ∧ d + 2 * d * Real.exp d ≤ η := by
  let d (b : ℕ) := Real.exp 288 / 2 ^ b
  have ht : Tendsto d atTop (𝓝 0) := by
    simpa only [d, div_eq_mul_inv, mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ)))).const_mul (Real.exp 288)
  have he := Real.continuous_exp.continuousAt.tendsto.comp ht
  have he' : Tendsto (fun b ↦ Real.exp (d b)) atTop (𝓝 1) := by simpa [Function.comp_def] using he
  have hsum : Tendsto (fun b ↦ d b + 2 * d b * Real.exp (d b)) atTop (𝓝 0) := by
    simpa using ht.add ((ht.const_mul 2).mul he')
  exact ((ht.eventually_lt_const zero_lt_one).and
    ((he'.eventually_lt_const (by linarith : 1 < 1 + η)).and
    (hsum.eventually_lt_const hη))).exists.imp fun b hb ↦ ⟨hb.1.le, hb.2.1.le, hb.2.2.le⟩

private theorem coverage (N J b y L : ℕ) {η : ℝ} (hη : 0 < η) (hsmall : η ≤ 1 / 100)
    (hN : 0 < N) (hy : 2 ≤ y)
    (hrow : ∀ j : ℕ, (∑ i ∈ range j, correction y (2 ^ (i + 1) - 1)) ≤ j * (1 + η))
    (hd : Real.exp 288 / 2 ^ b ≤ 1) (he : Real.exp (Real.exp 288 / 2 ^ b) ≤ 1 + η)
    (hd' : Real.exp 288 / 2 ^ b + 2 * (Real.exp 288 / 2 ^ b) * Real.exp (Real.exp 288 / 2 ^ b) ≤ η)
    (hμ : 1 ≤ η * ((L : ℝ) * volume y J))
    (herr₁ : (L : ℝ) * (2 * J + 1) * (cutoff J : ℝ) ^ (8 * (b + 2)) ≤ η * N)
    (herr₂ : ((L : ℝ) + (L : ℝ) ^ 2) * (cutoff J : ℝ) ^ (8 * (b + 2)) ≤ η * N) :
    N * (1 - 10 * η) ≤ (((range L).biUnion (fun i ↦ sift N y J (2 ^ i))).card : ℝ) := by
  let S (i : ℕ) := sift N y J (2 ^ i)
  let v := volume y J
  let μ := (L : ℝ) * v
  let d := Real.exp 288 / 2 ^ b
  let u := Real.exp d
  let E := (cutoff J : ℝ) ^ (8 * (b + 2))
  let A : ℝ := ((range L).biUnion S).card
  let W := ∑ i ∈ range L, ((S i).card : ℝ)
  let Q := ∑ i ∈ range L, ∑ j ∈ range L, ((S i ∩ S j).card : ℝ)
  have hv := (volume_pos y J).le
  have hμ₀ : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) hv
  have hμ₁ : 1 ≤ μ := by nlinarith [mul_nonneg hμ₀ (show 0 ≤ 1 - η by linarith)]
  have h₁ : N * (1 - 2 * η) * μ ≤ W := by
    have hl : ∑ _i ∈ range L, (N * (1 - d - 2 * d * u) * v - (2 * J + 1) * E) ≤ W :=
      sum_le_sum fun i _ ↦ (card_sift_bounds N J b y (2 ^ i) hy hd).1
    simp only [sum_const, card_range, nsmul_eq_mul] at hl
    have hbase : 1 - η ≤ 1 - d - 2 * d * u := by dsimp [d,u]; linarith
    have hx := mul_le_mul_of_nonneg_right hbase (mul_nonneg (Nat.cast_nonneg N) hμ₀)
    have hy' := mul_le_mul_of_nonneg_left hμ₁ (mul_nonneg hη.le (Nat.cast_nonneg N))
    change L * (2 * (J : ℝ) + 1) * E ≤ η * N at herr₁
    dsimp only [μ] at hx hy' ⊢
    linarith
  have h₂ : Q ≤ N * (1 + 6 * η) * μ ^ 2 := by
    have h := sum_sift_inter_le N J b y L S (1 + η) (by linarith) hy hd (fun _ x hx ↦ hx) hrow
    change Q ≤ L * (N * u * v + E) + (L : ℝ) ^ 2 * (N * u * v ^ 2 * (1 + η) + E) at h
    have hlin : μ ≤ η * μ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hμ hμ₀]
    have hc : u * η + u * (1 + η) + η ≤ 1 + 6 * η := by
      have hu : u ≤ 1 + η := he
      nlinarith [mul_le_mul_of_nonneg_right hu hη.le, mul_nonneg hη.le (show 0 ≤ 1 - η by linarith)]
    have hx := mul_le_mul_of_nonneg_left hlin (mul_nonneg (Nat.cast_nonneg N) (Real.exp_pos d).le)
    have hy' := mul_le_mul_of_nonneg_left hc (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg μ))
    have hzz := mul_le_mul_of_nonneg_left (one_le_pow₀ hμ₁ (n := 2))
      (mul_nonneg hη.le (Nat.cast_nonneg N))
    change ((L : ℝ) + (L : ℝ) ^ 2) * E ≤ η * N at herr₂
    change (N : ℝ) * u * μ ≤ _ at hx
    dsimp only [μ] at hx hy' hzz ⊢
    linarith
  have hcs : W ^ 2 ≤ A * Q := card_biUnion_moment (range L) S
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h₃ : (N * (1 - 2 * η) * μ) ^ 2 ≤ A * (N * (1 + 6 * η) * μ ^ 2) :=
    (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hN'.le (by linarith)) hμ₀) h₁ _).trans
      (hcs.trans (mul_le_mul_of_nonneg_left h₂ (by dsimp [A]; positivity)))
  have hcancel : (N : ℝ) * (1 - 2 * η) ^ 2 ≤ A * (1 + 6 * η) := by
    apply (mul_le_mul_iff_left₀ (show 0 < (N : ℝ) * μ ^ 2 by positivity [hμ₁])).mp
    linarith only [h₃]
  change _ ≤ A
  apply (mul_le_mul_iff_left₀ (show 0 < 1 + 6 * η by linarith)).mp
  calc
    _ ≤ N * (1 - 2 * η) ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg η]) hN'.le
    _ ≤ _ := hcancel

/-- **Finite almost-prime coverage.** For every $\varepsilon>0$ there is an $r$ such that for
all sufficiently large $N$, at least $(1-\varepsilon)N$ integers $0\le m<N$ can be written
$m=2^k+n$ with $k,n$ natural and $n$ having at most $r$ distinct prime factors (zero has none). -/
public theorem eventually_almost_count (ε : ℝ) (hε : 0 < ε) : ∃ r : ℕ, ∀ᶠ N : ℕ in atTop,
    open Classical in
    (N : ℝ) * (1 - ε) ≤ (((range N).filter (fun m ↦ ∃ k n : ℕ,
      m = 2 ^ k + n ∧ n.primeFactors.card ≤ r)).card : ℝ) := by
  classical
  let η := min (ε / 12) (1 / 100)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((tendsto_sum_nat_add weight).eventually_lt_const hη)
  let y := k₀ + 2
  have hy : 2 ≤ y := by dsimp [y]; omega
  have hrow (j : ℕ) : (∑ i ∈ range j, correction y (2 ^ (i + 1) - 1)) ≤ j * (1 + η) :=
    (sum_correction_le y j).trans (mul_le_mul_of_nonneg_left (by
      linarith [hk₀ (y + 1) (by dsimp [y]; omega)]) (Nat.cast_nonneg _))
  obtain ⟨b, hd, he, hd'⟩ := choose_depth hη
  obtain ⟨c, hc, hvol⟩ := exists_le_scaled_volume
  obtain ⟨s, hs⟩ := exists_nat_ge ((η * c)⁻¹)
  let r := 2 * scalePower b s
  refine ⟨(Nat.primesLE y).card + r, ?_⟩
  filter_upwards [eventually_scales b s hη, eventually_ge_atTop 1] with N hsc hN
  obtain ⟨J, hhigh, herr₁, herr₂, hshift, _⟩ := hsc
  let L := s * 2 ^ J
  have hμ : 1 ≤ η * ((L : ℝ) * volume y J) := by
    have h := (inv_le_iff_one_le_mul₀ (mul_pos hη hc)).mp hs
    have hv := mul_le_mul_of_nonneg_left (hvol y J) (mul_nonneg hη.le (Nat.cast_nonneg s))
    dsimp only [L]; push_cast; linarith
  have h := coverage N J b y L hη (min_le_right ..) hN hy hrow hd he hd' hμ herr₁ herr₂
  have hcard := union_card_le_almost_count N y J L r hhigh.le
  dsimp only at hcard
  have hcard' := (Nat.cast_le (α := ℝ)).mpr hcard
  push_cast at hcard'
  have heta : 11 * η ≤ ε := by linarith [show η ≤ ε / 12 from min_le_left ..]
  have hfinal := mul_le_mul_of_nonneg_left heta (Nat.cast_nonneg N)
  change (2 : ℝ) ^ L ≤ η * N at hshift
  linarith

end MathlibExt.NumberTheory.Romanoff
