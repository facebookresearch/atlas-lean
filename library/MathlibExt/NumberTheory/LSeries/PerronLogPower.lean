/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.PerronMeanSquare
import MathlibExt.Analysis.Complex.VerticalStripDecay
import MathlibExt.NumberTheory.LSeries.LogPowerLoss
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A logarithmic loss on the left edge of a Perron rectangle

Let `0 < b < 1 < c` and let `a` be a real sequence with `∑_{j=1}^n |aⱼ| ≤ n^(c-1)` for every
natural `n`. Write `t = Im s`. On `Re s = c`, assume `F(s) = LSeries a s / s` at every height
and `‖F(s)‖ ≤ B/|t|` for `|t| ≥ 1`, with `B ≥ 0`. For a natural `d`, assume
`F(s) = G(s)/(s-1)^d` for all `s ≠ 1`, where `G` is complex differentiable at every point
of the closed strip `b ≤ Re s ≤ c`. Throughout this strip suppose `‖F(s)‖ ≤ J |t|^A` for
`|t| ≥ U`, with real `J,A,U`.

On `Re s = b`, assume `|t| ‖F(s)‖² ≤ C exp(K (log Y)^θ)` for every real `Y` with
`4 ≤ |t| ≤ Y/2`, where `C,K ≥ 0` and `θ < 1`. Transferring decay from the edges to the strip
allows finite Perron inversion with one real polynomial `P`. For each real `η ≥ 1` there are
real `D,T₀` such that for every real `T ≥ T₀` the integrated squared error of the partial sums
from `u P(log u)` over `[1,T]` is at most `D T^(2b+1) exp(2η log T / log log T)`.
-/

open Complex Set Filter Polynomial

namespace MetaMathlibExt.Perron

variable {b c θ K C : ℝ} {F : ℂ → ℂ}

private lemma side_bound (hθ : θ < 1)
    (hl : ∀ (s : ℂ) (Y : ℝ), s.re = b → 4 ≤ |s.im| → 2 * |s.im| ≤ Y →
      |s.im| * ‖F s‖ ^ 2 ≤ C * Real.exp (K * Real.log Y ^ θ)) :
    ∃ U : ℝ, ∀ s : ℂ, s.re = b → U ≤ |s.im| → |s.im| * ‖F s‖ ^ 4 ≤ C ^ 2 := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (eventually_exp_log_rpow_le hθ (by norm_num : (0 : ℝ) < 2) (2 * K) one_pos)
  refine ⟨max U 4, fun s hs ht => ?_⟩
  obtain ⟨htU, ht₄⟩ := max_le_iff.mp ht
  have ht₀ : 0 < |s.im| := by linarith
  have he := hU _ htU
  rw [Real.rpow_one, Real.rpow_two, mul_assoc, two_mul, Real.exp_add, ← sq] at he
  have hi := hl s (|s.im| ^ 2) hs ht₄ (by nlinarith)
  have hi₂ := pow_le_pow_left₀ (by positivity) hi 2
  rw [mul_pow, mul_pow] at hi₂
  apply le_of_mul_le_mul_left _ ht₀
  calc
    _ = |s.im| ^ 2 * (‖F s‖ ^ 2) ^ 2 := by ring
    _ ≤ C ^ 2 * |s.im| := hi₂.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    _ = _ := mul_comm _ _

private lemma line_bound (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hcont : Continuous fun t : ℝ => F (b + (2 * Real.pi * t : ℝ) * I))
    (hl : ∀ (s : ℂ) (Y : ℝ), s.re = b → 4 ≤ |s.im| → 2 * |s.im| ≤ Y →
      |s.im| * ‖F s‖ ^ 2 ≤ C * Real.exp (K * Real.log Y ^ θ)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ t : ℝ, 4 * Real.pi * |t| ≤ Y →
      ‖F (b + (2 * Real.pi * t : ℝ) * I)‖ ^ 2 ≤ L * Real.exp (K * Real.log Y ^ θ) / (1 + |t|) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max (2 * B ^ 2) C, le_max_of_le_right hC, fun Y hY t ht => ?_⟩
  rw [le_div_iff₀ (by positivity : 0 < 1 + |t|), mul_comm]
  rcases le_total |t| 1 with ht₁ | ht₁
  · have he : 1 ≤ Real.exp (K * Real.log Y ^ θ) :=
      Real.one_le_exp (mul_nonneg hK (Real.rpow_nonneg (Real.log_nonneg hY) _))
    refine le_trans ?_ (le_mul_of_one_le_right (le_max_of_le_right hC) he)
    exact le_max_of_le_left (mul_le_mul (by linarith)
      (pow_le_pow_left₀ (norm_nonneg _) (hB t (abs_le.mp ht₁)) 2) (sq_nonneg _) zero_le_two)
  · let s := (b : ℂ) + (2 * Real.pi * t : ℝ) * I
    have hi : |s.im| = 2 * Real.pi * |t| := by
      simp [s, abs_mul, abs_of_pos Real.pi_pos]
    have hp := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg t)
    have hs := hl s Y (by simp [s]) (by rw [hi]; linarith) (by rw [hi]; linarith)
    exact (mul_le_mul_of_nonneg_right (show 1 + |t| ≤ |s.im| by rw [hi]; linarith)
      (sq_nonneg _)).trans (hs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.exp_pos _).le))

private lemma right_side {B : ℝ} (hr : ∀ s : ℂ, s.re = c → 1 ≤ |s.im| →
    ‖F s‖ ≤ B / |s.im|) (s : ℂ) (hs : s.re = c) (ht : 1 ≤ |s.im|) :
    |s.im| * ‖F s‖ ^ 4 ≤ B ^ 4 := by
  have ht₀ := zero_lt_one.trans_le ht
  calc
    _ ≤ |s.im| * (B / |s.im|) ^ 4 := by gcongr; exact hr s hs ht
    _ = B ^ 4 / |s.im| ^ 3 := by field_simp
    _ ≤ B ^ 4 := div_le_self (by positivity) (one_le_pow₀ ht)

private lemma cutoff_bound {q : ℝ} (hq : 0 ≤ q) (hK : 0 ≤ K) (hθ : θ < 1) (hC : 0 ≤ C)
    (hcont : Continuous fun t : ℝ => F (b + (2 * Real.pi * t : ℝ) * I))
    (hl : ∀ (s : ℂ) (Y : ℝ), s.re = b → 4 ≤ |s.im| → 2 * |s.im| ≤ Y →
      |s.im| * ‖F s‖ ^ 2 ≤ C * Real.exp (K * Real.log Y ^ θ))
    {η J : ℝ} (hη : 1 ≤ η) (hJ : 0 ≤ J) :
    ∃ D : ℝ, ∀ᶠ T : ℝ in atTop, ∃ A : ℝ,
      (∀ t : ℝ, |t| ≤ T ^ q → ‖F (b + (2 * Real.pi * t : ℝ) * I)‖ ^ 2 ≤ A / (1 + |t|)) ∧
      J + 6 * A * Real.log (1 + T ^ q) ≤
        D * Real.exp (2 * η * Real.log T / Real.log (Real.log T)) := by
  obtain ⟨L, hL, h⟩ := line_bound hK hC hcont hl
  refine ⟨J + 6 * L * (q + 1), ?_⟩
  filter_upwards [eventually_log_mul_exp_le hθ (by positivity : 0 < q + 1) hq hη K,
    eventually_ge_atTop (4 * Real.pi), eventually_ge_atTop 1] with T he hπ ht
  have ht₀ := zero_lt_one.trans_le ht
  refine ⟨L * Real.exp (K * Real.log (T ^ (q + 1)) ^ θ), fun t ht' =>
    h _ (Real.one_le_rpow ht (by positivity)) t ?_, ?_⟩
  · rw [Real.rpow_add_one ht₀.ne', mul_comm (T ^ q)]
    gcongr
  · have h₁ := le_mul_of_one_le_right hJ he.1
    have h₂ := mul_le_mul_of_nonneg_left he.2 (by positivity : 0 ≤ 6 * L)
    linarith

/-- Let `0 < b < 1 < c`. Suppose `a : ℕ → ℝ` satisfies `∑_{j=1}^n |aⱼ| ≤ n^(c-1)` for every
natural `n`. Write `t = Im s`. Assume `G` is complex differentiable at each point of the
closed strip `b ≤ Re s ≤ c` and `F(s) = G(s)/(s-1)^d` for all `s ≠ 1` with `d : ℕ`.
Fix real `A,J,U,θ` with `θ < 1` and real `B,C,K ≥ 0`. Assume the following bounds.

* Throughout the strip, `‖F(s)‖ ≤ J |t|^A` for `|t| ≥ U`.
* On `Re s = c`, `F(s) = LSeries a s / s` at every height and `‖F(s)‖ ≤ B/|t|` for `|t| ≥ 1`.
* On `Re s = b`, `|t| ‖F(s)‖² ≤ C exp(K (log Y)^θ)` for every real `Y` with `4 ≤ |t| ≤ Y/2`.

There is a real polynomial `P` such that for each real `η ≥ 1` there exist real `D` and `T₀`
such that for every real `T ≥ T₀`, the integral over `[1,T]` of
`(∑_{1 ≤ j ≤ u} aⱼ - u P(log u))²` is at most `D T^(2b+1) exp(2η log T / log log T)`. -/
public theorem exists_mean_square_log_power {G : ℂ → ℂ} {d : ℕ} {a : ℕ → ℝ}
    {A B J U : ℝ} (hb : 0 < b) (hb₁ : b < 1) (hc : 1 < c) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hθ : θ < 1)
    (ha : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, ‖(a j : ℂ)‖ ≤ (n : ℝ) ^ (c - 1))
    (hg : ∀ s : ℂ, s.re ∈ Icc b c → DifferentiableAt ℂ G s)
    (he : ∀ s : ℂ, s ≠ 1 → F s = G s / (s - 1) ^ d)
    (hpoly : ∀ s : ℂ, s.re ∈ Icc b c → U ≤ |s.im| → ‖F s‖ ≤ J * |s.im| ^ A)
    (hr : ∀ s : ℂ, s.re = c → 1 ≤ |s.im| → ‖F s‖ ≤ B / |s.im|)
    (heq : ∀ s : ℂ, s.re = c → F s = LSeries (fun n => (a n : ℂ)) s / s)
    (hl : ∀ (s : ℂ) (Y : ℝ), s.re = b → 4 ≤ |s.im| → 2 * |s.im| ≤ Y →
      |s.im| * ‖F s‖ ^ 2 ≤ C * Real.exp (K * Real.log Y ^ θ)) :
    ∃ P : ℝ[X], ∀ η : ℝ, 1 ≤ η → ∃ D T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      (∫ u in (1 : ℝ)..T, ((∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) - u * P.eval (Real.log u)) ^ 2) ≤
        D * T ^ (2 * b + 1) * Real.exp (2 * η * Real.log T / Real.log (Real.log T)) := by
  obtain ⟨V, hV⟩ := side_bound hθ hl
  let W := max U (max V 1)
  have hp (s : ℂ) (hs : s.re ∈ Icc b c) (ht : W ≤ |s.im|) :=
    hpoly s hs ((max_le_iff.mp ht).1)
  have hs (s : ℂ) (h : s.re = b ∨ s.re = c) (ht : W ≤ |s.im|) :
      |s.im| * ‖F s‖ ^ 4 ≤ max (C ^ 2) (B ^ 4) := by
    obtain ⟨hv, ht₁⟩ := max_le_iff.mp (max_le_iff.mp ht).2
    rcases h with h | h
    · exact le_max_of_le_left (hV s h hv)
    · exact le_max_of_le_right (right_side hr s h ht₁)
  obtain ⟨D, hD, hh⟩ :=
    PhragmenLindelof.exists_norm_le_div_rpow_of_pole hb (hb₁.trans hc) hg he hp hs
  obtain ⟨P, N, hn, h⟩ := exists_mean_square_bound hb hb₁ hc hD hB ha hg he hh hr heq
  refine ⟨P, fun η hη => ?_⟩
  have hcont : Continuous fun t : ℝ => F (b + (2 * Real.pi * t : ℝ) * I) := by
    let z (t : ℝ) := (b : ℂ) + (2 * Real.pi * t : ℝ) * I
    have hz (t : ℝ) : z t ≠ 1 := fun e => hb₁.ne (by simpa [z] using congrArg re e)
    have hG : Continuous (fun t => G (z t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (hg (z t) (by simp [z, (hb₁.trans hc).le])).continuousAt.comp
        (f := z) (by unfold z; fun_prop)
    change Continuous fun t => F (z t)
    simp_rw [fun t => he (z t) (hz t)]
    exact hG.div (by unfold z; fun_prop) (fun t => pow_ne_zero _ (sub_ne_zero.mpr (hz t)))
  obtain ⟨L, hL⟩ := cutoff_bound (by linarith : 0 ≤ 4 * c + 4) hK hθ hC hcont hl hη hn
  refine ⟨L, eventually_atTop.mp ?_⟩
  filter_upwards [hL, eventually_ge_atTop 1] with T ht hT
  obtain ⟨A', hA, hbound⟩ := ht
  refine (h T A' hT hA).trans ?_
  rw [mul_comm L, mul_assoc _ L]
  exact mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (zero_le_one.trans hT) _)

end MetaMathlibExt.Perron
