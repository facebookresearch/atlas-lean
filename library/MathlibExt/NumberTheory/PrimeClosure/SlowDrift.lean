/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.MeshInequality
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Slow modulation of a convergent mean

For a complex sequence with convergent mean, subtract the limit before partial summation. When
`B ≥ 0` and `|β| N ≤ B`, the total variation of the modulating character on the first `N`
terms is bounded in terms of `B`.
-/

open Finset Real Filter
open scoped Topology FourierTransform

namespace MathlibExt.NumberTheory.PrimeClosure

private theorem uniform_prefix (f : ℕ → ℂ) (z : ℂ)
    (h : Tendsto (fun N : ℕ => (∑ n ∈ range N, f n) / N) atTop (𝓝 z))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ m ≤ N, ‖∑ n ∈ range m, (f n - z)‖ ≤ δ * N := by
  obtain ⟨K, hk⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h δ hd)
  have he : ∀ᶠ N : ℕ in atTop, ∀ m ∈ range (K + 1), ‖∑ n ∈ range m, (f n - z)‖ ≤ δ * N := by
    refine (eventually_all_finset _).mpr fun m _ => ?_
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop hd).eventually (eventually_ge_atTop _)
  filter_upwards [he] with N hN m hm
  rcases le_or_gt m K with h₀ | h₀
  · exact hN m (mem_range.mpr (Nat.lt_succ_of_le h₀))
  have hp : 0 < m := by omega
  have ht := hk m h₀.le
  rw [dist_eq_norm, div_sub' (by exact_mod_cast hp.ne' : (m : ℂ) ≠ 0), norm_div,
    Complex.norm_natCast, div_lt_iff₀ (by positivity)] at ht
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  exact ht.le.trans (by gcongr)

/-- If the complex mean of `f` converges to `z`, then for every
`B ≥ 0` and `ε > 0`, all sufficiently long prefixes modulated at
any real frequency `β` with `|β| N ≤ B` have sum of norm at most
`(‖z‖ + ε) N`. -/
public theorem slow_modulation (f : ℕ → ℂ) {z : ℂ}
    (h : Tendsto (fun N : ℕ => (∑ n ∈ range N, f n) / N) atTop (𝓝 z))
    {B ε : ℝ} (hb : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ β : ℝ, |β| * N ≤ B →
      ‖∑ n ∈ range N, f n * (𝐞 (β * n) : ℂ)‖ ≤ (‖z‖ + ε) * N := by
  let δ := ε / (1 + 2 * π * B)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [uniform_prefix f z h hd] with N hn β hβ
  let g (n : ℕ) := (𝐞 (β * n) : ℂ)
  have hf (n : ℕ) : ‖g n‖ = 1 := Circle.norm_coe _
  have ht (n : ℕ) : ‖g (n + 1) - g n‖ ≤ 2 * π * |β| := by
    simpa [g, show β * ((n : ℝ) + 1) - β * n = β by ring] using
      norm_fourierChar_sub_le (β * ((n + 1 : ℕ) : ℝ)) (β * n)
  have h₁ : ‖∑ n ∈ range N, g n‖ ≤ N := by simpa [hf] using norm_sum_le (range N) g
  have h₂ : ‖∑ n ∈ range N, g n • (f n - z)‖ ≤ ε * N := by
    rw [sum_range_by_parts]
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul, hf, one_mul]
    refine (add_le_add (hn N le_rfl) ((norm_sum_le ..).trans
      (sum_le_sum (g := fun _ => 2 * π * |β| * (δ * N)) fun i hi => ?_))).trans ?_
    · rw [norm_smul]
      exact mul_le_mul (ht i) (hn _ (by have := mem_range.mp hi; omega))
        (norm_nonneg _) (by positivity)
    rw [sum_const, card_range, nsmul_eq_mul]
    calc
      _ ≤ δ * N + (N : ℝ) * (2 * π * |β| * (δ * N)) := by gcongr; omega
      _ = (1 + 2 * π * (|β| * N)) * (δ * N) := by ring
      _ ≤ (1 + 2 * π * B) * (δ * N) := by gcongr
      _ = _ := by unfold δ; field_simp
  have heq : (∑ n ∈ range N, f n * (𝐞 (β * n) : ℂ)) =
      z * (∑ n ∈ range N, g n) + ∑ n ∈ range N, g n • (f n - z) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by rw [smul_eq_mul]; unfold g; ring
  rw [heq, add_mul]
  exact (norm_add_le ..).trans (add_le_add (by rw [norm_mul]; gcongr) h₂)

end MathlibExt.NumberTheory.PrimeClosure
