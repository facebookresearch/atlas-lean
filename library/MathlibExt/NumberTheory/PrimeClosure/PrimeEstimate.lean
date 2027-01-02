/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.SieveScales
import MathlibExt.NumberTheory.PrimeClosure.LargeBoxes
import Mathlib.Tactic

/-!
# A finite estimate for the prime sum

There exist absolute positive constants `C,D` and a positive sequence `U` with
`scalePower k * U k → 0` for the estimate in `prime_estimate`. Use the same rational
approximation for the rough prefix bound and the cover by rectangles.
-/

open Real Finset Filter
open scoped FourierTransform Topology

namespace MathlibExt.NumberTheory.PrimeClosure

variable {N : ℕ} {X Z Y θ δ η A C : ℝ} {r : ℚ}

private theorem scaled_boxes (hn : 0 < N) (hl : 1 ≤ log N)
    (hx : 2 ≤ X) (hA : log N = A * log X)
    (he : Scaled N θ X Z Y r) (hc : 0 < C) (h : Counts C)
    (hd : 0 < δ) (hloss : loss N θ r ≤ δ) (hd₁ : 1 / X ≤ δ)
    (hd₂ : log N ^ 2 / √X ≤ δ) {P M : ℝ} (hp : Y ≤ P) (hm : Y ≤ M)
    (ha : (N : ℝ) ≤ P * M) (hb : P * M ≤ 2 * N)
    {S T : Finset ℕ} (hs : Side Y P S) (ht : Side Y M T) :
    ‖pairSum (S ×ˢ T) θ‖ * log N ≤
      (16 * δ + (2 * δ + 4 * π * δ) * (4 * C ^ 2 * A ^ 2)) * N := by
  obtain ⟨hxz, hxy, _, hcase⟩ := he
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hlog : log (2 * (N : ℝ)) ≤ 2 * log N := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hl₀ : 0 < log N := by linarith
  have hx₀ : 0 < X := by linarith
  have hlx := log_pos (show 1 < X by linarith)
  rw [add_mul]
  rcases hcase with ⟨_, hr, hq, hu⟩ | ⟨hy, hq, hu⟩
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ ≤ 8 * (2 * log N) * N / √X * log N := by
        apply mul_le_mul_of_nonneg_right _ hl₀.le
        exact (box_large hn hr (by linarith : 1 ≤ X) (hxy.trans hp) (hxy.trans hm) hq hu
          hb hs ht).trans (by gcongr)
      _ = 16 * (log N ^ 2 / √X) * N := by ring
      _ ≤ _ := by gcongr
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have hd' : 4 * π / X ≤ 4 * π * δ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hd₁ (by positivity)
    have hlz := log_le_log hx₀ hxz
    have h₀ : 0 ≤ log (2 * (N : ℝ)) := log_nonneg (by linarith)
    have hh : 0 ≤ loss N θ r := sqrt_nonneg _
    calc
      _ ≤ (2 * loss N θ r + 4 * π / X) *
          (C ^ 2 * (2 * N) * log (2 * N) / log Z ^ 2) * log N :=
        mul_le_mul_of_nonneg_right (box_small hc h hn hx hxz hq hu hy.ge hp hm ha hb hs ht) hl₀.le
      _ ≤ (2 * δ + 4 * π * δ) * (C ^ 2 * (2 * N) * (2 * log N) / log X ^ 2) * log N := by
        gcongr
      _ = _ := by rw [hA]; field_simp; ring

private theorem covered_sum (hn : 0 < N) (hl : 1 ≤ log N) (hx : 2 ≤ X)
    (hA : log N = A * log X) (he : Scaled N θ X Z Y r)
    (hc : 0 < C) (h : Counts C) (hd : 0 < δ) (hloss : loss N θ r ≤ δ)
    (hd₁ : 1 / X ≤ δ) (hd₂ : log N ^ 2 / √X ≤ δ) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ W, Covers W N ⌊(1 + η) * N⌋₊ Y ∧ ‖pairSum W θ‖ ≤
      (1 / log (1 + η) + 1) *
        (16 * δ + (2 * δ + 4 * π * δ) * (4 * C ^ 2 * A ^ 2)) * N := by
  let E := 16 * δ + (2 * δ + 4 * π * δ) * (4 * C ^ 2 * A ^ 2)
  have hr : 1 < 1 + η := by linarith
  have hl₀ : 0 < log N := by linarith
  have he' : 0 < E := by unfold E; positivity
  have hf (P M : ℝ) (hp : Y ≤ P) (hm : Y ≤ M) (hb : P * M = (1 + η) * N)
      (S T : Finset ℕ) (hs : Side Y P S) (ht : Side Y M T) :
      ‖pairSum (S ×ˢ T) θ‖ ≤ E * N / log N := by
    apply (le_div_iff₀ hl₀).mpr
    apply scaled_boxes hn hl hx hA he hc h hd hloss hd₁ hd₂ hp hm _ _ hs ht
    · rw [hb]
      exact le_mul_of_one_le_left (by positivity) hr.le
    · rw [hb]; gcongr; linarith
  obtain ⟨W, hw, hu⟩ := cover_by_boxes hn (by linarith [he.2.1] : 1 ≤ Y) hr
    (by positivity : 0 ≤ E * N / log N) hf
  refine ⟨W, hw, hu.trans ?_⟩
  calc
    _ ≤ (log N / log (1 + η) + log N) * (E * N / log N) := by gcongr
    _ = (1 / log (1 + η) + 1) * E * N := by field_simp [log_pos hr]

private theorem excess (hn : 0 < N) (hl : 1 ≤ log N) (hx : 2 ≤ X)
    (hA : log N = A * log X) (hxy : X ≤ Y) (hc : 0 < C) (h : Counts C)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hη₂ : X ^ 9 ≤ η * N) :
    let G := ⌊(1 + η) * N⌋₊
    ((rough G Y \ rough N Y).card : ℝ) * log G ≤ 2 * C * η * A * N := by
  intro G
  have hx₀ := log_pos (show 1 < X by linarith)
  have hg : (G : ℝ) ≤ (1 + η) * N := Nat.floor_le (by positivity)
  have hgn : N ≤ G := Nat.le_floor (le_mul_of_one_le_left (by positivity) (by linarith))
  have ht : log G ≤ 2 * log N := by
    have h₁ := log_le_log (show (0 : ℝ) < G by exact_mod_cast hn.trans_le hgn)
      (hg.trans (show (1 + η) * N ≤ 2 * (N : ℝ) by gcongr; linarith))
    rw [log_mul (by norm_num) (by positivity)] at h₁
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcard : ((rough G Y \ rough N Y).card : ℝ) ≤ C * (η * N) / log X := by
    apply h.interval (s := N) (by positivity) hx hη₂
    intro x hx'
    obtain ⟨hx', hnot⟩ := mem_sdiff.mp hx'
    obtain ⟨hf, hu⟩ := mem_rough.mp hx'
    have ht : N < x := lt_of_not_ge fun he => hnot (mem_rough.mpr ⟨hf, he⟩)
    exact ⟨hf.of_le (Nat.floor_mono hxy), by exact_mod_cast ht,
      (Nat.cast_le.mpr hu).trans (by linarith)⟩
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hcard (by linarith : 0 ≤ 2 * log N)).trans (le_of_eq ?_))
  rw [hA]
  field_simp

/-- There are absolute `C,D > 0` and a positive sequence `U` with `scalePower k * U k → 0`
giving the following bound on `‖primeSum N θ‖ / N`. Let `N = X^(scalePower k) > 0`,
`log N ≥ 1`, `X ≥ 2`, `0 < η ≤ 1` and `X⁹ ≤ η N`. Assume `δ > 0` bounds `1/X`, `log N / X`,
`(log N)² / √X`, `(ψ(N) - ϑ(N))/N` and `loss N θ r` for every rational `r`. -/
public theorem prime_estimate :
    ∃ (C D : ℝ) (U : ℕ → ℝ), 0 < C ∧ 0 < D ∧ (∀ k, 0 < U k) ∧
    Tendsto (fun k => (scalePower k : ℝ) * U k) atTop (𝓝 0) ∧
    ∀ (k N : ℕ) (X θ η δ : ℝ), 0 < N → 1 ≤ log N → 2 ≤ X →
    (N : ℝ) = X ^ scalePower k → 0 < η → η ≤ 1 → X ^ 9 ≤ η * N →
    0 < δ → 1 / X ≤ δ → log N / X ≤ δ → log N ^ 2 / √X ≤ δ →
    Chebyshev.psi N - Chebyshev.theta N ≤ δ * N → (∀ r, loss N θ r ≤ δ) →
    let A : ℝ := scalePower k
    ‖primeSum N θ‖ / N ≤ log 4 * δ + δ +
      2 * ((2 * δ + U k) * C * A + (2 + 2 * π) * δ) + 2 * D * η * A +
      (1 / log (1 + η) + 1) * (16 * δ + (2 * δ + 4 * π * δ) * (4 * D ^ 2 * A ^ 2)) := by
  obtain ⟨C, U, hc, hu, ht, hp⟩ := prefix_bounds
  obtain ⟨D, hd, h⟩ := exists_counts
  refine ⟨C, D, U, hc, hd, hu, ht, ?_⟩
  intro k N X θ η δ hn hl hx hN hη hη₁ hη₂ he he₁ he₂ he₃ he₄ hf A
  obtain ⟨Y, r, hscale, hm⟩ := hp k N X θ hx hN
  have hx₀ : 0 < X := by linarith
  have hlx := log_pos (show 1 < X by linarith)
  have hl₀ : 0 < log N := by linarith
  have hA : log N = A * log X := by rw [hN, log_pow]
  obtain ⟨W, hw, hw'⟩ := covered_sum hn hl hx hA hscale hd h he (hf r) he₁ he₃ hη hη₁
  have hg : N ≤ ⌊(1 + η) * N⌋₊ :=
    Nat.le_floor (le_mul_of_one_le_left (by positivity) (by linarith))
  have hY : Y ≤ δ * N := by
    calc
      _ ≤ N / X := (le_div_iff₀ hx₀).mpr hscale.2.2.1
      _ = 1 / X * N := by ring
      _ ≤ _ := by gcongr
  have h₁ : log 4 * Y + (Chebyshev.psi N - Chebyshev.theta N) ≤ (log 4 * δ + δ) * N := by
    rw [add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hY (log_nonneg (by norm_num))) he₄
  have h₂ : 2 * log N * ((2 * loss N θ r + U k) * (C / log X) * N +
      (2 + 2 * π) * (N / X)) ≤
      2 * ((2 * δ + U k) * C * A + (2 + 2 * π) * δ) * N := by
    calc
      _ ≤ 2 * log N * ((2 * δ + U k) * (C / log X) * N + (2 + 2 * π) * (N / X)) := by
        gcongr; exact hf _
      _ = 2 * ((2 * δ + U k) * C * A + (2 + 2 * π) * (log N / X)) * N := by
        rw [hA]; field_simp
      _ ≤ _ := by gcongr
  have h₃ := excess hn hl hx hA hscale.2.1 hd h hη hη₁ hη₂
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < N), add_mul, add_mul, add_mul]
  exact (prime_decomposition hn hg (hx₀.le.trans hscale.2.1) hw θ hm).trans
    (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) hw')

end MathlibExt.NumberTheory.PrimeClosure
