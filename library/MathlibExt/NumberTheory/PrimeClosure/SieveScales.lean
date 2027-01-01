/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.MinorFrequencies
import MathlibExt.NumberTheory.PrimeClosure.BlockMass
import Mathlib.Tactic

/-!
# Choice of sieve scales

For `X ≥ 2`, `N = X^(scalePower k)`, `Z = X^(2k+5)` and any real `θ` there exist a rational
`r` and a threshold `Y` satisfying `Scaled N θ X Z Y r`. Use `Y = X` for large denominators
and `Y = Z^14` for small ones. The prefix estimate has an absolute constant `C > 0` and a
positive error sequence `U` with `scalePower k * U k → 0`.
-/

open Real Filter Finset
open scoped FourierTransform Topology

namespace MathlibExt.NumberTheory.PrimeClosure

/-- Exponent relating the large-denominator sieve threshold to the
length of the sum, as a function of truncation order `k`. -/
@[expose] public def scalePower (k : ℕ) := 32 * (2 * k + 5) ^ 2

private theorem decay {a : ℝ} (ha : 1 < a) (L : ℝ) :
    Tendsto (fun k => (scalePower k : ℝ) * (L / a ^ k)) atTop (𝓝 0) := by
  have h (j : ℕ) (b : ℝ) := (tendsto_pow_const_div_const_pow_of_one_lt j ha).const_mul b
  have hh := ((h 2 (128 * L)).add (h 1 (640 * L))).add (h 0 (800 * L))
  simp only [mul_zero, add_zero] at hh
  refine hh.congr fun k => ?_
  unfold scalePower
  push_cast
  ring

private theorem progression_error {X Z q B N : ℝ} {k : ℕ}
    (hx : 2 ≤ X) (hz : Z = X ^ (2 * k + 5)) (hn : N = X ^ scalePower k)
    (hq : 0 < q) (hu : q ≤ Z) (hb : 0 ≤ B) (hd : B * q ≤ Z) :
    q ^ 2 * ((Z ^ 14) ^ (2 * k + 4)) ^ 2 * (2 + 2 * π * B) ≤ (2 + 2 * π) * (N / X) := by
  have hx₁ : 1 ≤ X := by linarith
  have hx₀ : 0 < X := by linarith
  have hz₀ : 0 < Z := by rw [hz]; positivity
  have h₁ : q * (2 + 2 * π * B) ≤ (2 + 2 * π) * Z := by
    linarith [mul_le_mul_of_nonneg_left hd pi_pos.le]
  have h₂ : Z ^ 2 * ((Z ^ 14) ^ (2 * k + 4)) ^ 2 ≤ N / X := by
    rw [le_div_iff₀ hx₀, hn, hz, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
      ← pow_succ]
    apply pow_le_pow_right₀ hx₁
    unfold scalePower
    ring_nf; omega
  calc
    _ = q * (q * (2 + 2 * π * B)) * ((Z ^ 14) ^ (2 * k + 4)) ^ 2 := by ring
    _ ≤ Z * ((2 + 2 * π) * Z) * ((Z ^ 14) ^ (2 * k + 4)) ^ 2 := by gcongr
    _ = (2 + 2 * π) * (Z ^ 2 * ((Z ^ 14) ^ (2 * k + 4)) ^ 2) := by ring
    _ ≤ _ := by gcongr

private theorem main_drift (θ : ℝ) (r : ℚ) {N m : ℕ} (hm : m ≤ N) :
    1 / (r.den.totient : ℝ) * (2 * m / (1 + |θ - r| * m)) ≤ 2 * loss N θ r * N := by
  have hφ : (0 : ℝ) < r.den.totient := by exact_mod_cast Nat.totient_pos.mpr r.pos
  have hq : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hb : 1 ≤ 1 + |θ - r| * N := le_add_of_nonneg_right (by positivity)
  have h₁ : 1 / ((1 + |θ - r| * N) * r.den.totient) ≤ loss N θ r := by
    unfold loss
    rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [div_pow, mul_pow, one_pow]
    gcongr
    exact le_self_pow₀ hb (by decide)
  calc
    _ ≤ 1 / (r.den.totient : ℝ) * (2 * N / (1 + |θ - r| * N)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show (m : ℝ) ≤ N by exact_mod_cast hm]
    _ = 2 * (1 / ((1 + |θ - r| * N) * r.den.totient)) * N := by field_simp
    _ ≤ _ := by gcongr

/-- The scale constraints `X ≤ Z`, `X ≤ Y` and `Y X ≤ N` with one of two alternatives for
`q = r.den`. Either `Y = X`, `|θ-r| q² ≤ 1`, `X ≤ q` and `q X ≤ N`, or `Y = Z^14`, `q ≤ Z` and
`|θ-r| q N ≤ Z`. -/
@[expose] public def Scaled (N : ℕ) (θ X Z Y : ℝ) (r : ℚ) : Prop :=
  X ≤ Z ∧ X ≤ Y ∧ Y * X ≤ N ∧
    ((Y = X ∧ |θ - r| * (r.den : ℝ) ^ 2 ≤ 1 ∧ X ≤ r.den ∧ r.den * X ≤ N) ∨
      (Y = Z ^ 14 ∧ (r.den : ℝ) ≤ Z ∧ |θ - r| * r.den * N ≤ Z))

/-- There exist a constant `C > 0` and a positive error sequence `U` with
`scalePower k * U k → 0` giving a uniform prefix estimate. For `N = X^(scalePower k)`, `X ≥ 2`
and any real `θ`, there exist a threshold `Y` and a rational `r` satisfying
`Scaled N θ X (X^(2k+5)) Y r` for which the bound holds for every prefix through `N`. -/
public theorem prefix_bounds :
    ∃ (C : ℝ) (U : ℕ → ℝ), 0 < C ∧ (∀ k, 0 < U k) ∧
    Tendsto (fun k => (scalePower k : ℝ) * U k) atTop (𝓝 0) ∧
    ∀ (k N : ℕ) (X θ : ℝ), 2 ≤ X → (N : ℝ) = X ^ scalePower k →
    ∃ (Y : ℝ) (r : ℚ), Scaled N θ X (X ^ (2 * k + 5)) Y r ∧
      ∀ m ≤ N, ‖∑ n ∈ rough m Y, (𝐞 (θ * n) : ℂ)‖ ≤
        (2 * loss N θ r + U k) * (C / log X) * N + (2 + 2 * π) * (N / X) := by
  obtain ⟨a, L, ha, hl, hf⟩ := rough_large
  obtain ⟨b, D, hb, hd, hg⟩ := rough_small
  obtain ⟨C, hc, hs⟩ := survival_primesLE
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  refine ⟨C, fun k => L / a ^ k + D / b ^ k, hc, fun k => by positivity, ?_, ?_⟩
  · simpa only [mul_add, add_zero] using (decay ha L).add (decay hb D)
  intro k N X θ hx hn
  let Z := X ^ (2 * k + 5)
  have hx₁ : 1 < X := by linarith
  have hx₀ : 0 < X := by linarith
  have hxz : X ≤ Z := le_self_pow₀ hx₁.le (by omega)
  have hz : 2 ≤ Z := hx.trans hxz
  have hz₀ : 0 < Z := by linarith
  have hpow : Z ^ 15 ≤ N := by
    rw [hn]
    unfold Z
    rw [← pow_mul]
    apply pow_le_pow_right₀ hx₁.le
    unfold scalePower
    ring_nf; omega
  have hz₁ : Z ≤ Z ^ 14 := le_self_pow₀ (by linarith) (by decide)
  have hzn : Z ^ 14 * X ≤ N := by
    rw [show Z ^ 15 = Z ^ 14 * Z from pow_succ ..] at hpow
    exact (mul_le_mul_of_nonneg_left hxz (by positivity)).trans hpow
  have hq : X ≤ N / Z := (le_div_iff₀ hz₀).mpr (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hz₁ hx₀.le).trans hzn)
  obtain ⟨r, h₁, h₂, h₃⟩ := phase_approximation θ (hx₁.le.trans hq)
  have hr : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hr₀ : (0 : ℝ) < r.den := by linarith
  have h₄ : |θ - r| * r.den * N ≤ Z := by
    rw [← mul_div_assoc, div_le_iff₀ hz₀, one_mul] at h₂
    exact h₂
  have hloss : 0 ≤ loss N θ r := sqrt_nonneg _
  have hlog := log_pos hx₁
  have hv {Y : ℝ} (hy : X ≤ Y) : (∏ p ∈ ⌊Y⌋₊.primesLE, (1 - (p : ℝ)⁻¹)) ≤ C / log X :=
    (hs Y (hx.trans hy)).trans (div_le_div_of_nonneg_left hc.le hlog (log_le_log hx₀ hy))
  have hv₀ (Y : ℝ) : 0 ≤ (∏ p ∈ ⌊Y⌋₊.primesLE, (1 - (p : ℝ)⁻¹)) :=
    (exp_pos _).le.trans (survival_bounds _ (fun _ hp => (Nat.mem_primesLE.mp hp).2)).1
  rcases le_total Z (r.den : ℝ) with hu | hu
  · have hq' := (le_div_iff₀ hz₀).mp h₁
    refine ⟨X, r, ⟨hxz, le_rfl, (mul_le_mul_of_nonneg_right (hxz.trans hz₁) hx₀.le).trans hzn,
      Or.inl ⟨rfl, h₃, hxz.trans hu, (mul_le_mul_of_nonneg_left hxz hr₀.le).trans hq'⟩⟩, ?_⟩
    intro m hm
    have he : 2 * X ^ (2 * k + 4) ≤ r.den := by
      refine le_trans (mul_le_mul_of_nonneg_right hx (by positivity)) ?_
      rw [mul_comm, ← pow_succ]
      exact hu
    refine (hf m k X θ r hx₁.le h₃ he).trans (add_le_add ?_ ?_)
    · have := hv₀ X
      have ht : L / a ^ k ≤ 2 * loss N θ r + (L / a ^ k + D / b ^ k) := by
        linarith [show 0 < D / b ^ k by positivity]
      gcongr
      exact hv le_rfl
    · have ht : X ^ (2 * k + 4) * r.den ≤ N / X :=
        (le_div_iff₀ hx₀).mpr (by rw [mul_comm _ (r.den : ℝ), mul_assoc, ← pow_succ]; exact hq')
      exact ht.trans (le_mul_of_one_le_left (by positivity) (by linarith [pi_pos]))
  · refine ⟨Z ^ 14, r, ⟨hxz, hxz.trans hz₁, hzn, Or.inr ⟨rfl, hu, h₄⟩⟩, ?_⟩
    intro m hm
    have hd' : |θ - r| ≤ 1 / 2 := by
      have he : 2 ≤ r.den * (N / Z) := le_trans (hx.trans hq)
        (le_mul_of_one_le_left (by positivity) hr)
      rw [mul_assoc] at h₂
      linarith [mul_le_mul_of_nonneg_left he (abs_nonneg (θ - r))]
    refine (hg m k _ θ r (hu.trans hz₁) hd').trans (add_le_add ?_ ?_)
    · let V := (∏ p ∈ ⌊Z ^ 14⌋₊.primesLE, (1 - (p : ℝ)⁻¹))
      have hV : 0 ≤ V := hv₀ _
      have hV' : V ≤ C / log X := hv (hxz.trans hz₁)
      calc
        _ ≤ V * (2 * loss N θ r * N) + D / b ^ k * V * m := by
          rw [div_eq_mul_one_div V, mul_assoc V]
          exact add_le_add (mul_le_mul_of_nonneg_left (main_drift θ r hm) hV) le_rfl
        _ ≤ V * (2 * loss N θ r * N) + D / b ^ k * V * N := by gcongr
        _ = (2 * loss N θ r + D / b ^ k) * V * N := by ring
        _ ≤ _ := by
          have ht : D / b ^ k ≤ L / a ^ k + D / b ^ k := le_add_of_nonneg_left (by positivity)
          gcongr
    · rw [mul_assoc (2 * π)]
      apply progression_error hx rfl hn hr₀ hu (by positivity)
      rw [mul_right_comm]
      exact le_trans (by gcongr) h₄

end MathlibExt.NumberTheory.PrimeClosure
