/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HenonWanderingDomain.Asymptotic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.LinearCombination

/-!
# Shadowing a pseudo-orbit through infinitely many tangencies

A pseudo-orbit of the second order recurrence `x (n + 2) = P (x (n + 1)) - δ x n` which follows a
hyperbolic itinerary except at a sequence of tangency times is shadowed by the true orbits of an
open set of initial conditions, provided the defects at the tangency times are small compared
with the inverse of the expansion over the next segment.
-/

public section

open Filter Topology Set Metric
open MathlibExt.Analysis.SeveralComplexVariablesShared

namespace MathlibExt.Dynamics.HenonWanderingDomain

private theorem quad_bound {Q ζ : ℂ} {K A B : ℝ} (hK : 0 ≤ K) (hQ : ‖Q‖ ≤ K * ‖ζ‖ ^ 2)
    (hζ : ‖ζ‖ ≤ A + 2 * B) : ‖Q‖ ≤ 2 * K * A ^ 2 + 8 * K * B ^ 2 := by
  have h6 : ‖ζ‖ ^ 2 ≤ (A + 2 * B) ^ 2 := by gcongr
  have h7 : (A + 2 * B) ^ 2 ≤ 2 * A ^ 2 + 8 * B ^ 2 := by nlinarith [sq_nonneg (A - 2 * B)]
  calc ‖Q‖ ≤ K * ‖ζ‖ ^ 2 := hQ
    _ ≤ K * (2 * A ^ 2 + 8 * B ^ 2) := by gcongr; exact h6.trans h7
    _ = _ := by ring

private theorem xi_step {ζ₀ ζ₁ ζ₂ p δ s₁ s₂ Q : ℂ} {Λ B : ℝ} (hrec : ζ₂ = p * ζ₁ - δ * ζ₀ + Q)
    (hs : s₁ * (p - s₂) = δ) (hm : ‖p - s₂‖ ≤ Λ / 2) (hΛ : 2 ≤ Λ) (hB : 0 ≤ B)
    (h : ‖ζ₁ - s₁ * ζ₀‖ ≤ B) (hQ : ‖Q‖ ≤ B) : ‖ζ₂ - s₂ * ζ₁‖ ≤ Λ * B := by
  have e1 : ζ₂ - s₂ * ζ₁ = (p - s₂) * (ζ₁ - s₁ * ζ₀) + Q := by
    rw [hrec]
    linear_combination ζ₀ * hs
  have h8 : ‖(p - s₂) * (ζ₁ - s₁ * ζ₀)‖ ≤ Λ / 2 * B := by
    rw [norm_mul]
    exact mul_le_mul hm h (norm_nonneg _) (by linarith)
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add h8 hQ).trans ?_)
  nlinarith

private theorem omega_step {ζ₀ ζ₁ ζ₂ p δ r₁ r₂ Q : ℂ} {ϑ C q : ℝ}
    (hrec : ζ₂ = p * ζ₁ - δ * ζ₀ + Q) (hr : r₂ * (p - δ * r₁) = 1) (hr1 : ‖r₂‖ ≤ 1)
    (hδr : ‖δ * r₂‖ ≤ ϑ / 2) (h : ‖ζ₀ - r₁ * ζ₁‖ ≤ C) (hQ : ‖Q‖ ≤ q) :
    ‖ζ₁ - r₂ * ζ₂‖ ≤ ϑ / 2 * C + q := by
  have e3 : ζ₁ - r₂ * ζ₂ = (δ * r₂) * (ζ₀ - r₁ * ζ₁) - r₂ * Q := by
    rw [hrec]
    linear_combination (-ζ₁) * hr
  have h15 : ‖(δ * r₂) * (ζ₀ - r₁ * ζ₁)‖ ≤ ϑ / 2 * C := by
    rw [norm_mul]
    exact mul_le_mul hδr h (norm_nonneg _) ((norm_nonneg _).trans hδr)
  have h16 : ‖r₂ * Q‖ ≤ q := by
    rw [norm_mul]
    calc _ ≤ 1 * ‖Q‖ := by gcongr
      _ ≤ _ := by rw [one_mul]; exact hQ
  rw [e3]
  exact (norm_sub_le _ _).trans (add_le_add h15 h16)

private theorem zeta_step {ζ₁ ζ₂ s₂ : ℂ} {Λ A B σ : ℝ} (hξ : ‖ζ₂ - s₂ * ζ₁‖ ≤ Λ * B)
    (hs : ‖s₂‖ ≤ σ) (hB : 0 ≤ B) (hσ : 2 * σ ≤ Λ) (h : ‖ζ₁‖ ≤ A + 2 * B) :
    ‖ζ₂‖ ≤ σ * A + 2 * (Λ * B) := by
  have e2 : ζ₂ = (ζ₂ - s₂ * ζ₁) + s₂ * ζ₁ := by ring
  have h12 : ‖s₂ * ζ₁‖ ≤ σ * (A + 2 * B) := by
    rw [norm_mul]
    exact mul_le_mul hs h (norm_nonneg _) ((norm_nonneg _).trans hs)
  rw [e2]
  refine (norm_add_le _ _).trans ((add_le_add hξ h12).trans ?_)
  nlinarith

private theorem base_step {ζ₀ ζ₁ ζ₂ p δ r₁ s₂ Q E : ℂ} {K w e Ω X : ℝ} (hK : 0 ≤ K)
    (hrec : ζ₂ = p * ζ₁ - δ * ζ₀ + Q - E) (tang : p = s₂ + δ * r₁)
    (hQ : ‖Q‖ ≤ K * ‖ζ₁‖ ^ 2) (hE : ‖E‖ ≤ e) (hζ : ‖ζ₁‖ ≤ w) (hω : ‖ζ₀ - r₁ * ζ₁‖ ≤ Ω)
    (hX : X = 4 * K * w ^ 2 + e + ‖δ‖ * Ω) : ‖ζ₂ - s₂ * ζ₁‖ ≤ X := by
  have e1 : ζ₂ - s₂ * ζ₁ = Q - E - δ * (ζ₀ - r₁ * ζ₁) := by
    rw [hrec, tang]; ring
  have hq' : K * ‖ζ₁‖ ^ 2 ≤ K * w ^ 2 := by gcongr
  have h1 : ‖δ * (ζ₀ - r₁ * ζ₁)‖ ≤ ‖δ‖ * Ω := by rw [norm_mul]; gcongr
  have h2 : 0 ≤ K * w ^ 2 := by positivity
  rw [e1, hX]
  refine (norm_sub_le _ _).trans ?_
  have h3 := norm_sub_le Q E
  linarith

private theorem scalar_one {K w A X : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hAw : A ≤ w)
    (hX : 4 * K * w ^ 2 ≤ X) : 2 * K * A ^ 2 ≤ X / 2 := by
  have h1 : A ^ 2 ≤ w ^ 2 := by gcongr
  have h2 : 2 * K * A ^ 2 ≤ 2 * K * w ^ 2 := by gcongr
  linarith

private theorem scalar_two {K B : ℝ} (hB : 0 ≤ B) (h : 16 * K * B ≤ 1) :
    8 * K * B ^ 2 ≤ B / 2 := by
  have h1 : (16 * K * B) * B ≤ 1 * B := by gcongr
  nlinarith

private theorem scalar_three {K A B w : ℝ} (hK : 1 ≤ K) (hB : 0 ≤ B) (hAw : A ≤ w)
    (hw : w ≤ 1 / 8) (h : 16 * K * B ≤ 1) : A + 2 * B ≤ 1 := by
  have h1 : 16 * 1 * B ≤ 16 * K * B := by gcongr
  linarith

private theorem scalar_four {K w a b : ℝ} (hw : 0 ≤ w) (hab : a ^ 2 ≤ b)
    (hw8 : 2 * K * w ≤ 1) : 2 * K * (a * w) ^ 2 ≤ b * w := by
  calc 2 * K * (a * w) ^ 2 = a ^ 2 * (w * (2 * K * w)) := by ring
    _ ≤ a ^ 2 * (w * 1) := by gcongr
    _ ≤ b * (w * 1) := by gcongr
    _ = _ := by ring

-- The three estimates along a segment, `i` steps after the tangency.
private theorem segment_main {P P' : ℂ → ℂ} {δ : ℂ} {K Λ σ ϑ : ℝ} {z s r x : ℕ → ℂ} {t N : ℕ}
    {w Ω e X : ℝ} (hK : 1 ≤ K) (hΛ : 2 ≤ Λ) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hϑ : σ ^ 2 ≤ ϑ)
    (hϑ1 : ϑ ≤ 1)
    (taylor : ∀ n, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖P (z n + ζ) - P (z n) - P' (z n) * ζ‖ ≤ K * ‖ζ‖ ^ 2)
    (hx : ∀ n, x (n + 2) = P (x (n + 1)) - δ * x n)
    (reg : ∀ i, i + 1 < N → z (t + 1 + i + 2) = P (z (t + 1 + i + 1)) - δ * z (t + 1 + i))
    (crit : ‖z (t + 2) - (P (z (t + 1)) - δ * z t)‖ ≤ e)
    (hs : ∀ i, i + 1 < N →
      s (t + 1 + i + 1) * (P' (z (t + 1 + i + 1)) - s (t + 1 + i + 2)) = δ)
    (hr : ∀ i, i + 1 < N →
      r (t + 1 + i + 2) * (P' (z (t + 1 + i + 1)) - δ * r (t + 1 + i + 1)) = 1)
    (hr0 : r (t + 2) = 0) (tang : P' (z (t + 1)) = s (t + 2) + δ * r (t + 1))
    (hsσ : ∀ n, ‖s n‖ ≤ σ) (hr1 : ∀ n, ‖r n‖ ≤ 1) (hδr : ∀ n, ‖δ * r n‖ ≤ ϑ / 2)
    (hm : ∀ i, i + 1 < N → ‖P' (z (t + 1 + i + 1)) - s (t + 1 + i + 2)‖ ≤ Λ / 2)
    (hX : X = 4 * K * w ^ 2 + e + ‖δ‖ * Ω) (hw : 0 ≤ w) (hw8 : 8 * K * w ≤ 1) (hX0 : 0 ≤ X)
    (hXw : 4 * K * w ^ 2 ≤ X) (hpow : ∀ i, i + 1 ≤ N → 16 * K * (Λ ^ i * X) ≤ 1)
    (h0 : ‖x (t + 1) - z (t + 1)‖ ≤ w)
    (h0' : ‖(x t - z t) - r (t + 1) * (x (t + 1) - z (t + 1))‖ ≤ Ω) :
    ∀ i, i + 1 ≤ N →
      ‖x (t + 1 + i + 1) - z (t + 1 + i + 1)‖ ≤ σ ^ (i + 1) * w + 2 * (Λ ^ i * X) ∧
      ‖(x (t + 1 + i + 1) - z (t + 1 + i + 1)) -
        s (t + 1 + i + 1) * (x (t + 1 + i) - z (t + 1 + i))‖ ≤ Λ ^ i * X ∧
      ‖(x (t + 1 + i) - z (t + 1 + i)) -
        r (t + 1 + i + 1) * (x (t + 1 + i + 1) - z (t + 1 + i + 1))‖ ≤
        2 * ϑ ^ i * w + 16 * K * (Λ ^ i * X) ^ 2 := by
  have hK0 : 0 ≤ K := by linarith
  have hϑ0 : 0 ≤ ϑ := (sq_nonneg σ).trans hϑ
  have hw1 : w ≤ 1 / 8 := by nlinarith
  intro i
  induction i with
  | zero =>
    intro _
    have hq := taylor (t + 1) (x (t + 1) - z (t + 1)) (h0.trans (by linarith))
    have hxi : ‖(x (t + 2) - z (t + 2)) - s (t + 2) * (x (t + 1) - z (t + 1))‖ ≤ X := by
      refine base_step hK0 (p := P' (z (t + 1))) (E := z (t + 2) - (P (z (t + 1)) - δ * z t))
        ?_ tang hq crit h0 h0' hX
      rw [hx t, add_sub_cancel]
      ring
    refine ⟨?_, by simpa using hxi, ?_⟩
    · have := zeta_step (Λ := 2) (A := w) (B := X) (σ := σ) (hxi.trans (by linarith)) (hsσ _) hX0
        (by linarith) (h0.trans (by linarith))
      have e2 : x (t + 2) - z (t + 2) = ((x (t + 2) - z (t + 2)) -
        s (t + 2) * (x (t + 1) - z (t + 1))) + s (t + 2) * (x (t + 1) - z (t + 1)) := by ring
      have h3 : ‖s (t + 2) * (x (t + 1) - z (t + 1))‖ ≤ σ * w := by
        rw [norm_mul]
        exact mul_le_mul (hsσ _) h0 (norm_nonneg _) hσ
      have h4 : ‖x (t + 2) - z (t + 2)‖ ≤ X + σ * w := by
        rw [e2]
        exact (norm_add_le _ _).trans (add_le_add hxi h3)
      simp only [add_zero, zero_add, pow_one, pow_zero, one_mul]
      linarith
    · have h5 : (0 : ℝ) ≤ 16 * K * X ^ 2 := by positivity
      simp only [add_zero, hr0, zero_mul, sub_zero, pow_zero, mul_one, one_mul]
      linarith
  | succ i ih =>
    intro hi
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
    have hi' : i + 1 < N := by omega
    have hsm := hpow i (by omega)
    have hσi : σ ^ (i + 1) ≤ 1 := pow_le_one₀ hσ hσ1
    have hA0 : 0 ≤ σ ^ (i + 1) * w := by positivity
    have hAw : σ ^ (i + 1) * w ≤ w := by nlinarith
    have hB0 : 0 ≤ Λ ^ i * X := by positivity
    have hXB : X ≤ Λ ^ i * X := by
      have : 1 ≤ Λ ^ i := one_le_pow₀ (by linarith)
      nlinarith
    have hA2 : 2 * K * (σ ^ (i + 1) * w) ^ 2 ≤ ϑ ^ (i + 1) * w := by
      refine scalar_four hw ?_ (by nlinarith)
      rw [← pow_mul, mul_comm, pow_mul]
      gcongr
    have hAX := scalar_one hK0 hA0 hAw hXw
    generalize hBdef : Λ ^ i * X = B at *
    generalize hAdef : σ ^ (i + 1) * w = A at *
    have hB2 := scalar_two hB0 hsm
    have hz1 : ‖x (t + 1 + i + 1) - z (t + 1 + i + 1)‖ ≤ 1 :=
      ih1.trans (scalar_three hK hB0 hAw hw1 hsm)
    have hQ := quad_bound hK0 (taylor (t + 1 + i + 1) _ hz1) ih1
    have hrec : x (t + 1 + (i + 1) + 1) - z (t + 1 + (i + 1) + 1) =
        P' (z (t + 1 + i + 1)) * (x (t + 1 + i + 1) - z (t + 1 + i + 1)) -
          δ * (x (t + 1 + i) - z (t + 1 + i)) +
          (P (z (t + 1 + i + 1) + (x (t + 1 + i + 1) - z (t + 1 + i + 1))) -
            P (z (t + 1 + i + 1)) -
            P' (z (t + 1 + i + 1)) * (x (t + 1 + i + 1) - z (t + 1 + i + 1))) := by
      have h2 : x (t + 1 + (i + 1) + 1) = P (x (t + 1 + i + 1)) - δ * x (t + 1 + i) :=
        hx (t + 1 + i)
      have h3 : z (t + 1 + (i + 1) + 1) = P (z (t + 1 + i + 1)) - δ * z (t + 1 + i) := reg i hi'
      rw [h2, h3, add_sub_cancel]
      ring
    have hxi := xi_step hrec (hs i hi') (hm i hi') hΛ hB0 ih2 (hQ.trans (by linarith))
    have hζ' := zeta_step hxi (hsσ _) hB0 (by linarith) ih1
    have hom := omega_step hrec (hr i hi') (hr1 _) (hδr _) ih3 hQ
    have hBs : Λ ^ (i + 1) * X = Λ * B := by rw [← hBdef]; ring
    rw [hBs]
    refine ⟨hζ'.trans (le_of_eq ?_), hxi, hom.trans ?_⟩
    · rw [← hAdef]; ring
    · have h26 : ϑ / 2 * (2 * ϑ ^ i * w + 16 * K * B ^ 2) =
          ϑ ^ (i + 1) * w + ϑ * (8 * K * B ^ 2) := by ring
      have h27 : ϑ * (8 * K * B ^ 2) ≤ 1 * (8 * K * B ^ 2) := by gcongr
      have h28 : 16 * K * B ^ 2 ≤ 16 * K * (Λ * B) ^ 2 := by
        have : B ≤ Λ * B := by nlinarith
        gcongr
      rw [h26]
      linarith

-- One segment of the shadowing estimate. Here `z`, `s`, `r` are the pseudo-orbit with its stable
-- and unstable slopes, `x` is a true orbit, `t + 1` is the tangency time and `N` the length of the
-- segment.
private theorem segment_step {P P' : ℂ → ℂ} {δ : ℂ} {K Λ σ ϑ : ℝ} {z s r x : ℕ → ℂ} {t N : ℕ}
    {w w' Ω Ω' e X : ℝ} (hK : 1 ≤ K) (hΛ : 2 ≤ Λ) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hϑ : σ ^ 2 ≤ ϑ)
    (hϑ1 : ϑ ≤ 1) (hN : 1 ≤ N)
    (taylor : ∀ n, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖P (z n + ζ) - P (z n) - P' (z n) * ζ‖ ≤ K * ‖ζ‖ ^ 2)
    (hx : ∀ n, x (n + 2) = P (x (n + 1)) - δ * x n)
    (reg : ∀ i, i + 1 < N → z (t + 1 + i + 2) = P (z (t + 1 + i + 1)) - δ * z (t + 1 + i))
    (crit : ‖z (t + 2) - (P (z (t + 1)) - δ * z t)‖ ≤ e)
    (hs : ∀ i, i + 1 < N →
      s (t + 1 + i + 1) * (P' (z (t + 1 + i + 1)) - s (t + 1 + i + 2)) = δ)
    (hr : ∀ i, i + 1 < N →
      r (t + 1 + i + 2) * (P' (z (t + 1 + i + 1)) - δ * r (t + 1 + i + 1)) = 1)
    (hr0 : r (t + 2) = 0) (tang : P' (z (t + 1)) = s (t + 2) + δ * r (t + 1))
    (hsσ : ∀ n, ‖s n‖ ≤ σ) (hr1 : ∀ n, ‖r n‖ ≤ 1) (hδr : ∀ n, ‖δ * r n‖ ≤ ϑ / 2)
    (hm : ∀ i, i + 1 < N → ‖P' (z (t + 1 + i + 1)) - s (t + 1 + i + 2)‖ ≤ Λ / 2)
    (hX : X = 4 * K * w ^ 2 + e + ‖δ‖ * Ω) (hw : 0 ≤ w) (hw8 : 8 * K * w ≤ 1)
    (hw8' : 8 * K * w' ≤ 1) (hΩ : 0 ≤ Ω)
    (c1 : σ ^ N * w + 2 * (Λ ^ (N - 1) * X) ≤ w')
    (c2 : 2 * ϑ ^ (N - 1) * w + 16 * K * (Λ ^ (N - 1) * X) ^ 2 ≤ Ω')
    (h0 : ‖x (t + 1) - z (t + 1)‖ ≤ w)
    (h0' : ‖(x t - z t) - r (t + 1) * (x (t + 1) - z (t + 1))‖ ≤ Ω) :
    (∀ j ≤ N, ‖x (t + 1 + j) - z (t + 1 + j)‖ ≤ w + w') ∧
      ‖x (t + 1 + N) - z (t + 1 + N)‖ ≤ w' ∧
      ‖(x (t + N) - z (t + N)) - r (t + 1 + N) * (x (t + 1 + N) - z (t + 1 + N))‖ ≤ Ω' := by
  have he : 0 ≤ e := (norm_nonneg _).trans crit
  have hK0 : 0 < K := by linarith
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hXw : 4 * K * w ^ 2 ≤ X := by
    rw [hX]; have : 0 ≤ ‖δ‖ * Ω := by positivity
    linarith
  have hw'0 : 0 ≤ w' := le_trans (by positivity) c1
  have hpow : ∀ i, i + 1 ≤ N → 2 * (Λ ^ i * X) ≤ w' := by
    intro i hi
    have h1 : Λ ^ i ≤ Λ ^ (N - 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : 0 ≤ σ ^ N * w := by positivity
    have h3 : Λ ^ i * X ≤ Λ ^ (N - 1) * X := by gcongr
    linarith
  have main := segment_main hK hΛ hσ hσ1 hϑ hϑ1 taylor hx reg crit hs hr hr0 tang hsσ hr1 hδr hm hX
    hw hw8 hX0 hXw (fun i hi => by have := hpow i hi; nlinarith) h0 h0'
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rcases j with _ | i
    · simpa using h0.trans (by linarith)
    · obtain ⟨h1, -, -⟩ := main i hj
      refine h1.trans ?_
      have h2 := hpow i hj
      have hσi : σ ^ (i + 1) ≤ 1 := pow_le_one₀ hσ hσ1
      nlinarith
  · exact (main M le_rfl).1.trans c1
  · have := (main M le_rfl).2.2.trans c2
    rwa [show t + (M + 1) = t + 1 + M by ring]

/-- Data of a pseudo-orbit `z` of `x (n + 2) = P (x (n + 1)) - δ * x n`, where `P'` plays the role
of the derivative of `P`, with stable slopes `s` and unstable slopes `r`. The two directions are
tangent at the times `T k + 1`; in between, the slopes satisfy their recurrences and the expansion
factors are at most `Λ / 2`, and at all times `‖s n‖ ≤ σ`, `‖r n‖ ≤ 1` and `‖δ * r n‖ ≤ ϑ / 2`.
The defects `e k` of the pseudo-orbit at the tangency times are small compared with the admissible
errors `w k`, `Ω k`. -/
structure TangentChain (P P' : ℂ → ℂ) (δ : ℂ) (K Λ σ ϑ : ℝ) (T N : ℕ → ℕ) (z s r : ℕ → ℂ)
    (w Ω e : ℕ → ℝ) : Prop where
  /-- The constant `K` of the Taylor remainder is at least `1`. -/
  one_le_K : 1 ≤ K
  /-- The bound `Λ` for the expansion is at least `2`. -/
  two_le_Λ : 2 ≤ Λ
  /-- The bound `σ` for the stable slopes is nonnegative. -/
  σ_nonneg : 0 ≤ σ
  /-- The bound `σ` for the stable slopes is at most `1`. -/
  σ_le_one : σ ≤ 1
  /-- The square of `σ` is at most `ϑ`. -/
  σ_sq_le : σ ^ 2 ≤ ϑ
  /-- The number `ϑ` is at most `1`. -/
  ϑ_le_one : ϑ ≤ 1
  /-- The first tangency time is `T 0 + 1 = 1`. -/
  T_zero : T 0 = 0
  /-- `N k` is the length of the segment between the tangency times with indices `k` and `k + 1`. -/
  T_succ : ∀ k, T (k + 1) = T k + N k
  /-- The segments have length at least `1`. -/
  one_le_N : ∀ k, 1 ≤ N k
  /-- The lengths of the segments tend to infinity. -/
  tendsto_N : Tendsto N atTop atTop
  /-- The remainder of the first order Taylor formula for `P` at the points of the pseudo-orbit is
  quadratic with constant `K`, for increments of norm at most `1`. -/
  taylor : ∀ n, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖P (z n + ζ) - P (z n) - P' (z n) * ζ‖ ≤ K * ‖ζ‖ ^ 2
  /-- The recurrence holds exactly at the times strictly between two consecutive tangency times. -/
  reg : ∀ k i, i + 1 < N k →
    z (T k + 1 + i + 2) = P (z (T k + 1 + i + 1)) - δ * z (T k + 1 + i)
  /-- The defect of the recurrence at the tangency time with index `k` is at most `e k`. -/
  crit : ∀ k, ‖z (T k + 2) - (P (z (T k + 1)) - δ * z (T k))‖ ≤ e k
  /-- The equation for the stable slopes at the times strictly between two consecutive tangency
  times. -/
  s_eq : ∀ k i, i + 1 < N k →
    s (T k + 1 + i + 1) * (P' (z (T k + 1 + i + 1)) - s (T k + 1 + i + 2)) = δ
  /-- The equation for the unstable slopes, linking those at a time strictly between two consecutive
  tangency times and at the following time. -/
  r_eq : ∀ k i, i + 1 < N k →
    r (T k + 1 + i + 2) * (P' (z (T k + 1 + i + 1)) - δ * r (T k + 1 + i + 1)) = 1
  /-- The unstable slope after a tangency time is `0`. -/
  r_start : ∀ k, r (T k + 2) = 0
  /-- The tangency of the stable and the unstable direction at the times `T k + 1`. -/
  tang : ∀ k, P' (z (T k + 1)) = s (T k + 2) + δ * r (T k + 1)
  /-- The stable slopes have norm at most `σ`. -/
  s_le : ∀ n, ‖s n‖ ≤ σ
  /-- The unstable slopes have norm at most `1`. -/
  r_le : ∀ n, ‖r n‖ ≤ 1
  /-- The products of `δ` with the unstable slopes have norm at most `ϑ / 2`. -/
  δr_le : ∀ n, ‖δ * r n‖ ≤ ϑ / 2
  /-- The expansion at the times strictly between two consecutive tangency times is at most
  `Λ / 2`. -/
  mult_le : ∀ k i, i + 1 < N k →
    ‖P' (z (T k + 1 + i + 1)) - s (T k + 1 + i + 2)‖ ≤ Λ / 2
  /-- The admissible errors `w k` are positive. -/
  w_pos : ∀ k, 0 < w k
  /-- The admissible errors `Ω k` are positive. -/
  Ω_pos : ∀ k, 0 < Ω k
  /-- The admissible errors `w k` are at most `1 / (8 * K)`. -/
  w_le : ∀ k, 8 * K * w k ≤ 1
  /-- The admissible errors `w k` tend to `0`. -/
  tendsto_w : Tendsto w atTop (𝓝 0)
  /-- The admissible error `w (k + 1)` dominates the error produced by the segment with index
  `k`. -/
  w_succ : ∀ k, σ ^ N k * w k +
    2 * (Λ ^ (N k - 1) * (4 * K * w k ^ 2 + e k + ‖δ‖ * Ω k)) ≤ w (k + 1)
  /-- The admissible error `Ω (k + 1)` dominates the error produced by the segment with index
  `k`. -/
  Ω_succ : ∀ k, 2 * ϑ ^ (N k - 1) * w k +
    16 * K * (Λ ^ (N k - 1) * (4 * K * w k ^ 2 + e k + ‖δ‖ * Ω k)) ^ 2 ≤ Ω (k + 1)
  /-- The pseudo-orbit is bounded. -/
  bounded : ∃ M, ∀ n, ‖z n‖ ≤ M
  /-- The positions at the times strictly between two consecutive tangency times are at a distance
  from the position at the first of the two which is bounded below by a positive constant, the same
  for all segments. -/
  separated : ∃ η > 0, ∀ k j, 1 ≤ j → j < N k → η ≤ ‖z (T k + 1 + j) - z (T k + 1)‖

namespace TangentChain

variable {P P' : ℂ → ℂ} {δ : ℂ} {K Λ σ ϑ : ℝ} {T N : ℕ → ℕ} {z s r : ℕ → ℂ} {w Ω e : ℕ → ℝ}

private theorem shadow (h : TangentChain P P' δ K Λ σ ϑ T N z s r w Ω e) {x : ℕ → ℂ}
    (hx : ∀ n, x (n + 2) = P (x (n + 1)) - δ * x n) (h0 : ‖x 1 - z 1‖ ≤ w 0)
    (h0' : ‖(x 0 - z 0) - r 1 * (x 1 - z 1)‖ ≤ Ω 0) (k : ℕ) :
    ‖x (T k + 1) - z (T k + 1)‖ ≤ w k ∧
      ‖(x (T k) - z (T k)) - r (T k + 1) * (x (T k + 1) - z (T k + 1))‖ ≤ Ω k := by
  induction k with
  | zero => simpa [h.T_zero] using ⟨h0, h0'⟩
  | succ k ih =>
    have := segment_step h.one_le_K h.two_le_Λ h.σ_nonneg h.σ_le_one h.σ_sq_le h.ϑ_le_one
      (h.one_le_N k) h.taylor hx (h.reg k) (h.crit k) (h.s_eq k) (h.r_eq k) (h.r_start k) (h.tang k)
      h.s_le h.r_le h.δr_le (h.mult_le k) rfl (h.w_pos k).le (h.w_le k) (h.w_le (k + 1))
      (h.Ω_pos k).le (h.w_succ k) (h.Ω_succ k) ih.1 ih.2
    rw [h.T_succ, show T k + N k + 1 = T k + 1 + N k by ring]
    exact this.2

private theorem shadow_all (h : TangentChain P P' δ K Λ σ ϑ T N z s r w Ω e) {x : ℕ → ℂ}
    (hx : ∀ n, x (n + 2) = P (x (n + 1)) - δ * x n) (h0 : ‖x 1 - z 1‖ ≤ w 0)
    (h0' : ‖(x 0 - z 0) - r 1 * (x 1 - z 1)‖ ≤ Ω 0) (k : ℕ) :
    ∀ j ≤ N k, ‖x (T k + 1 + j) - z (T k + 1 + j)‖ ≤ w k + w (k + 1) :=
  (segment_step h.one_le_K h.two_le_Λ h.σ_nonneg h.σ_le_one h.σ_sq_le h.ϑ_le_one
      (h.one_le_N k) h.taylor hx (h.reg k) (h.crit k) (h.s_eq k) (h.r_eq k) (h.r_start k) (h.tang k)
      h.s_le h.r_le h.δr_le (h.mult_le k) rfl (h.w_pos k).le (h.w_le k) (h.w_le (k + 1))
      (h.Ω_pos k).le (h.w_succ k) (h.Ω_succ k) (h.shadow hx h0 h0' k).1
      (h.shadow hx h0 h0' k).2).1

private theorem exists_segment (h : TangentChain P P' δ K Λ σ ϑ T N z s r w Ω e) (k₀ n : ℕ)
    (hn : T k₀ + 1 ≤ n) : ∃ k ≥ k₀, ∃ j ≤ N k, n = T k + 1 + j := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨k₀, le_rfl, 0, Nat.zero_le _, rfl⟩
  | succ n _ ih =>
    obtain ⟨k, hk, j, hj, rfl⟩ := ih
    rcases hj.lt_or_eq with hj | rfl
    · exact ⟨k, hk, j + 1, hj, by ring⟩
    · exact ⟨k + 1, by omega, 1, h.one_le_N _, by rw [h.T_succ]; ring⟩

private theorem tendsto_sub (h : TangentChain P P' δ K Λ σ ϑ T N z s r w Ω e) {x : ℕ → ℂ}
    (hx : ∀ n, x (n + 2) = P (x (n + 1)) - δ * x n) (h0 : ‖x 1 - z 1‖ ≤ w 0)
    (h0' : ‖(x 0 - z 0) - r 1 * (x 1 - z 1)‖ ≤ Ω 0) :
    Tendsto (fun n => x n - z n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h2 : Tendsto (fun k => w k + w (k + 1)) atTop (𝓝 0) := by
    simpa using h.tendsto_w.add (h.tendsto_w.comp (tendsto_add_atTop_nat 1))
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp h2) ε hε
  refine ⟨T k₀ + 1, fun n hn => ?_⟩
  obtain ⟨k, hk, j, hj, rfl⟩ := h.exists_segment k₀ n hn
  rw [dist_zero_right]
  refine (h.shadow_all hx h0 h0' k j hj).trans_lt ?_
  have := hk₀ k hk
  rw [dist_zero_right] at this
  exact (le_abs_self _).trans_lt this

private theorem sub_le (h : TangentChain P P' δ K Λ σ ϑ T N z s r w Ω e) {x : ℕ → ℂ}
    (hx : ∀ n, x (n + 2) = P (x (n + 1)) - δ * x n) (h0 : ‖x 1 - z 1‖ ≤ w 0)
    (h0' : ‖(x 0 - z 0) - r 1 * (x 1 - z 1)‖ ≤ Ω 0) (n : ℕ) : ‖x n - z n‖ ≤ 1 + Ω 0 := by
  have hw1 : ∀ k, w k ≤ 1 / 8 := fun k => by
    nlinarith [h.w_le k, h.one_le_K, h.w_pos k]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e1 : x 0 - z 0 = ((x 0 - z 0) - r 1 * (x 1 - z 1)) + r 1 * (x 1 - z 1) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have : ‖r 1 * (x 1 - z 1)‖ ≤ 1 * w 0 := by
      rw [norm_mul]
      exact mul_le_mul (h.r_le 1) h0 (norm_nonneg _) zero_le_one
    linarith [hw1 0]
  · obtain ⟨k, -, j, hj, rfl⟩ := h.exists_segment 0 n (by rw [h.T_zero]; omega)
    have := h.shadow_all hx h0 h0' k j hj
    linarith [hw1 k, hw1 (k + 1), h.Ω_pos 0]

/-- A tangent chain produces a wandering Fatou component. If `P` is an entire function and `δ ≠ 0`,
and `P`, `P'`, `δ` admit data satisfying `TangentChain`, the map `(x, y) ↦ (P x - δ * y, x)` has a
point `x₀` whose component in the bounded-iterate Fatou set has pairwise disjoint forward images. -/
theorem exists_wandering (h : TangentChain P P' δ K Λ σ ϑ T N z s r w Ω e) (hδ : δ ≠ 0)
    (hP : Differentiable ℂ P) :
    ∃ x₀ ∈ fatouSet fun v : Fin 2 → ℂ => ![P (v 0) - δ * v 1, 1 * v 0], ∀ n m : ℕ, n ≠ m →
      Disjoint ((fun v : Fin 2 → ℂ => ![P (v 0) - δ * v 1, 1 * v 0])^[n] ''
          connectedComponentIn (fatouSet fun v : Fin 2 → ℂ => ![P (v 0) - δ * v 1, 1 * v 0]) x₀)
        ((fun v : Fin 2 → ℂ => ![P (v 0) - δ * v 1, 1 * v 0])^[m] ''
          connectedComponentIn (fatouSet fun v : Fin 2 → ℂ => ![P (v 0) - δ * v 1, 1 * v 0])
            x₀) := by
  set F : (Fin 2 → ℂ) → Fin 2 → ℂ := fun v => ![P (v 0) - δ * v 1, 1 * v 0] with hF
  have hFd : Differentiable ℂ F := by
    rw [differentiable_pi]
    intro i
    fin_cases i
    · simp only [hF, Fin.zero_eta, Matrix.cons_val_zero]
      fun_prop
    · simp only [hF, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fun_prop
  have hFi : Function.Injective F := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [hF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul] at h0 h1
    rw [h1] at h0
    have h2 : u 1 = v 1 := mul_left_cancel₀ hδ (sub_right_injective h0)
    ext i
    fin_cases i
    · exact h1
    · exact h2
  -- the orbit of a point, as a scalar sequence
  let X : (Fin 2 → ℂ) → ℕ → ℂ := fun v n => (F^[n] v) 1
  have hX0 : ∀ v n, (F^[n] v) 0 = X v (n + 1) := by
    intro v n
    simp [X, Function.iterate_succ_apply', hF]
  have hXrec : ∀ v n, X v (n + 2) = P (X v (n + 1)) - δ * X v n := by
    intro v n
    rw [← hX0 v (n + 1), Function.iterate_succ_apply', ← hX0 v n]
    simp [X, hF]
  let D : Set (Fin 2 → ℂ) := {v | ‖v 0 - z 1‖ < w 0 ∧ ‖(v 1 - z 0) - r 1 * (v 0 - z 1)‖ < Ω 0}
  have hDo : IsOpen D := by
    exact (isOpen_lt (by fun_prop) continuous_const).and
      (isOpen_lt (by fun_prop) continuous_const)
  let x₀ : Fin 2 → ℂ := ![z 1, z 0]
  have hx₀ : x₀ ∈ D := by
    simp [D, x₀, h.w_pos 0, h.Ω_pos 0]
  have hstart : ∀ v ∈ D, ‖X v 1 - z 1‖ ≤ w 0 ∧ ‖(X v 0 - z 0) - r 1 * (X v 1 - z 1)‖ ≤ Ω 0 := by
    intro v hv
    have e1 : X v 1 = v 0 := by rw [← hX0 v 0]; rfl
    have e0 : X v 0 = v 1 := rfl
    rw [e1, e0]
    exact ⟨hv.1.le, hv.2.le⟩
  obtain ⟨M, hM⟩ := h.bounded
  have hbound : ∀ v ∈ D, ∀ n, ‖X v n‖ ≤ 1 + Ω 0 + M := by
    intro v hv n
    have h1 := h.sub_le (hXrec v) (hstart v hv).1 (hstart v hv).2 n
    have e1 : X v n = (X v n - z n) + z n := by ring
    rw [e1]
    exact (norm_add_le _ _).trans (add_le_add h1 (hM n))
  have hlim : ∀ v ∈ D, Tendsto (fun n => X v n - z n) atTop (𝓝 0) := fun v hv =>
    h.tendsto_sub (hXrec v) (hstart v hv).1 (hstart v hv).2
  have key := disjoint_image_of_asymptotic hFd hFi hDo hx₀ (M := 1 + Ω 0 + M) ?_ ?_ ?_
  · exact ⟨x₀, key.1, key.2⟩
  · intro k v hv
    have hnn : 0 ≤ 1 + Ω 0 + M := (norm_nonneg _).trans (hbound v hv 0)
    rw [pi_norm_le_iff_of_nonneg hnn]
    intro i
    fin_cases i
    · exact (hX0 v k) ▸ hbound v hv (k + 1)
    · exact hbound v hv k
  · intro v hv
    have h1 := (hlim v hv).sub (hlim x₀ hx₀)
    simp only [sub_sub_sub_cancel_right, sub_zero] at h1
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · have h2 := h1.comp (tendsto_add_atTop_nat 1)
      refine h2.congr fun n => ?_
      simp [← hX0]
    · exact h1
  · intro q hq hcon
    have h1 : Tendsto (fun n => X x₀ (n + q) - X x₀ n) atTop (𝓝 0) := (tendsto_pi_nhds.mp hcon) 1
    have h2 : Tendsto (fun n => z (n + q) - z n) atTop (𝓝 0) := by
      have h3 := (h1.sub ((hlim x₀ hx₀).comp (tendsto_add_atTop_nat q))).add (hlim x₀ hx₀)
      simp only [sub_zero, add_zero] at h3
      refine h3.congr fun n => ?_
      simp only [Function.comp_apply]
      ring
    obtain ⟨η, hη, hsep⟩ := h.separated
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp h2) η hη
    have hTk : ∀ k, k ≤ T k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih => rw [h.T_succ]; have := h.one_le_N k; omega
    obtain ⟨k, hk1, hk2⟩ :=
      ((h.tendsto_N.eventually_gt_atTop q).and (eventually_ge_atTop n₀)).exists
    have h4 := hn₀ (T k + 1) (by have := hTk k; omega)
    rw [dist_zero_right] at h4
    exact absurd (hsep k q hq hk1) (not_le.mpr h4)

end TangentChain

end MathlibExt.Dynamics.HenonWanderingDomain
