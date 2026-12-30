/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomMatrix.TracyWidom.GeneralShape

/-! # Tests for the Tracy–Widom limit of the operator norm of Gaussian matrices -/

open Filter Topology MathlibExt.Probability.TracyWidom

-- Wide matrices with `n / p → 0`, which no hypothesis `n / p → γ ≥ 1` covers.
example {Q : ℝ → ℝ} (H : HastingsMcLeod Q) (s : ℝ) :
    Tendsto (fun k : ℕ => opNormSqCdf (Fin k) (Fin (k * k))
      (centring ((k : ℝ) - 1) ((k * k : ℕ) : ℝ) + scaling ((k : ℝ) - 1) ((k * k : ℕ) : ℝ) * s))
      atTop (𝓝 (Real.exp (-(1 / 2) * twExponent Q s))) :=
  tendsto_opNormSqCdf (n := fun k : ℕ => k) (p := fun k => k * k) tendsto_id
    (tendsto_id.atTop_mul_atTop₀ tendsto_id) H s

-- The centring and the scale of a `2 × 4` matrix: `(√1 + √4)² = 9` and `3 · (3/2)^{1/3}`.
example : centring 1 4 = 9 := by
  rw [centring, Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

example : scaling 1 4 ^ 3 = 81 / 2 := by
  have h : scaling 1 4 = 3 * (3 / 2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [scaling, Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [h, mul_pow, ← Real.rpow_natCast ((3 / 2 : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul (by norm_num)]
  norm_num

-- The zero matrix lies below every nonnegative level; the identity matrix lies below no level
-- less than one.
example {t : ℝ} (ht : 0 ≤ t) : (0 : Fin 2 × Fin 2 → ℝ) ∈ opNormSqLE (Fin 2) (Fin 2) t := by
  intro w
  simpa using mul_nonneg ht (add_nonneg (sq_nonneg (w 0)) (sq_nonneg (w 1)))

example {t : ℝ} (ht : t < 1) :
    (fun x : Fin 2 × Fin 2 => if x.1 = x.2 then (1 : ℝ) else 0) ∉ opNormSqLE (Fin 2) (Fin 2) t := by
  intro h
  have h1 := h ![1, 0]
  simp at h1
  linarith

/--
info: 'MathlibExt.Probability.TracyWidom.tendsto_opNormSqCdf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_opNormSqCdf
