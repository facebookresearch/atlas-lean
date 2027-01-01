/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Compatible constants in the inner exposure

All thresholds are selected before the inner reservoir is sampled. In particular the coefficient
in the permitted reservoir-edge error is independent of the eventual fraction deleted.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

/-- A choice of normalized thresholds depending only on a positive petal-size bound, a reservoir
separation fraction, and a first-exposure gap. `u` controls drift, `A` the first-sample window,
`Q` large jumps, `h` exceptional indices, `H` collisions, `v` the residual support, `B₁,B₂` the
balance windows, and `β` the number of labels per good index in square-root units. -/
public structure InnerConstants (k : ℕ) (δ g : ℝ) where
  /-- Positive drift per switch, in square-root units. -/
  u : ℝ
  /-- Upper first-exposure half-degree error. -/
  A : ℝ
  /-- Large-jump threshold. -/
  Q : ℝ
  /-- Failure fraction for indices. -/
  h : ℝ
  /-- Collision threshold multiplier. -/
  H : ℝ
  /-- Separation fraction after paying the integer offsets. -/
  v : ℝ
  /-- Balance error for a whole switching family, in sample-size units. -/
  B₁ : ℝ
  /-- Balance error for one candidate, in square-root units. -/
  B₂ : ℝ
  /-- Guaranteed number of distinct labels, in square-root units. -/
  β : ℝ
  /-- Positivity of all thresholds. -/
  positive : 0 < u ∧ 0 < A ∧ 0 < Q ∧ 0 < h ∧ 0 < H ∧ 0 < v ∧ 0 < B₁ ∧ 0 < B₂ ∧ 0 < β
  /-- Drift fits both the first-stage gap and the unit scale. -/
  drift : u ≤ 1 ∧ 16 * u ≤ g
  /-- Cover the first-exposure typicality radius. -/
  radius : 64 * (k : ℝ) ≤ A
  /-- Compare the second moment of each step with its oversized-jump threshold. -/
  step : 32 * ((k : ℝ)^2 + (4*u + 2*A)^2) ≤ Q*u
  /-- Cost in separated indices of the two exceptional sets. -/
  trim : 4 * h * (Q + 1) ≤ u
  /-- Sufficient amplification of the collision test. -/
  collision : 32 ≤ h * H
  /-- A residual support valid at both the sample-size and disagreement thresholds. -/
  support : 2*v ≤ 1 ∧ 2*v ≤ δ
  /-- Quadratic budgets for aggregate and individual balance. -/
  balance : (k : ℝ)^2 + A^2 ≤ h / 32 * B₁^2 ∧ (k : ℝ)^2 + A^2 ≤ B₂^2 / 64
  /-- Enough distinct labels remain after at most half the candidates are discarded. -/
  labels : β * (2 + 40*H / Real.sqrt (v / (8*k))) ≤ 1/16

/-- Positive compatible thresholds exist for any `k ≥ 1`, positive reservoir separation and
positive first-stage gap. -/
public theorem innerConstants_nonempty {k : ℕ} (hk : 0 < k) {δ g : ℝ} (hδ : 0 < δ) (hg : 0 < g) :
    Nonempty (InnerConstants k δ g) := by
  let u := min 1 g / 32
  let A := 64 * (k : ℝ)
  let Q := 32 * ((k : ℝ)^2 + (4*u + 2*A)^2 + 1) / u
  let h := u / (16 * (Q+1))
  let H := 32 / h
  let v := min 1 δ / 2
  let K := (k : ℝ)^2 + A^2
  let B₁ := Real.sqrt (32 * (K+1) / h)
  let B₂ := Real.sqrt (64 * (K+1))
  let Z := 2 + 40 * H / Real.sqrt (v / (8*k))
  let β := 1 / (16 * Z)
  have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hu : 0 < u := div_pos (lt_min zero_lt_one hg) (by norm_num)
  have ha : 0 < A := by dsimp only [A]; positivity
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hh : 0 < h := by dsimp only [h]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hv : 0 < v := div_pos (lt_min zero_lt_one hδ) (by norm_num)
  have hK : 0 ≤ K := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB₁ : 0 < B₁ := by dsimp only [B₁]; positivity
  have hB₂ : 0 < B₂ := by dsimp only [B₂]; positivity
  have hZ : 0 < Z := by dsimp only [Z]; positivity
  have hβ : 0 < β := by dsimp only [β]; positivity
  refine ⟨⟨u,A,Q,h,H,v,B₁,B₂,β,⟨hu,ha,hQ,hh,hH,hv,hB₁,hB₂,hβ⟩,?_,le_rfl,?_,?_,?_,?_,?_,?_⟩⟩
  · dsimp only [u]
    constructor <;> linarith only [min_le_left 1 g,min_le_right 1 g,hg]
  · dsimp only [Q]
    rw [div_mul_cancel₀ _ hu.ne']
    linarith
  · dsimp only [h]
    field_simp
    nlinarith only [hu, mul_pos hu (by linarith : 0 < Q+1)]
  · dsimp only [H]
    rw [mul_comm, div_mul_cancel₀ _ hh.ne']
  · dsimp only [v]
    constructor <;> linarith only [min_le_left 1 δ,min_le_right 1 δ]
  · change K ≤ h / 32 * B₁^2 ∧ K ≤ B₂^2 / 64
    dsimp only [B₁,B₂]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    constructor <;> field_simp <;> linarith
  · change β * Z ≤ 1/16
    dsimp only [β]
    field_simp
    exact le_rfl

end MathlibExt.GraphTheory.RamseyInducedSizes
