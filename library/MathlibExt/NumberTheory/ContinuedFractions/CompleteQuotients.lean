/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Tactic.LinearCombination

/-!
# Complete quotients and approximation quality

The complete quotients `cq ξ k` of the continued fraction of a real number `ξ`, the reversed
finite continued fractions `revFn a k` of a sequence of partial quotients, and the
approximation quality `quality ξ q = 1 / (q.den ^ 2 * |q - ξ|)` of a rational number `q`,
with their basic properties for irrational `ξ`.
-/

namespace MetaMathlibExt.CompleteQuotients

@[expose] public section

open Filter Topology

/-- The complete quotients of the continued fraction of `ξ`: `cq ξ 0 = ξ` and
`cq ξ (k + 1) = (Int.fract (cq ξ k))⁻¹`. -/
noncomputable def cq (ξ : ℝ) : ℕ → ℝ :=
  fun k => (fun x : ℝ => (Int.fract x)⁻¹)^[k] ξ

/-- The fractional part of an irrational number is irrational. This is the case `m = ⌊y⌋` of
Mathlib's `Irrational.sub_intCast`, since `Int.fract y = y - ⌊y⌋`. -/
theorem irrational_fract (y : ℝ) (hy : Irrational y) : Irrational (Int.fract y) :=
  hy.sub_intCast ⌊y⌋

/-- The complete quotients of an irrational number are irrational. -/
theorem irrational_cq {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) : Irrational (cq ξ k) := by
  induction k with
  | zero => exact hξ
  | succ k ih =>
    have hstep : cq ξ (k + 1) = (Int.fract (cq ξ k))⁻¹ := by
      simp [cq, Function.iterate_succ_apply']
    rw [hstep]
    exact (irrational_fract _ ih).inv

/-- The complete quotients of an irrational number have nonzero fractional parts. -/
theorem fract_cq_ne_zero {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) :
    Int.fract (cq ξ k) ≠ 0 := by
  intro h0
  apply (irrational_cq hξ k)
  exact ⟨(⌊cq ξ k⌋ : ℚ), by
    push_cast
    have h1 := Int.floor_add_fract (cq ξ k)
    rw [h0, add_zero] at h1
    exact h1⟩

/-- The reversed finite continued fraction `[0; a (k - 1), a (k - 2), …, a 1]`, that is
`1 / (a (k - 1) + 1 / (a (k - 2) + ⋯ + 1 / a 1))`, and `0` when `k ≤ 1`. -/
noncomputable def revFn (a : ℕ → ℤ) : ℕ → ℝ := fun k =>
  ((List.range (k - 1)).reverse.map (fun i => a (i + 1))).foldr
    (fun b acc => 1 / ((b : ℝ) + acc)) 0

/-- `revFn a 1 = 0`. -/
theorem revFn_one (a : ℕ → ℤ) : revFn a 1 = 0 := rfl

/-- `revFn a (k + 2) = 1 / (a (k + 1) + revFn a (k + 1))`. -/
theorem revFn_succ {a : ℕ → ℤ} (k : ℕ) :
    revFn a (k + 2) = 1 / ((a (k + 1) : ℝ) + revFn a (k + 1)) := by
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 1 - 1 = k := by omega
  simp only [revFn, e1, e2, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.cons_append, List.nil_append, List.map_cons]
  rfl

/-- For irrational `ξ` and `1 ≤ k`, the complete quotient `cq ξ k` is greater than
`1`. -/
theorem one_lt_cq {ξ : ℝ} (hξ : Irrational ξ) {k : ℕ} (hk : 1 ≤ k) :
    1 < cq ξ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hstep : cq ξ (k + 1) = (Int.fract (cq ξ k))⁻¹ := by
    simp [cq, Function.iterate_succ_apply']
  rw [hstep]
  have h0 : 0 < Int.fract (cq ξ k) :=
    lt_of_le_of_ne' (Int.fract_nonneg _) (fract_cq_ne_zero hξ k)
  have h1 : Int.fract (cq ξ k) < 1 := Int.fract_lt_one _
  exact one_lt_inv_iff₀.mpr ⟨h0, h1⟩

/-- For irrational `ξ` and `1 ≤ k`, the partial quotient `⌊cq ξ k⌋` is at least `1`. -/
theorem one_le_floor_cq {ξ : ℝ} (hξ : Irrational ξ) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ ⌊cq ξ k⌋ := by
  rw [Int.le_floor]
  simpa using (one_lt_cq hξ hk).le

/-- For irrational `ξ`, the reversed continued fractions of the partial quotients
`⌊cq ξ i⌋` are nonnegative. -/
theorem rev_nonneg {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) :
    0 ≤ revFn (fun i => ⌊cq ξ i⌋) k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 =>
    rw [revFn_succ k]
    have ha : (1 : ℝ) ≤ ((⌊cq ξ (k + 1)⌋ : ℤ) : ℝ) := by
      exact_mod_cast one_le_floor_cq hξ (by omega : 1 ≤ k + 1)
    exact one_div_nonneg.mpr (by linarith)

/-- `⌊cq ξ k⌋ + revFn (fun i => ⌊cq ξ i⌋) k + Int.fract (cq ξ k)` equals
`cq ξ k + revFn (fun i => ⌊cq ξ i⌋) k`. This is Mathlib's `Int.floor_add_fract` for `cq ξ k`,
with `revFn (fun i => ⌊cq ξ i⌋) k` added to both sides. -/
theorem floor_cq_add_revFn_add_fract {ξ : ℝ} (k : ℕ) :
    (⌊cq ξ k⌋ : ℝ) + revFn (fun i => ⌊cq ξ i⌋) k + Int.fract (cq ξ k) =
      cq ξ k + revFn (fun i => ⌊cq ξ i⌋) k := by
  linear_combination Int.floor_add_fract (cq ξ k)

/-- For irrational `ξ`, the convergents `ξ.convergent k` tend to `ξ` within the reals
other than `ξ`. -/
theorem tendsto_convergent {ξ : ℝ} (hξ : Irrational ξ) :
    Filter.Tendsto (fun k : ℕ => ((ξ.convergent k : ℚ) : ℝ)) Filter.atTop (𝓝[≠] ξ) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (GenContFract.of_convergence ξ).congr (Real.convs_eq_convergent ξ)
  · exact Filter.Eventually.of_forall fun k heq => hξ ⟨ξ.convergent k, heq⟩

/-- The approximation quality `1 / (q.den ^ 2 * |q - ξ|)` of a rational `q` as an
approximation of `ξ`. -/
noncomputable def quality (ξ : ℝ) (q : ℚ) : ℝ :=
  1 / ((q.den : ℝ) ^ 2 * |(q : ℝ) - ξ|)

/-- For irrational `ξ` and `0 < c`, `c < quality ξ q` if and only if
`|ξ - q| < 1 / (c * q.den ^ 2)`. -/
theorem lt_quality_iff {ξ c : ℝ} (hξ : Irrational ξ) (hc : 0 < c) (q : ℚ) :
    c < quality ξ q ↔ |ξ - q| < 1 / (c * (q.den : ℝ) ^ 2) := by
  have hdist := abs_pos.mpr (sub_ne_zero.mpr (hξ.ne_rat q))
  rw [quality, abs_sub_comm (q : ℝ), lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  ring_nf

end

end MetaMathlibExt.CompleteQuotients
