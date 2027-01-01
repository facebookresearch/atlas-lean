/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.BoxCoveringNumbers
import MathlibExt.Topology.MetricSpace.LipschitzOptimizationCovering
import Mathlib.Tactic

/-!
# Tests for maximizing Lipschitz functions with finitely many evaluations

* A one-point space: one evaluation gives error $0$. Without any evaluation, error $0$ is still
  possible there although the covering number is not $0$, so the hypothesis $n \ge 1$ is needed.
* Two points at distance $1$ with one evaluation: the guarantee $L\varepsilon$ is achievable
  exactly when $\varepsilon \ge 1$.
* The unit interval with $n \ge 1$ evaluations: the guarantee $L/(2n)$ is achievable, and no
  guarantee $L\varepsilon$ with $\varepsilon < 1/(2n)$ is.
-/

open LipschitzMaximization Set
open scoped NNReal

namespace MathlibExtTest.Topology.MetricSpace.LipschitzOptimizationCovering

/-! ### A one-point space -/

-- One evaluation: by the covering number, some algorithm has error `0`.
example {L : ℝ≥0} (hL : 0 < L) :
    ∃ q r : List ℝ → Unit, ∀ f : Unit → ℝ, LipschitzWith L f → ∀ x,
      f x ≤ f (r (observations q f 1)) + L * (0 : ℝ≥0) := by
  refine ((tfae_lipschitz_maximization (X := Unit) hL one_ne_zero 0).out 1 3).2 ?_
  exact (Metric.coveringNumber_le_encard_self _).trans (by simp)

-- No evaluation: the only point is recommended with error `0`, while the covering number is not
-- `0`, so the equivalence needs at least one evaluation.
example : (∃ q r : List ℝ → Unit, ∀ f : Unit → ℝ, LipschitzWith 1 f → ∀ x,
      f x ≤ f (r (observations q f 0)) + (1 : ℝ≥0) * (0 : ℝ≥0)) ∧
    ¬ Metric.coveringNumber (0 : ℝ≥0) (univ : Set Unit) ≤ 0 :=
  ⟨⟨fun _ => (), fun _ => (), fun f _ x => by simp⟩, by simp⟩

/-! ### Two points at distance one -/

-- The points `0` and `1` of the real line.
private abbrev Two : Type := ({0, 1} : Set ℝ)

private instance : Nonempty Two := ⟨⟨0, by simp⟩⟩

private theorem dist_le_one (x y : Two) : dist x y ≤ 1 := by
  obtain ⟨u, hu⟩ := x
  obtain ⟨v, hv⟩ := y
  rw [Subtype.dist_eq, Real.dist_eq]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num

-- Every point has a point at distance `1`.
private theorem exists_dist_eq_one (y : Two) : ∃ x : Two, dist x y = 1 := by
  obtain ⟨v, hv⟩ := y
  rcases hv with rfl | rfl
  · exact ⟨⟨1, by simp⟩, by norm_num [Subtype.dist_eq, Real.dist_eq]⟩
  · exact ⟨⟨0, by simp⟩, by norm_num [Subtype.dist_eq, Real.dist_eq]⟩

-- With one evaluation, the guarantee `Lε` is achievable exactly when `ε ≥ 1`.
example {L : ℝ≥0} (hL : 0 < L) (ε : ℝ≥0) :
    (∃ q r : List ℝ → Two, ∀ f : Two → ℝ, LipschitzWith L f → ∀ x,
      f x ≤ f (r (observations q f 1)) + L * ε) ↔ 1 ≤ ε := by
  have htfae := (tfae_lipschitz_maximization (X := Two) hL one_ne_zero ε).out 1 2
  rw [htfae]
  have hL' : (0 : ℝ) < L := hL
  constructor
  · rintro ⟨c, hc⟩
    -- the distance to the single evaluated point
    have hf : LipschitzWith L fun w => (L : ℝ) * dist w (c 0) := by
      refine LipschitzWith.of_dist_le_mul fun w w' => ?_
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg L.coe_nonneg]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le w w' _) L.coe_nonneg
    obtain ⟨x, hx⟩ := exists_dist_eq_one (c 0)
    have h := hc (fun w => (L : ℝ) * dist w (c 0)) hf 0 (fun j => by rw [Subsingleton.elim j 0]) x
    rw [hx, dist_self, mul_zero, zero_add, mul_one] at h
    exact_mod_cast le_of_mul_le_mul_left (by simpa using h) hL'
  · intro hε
    refine ⟨fun _ => ⟨0, by simp⟩, fun f hf i _ x => ?_⟩
    have h1 := hf.dist_le_mul x ⟨0, by simp⟩
    rw [Real.dist_eq] at h1
    have h2 : (L : ℝ) * dist x ⟨0, by simp⟩ ≤ L * ε :=
      mul_le_mul_of_nonneg_left ((dist_le_one _ _).trans (by exact_mod_cast hε)) L.coe_nonneg
    linarith [le_abs_self (f x - f ⟨0, by simp⟩)]

/-! ### The unit interval -/

-- The unit interval, as a box in a one-dimensional space with the maximum metric.
private abbrev I : Type := Icc (0 : Unit → ℝ) 1

private instance : Nonempty I := ⟨⟨0, le_rfl, zero_le_one⟩⟩

-- Its covering number at radius `r > 0` is `max 1 ⌈1 / (2r)⌉`, from the box covering numbers.
private theorem coveringNumber_I {r : ℝ≥0} (hr : 0 < r) :
    Metric.coveringNumber r (univ : Set I) = (max 1 ⌈1 / (2 * (r : ℝ))⌉₊ : ℕ) := by
  have h := (BoxCoveringNumbers.box_counts (l := (0 : Unit → ℝ)) (u := 1) zero_le_one hr).1
  rw [← isometry_subtype_coe.coveringNumber_image, image_univ, Subtype.range_coe]
  simpa using h

-- With `n ≥ 1` evaluations, the guarantee `L / (2n)` is achievable.
example {L : ℝ≥0} (hL : 0 < L) {n : ℕ} (hn : n ≠ 0) :
    ∃ q r : List ℝ → I, ∀ f : I → ℝ, LipschitzWith L f → ∀ x,
      f x ≤ f (r (observations q f n)) + L * (2 * n : ℝ≥0)⁻¹ := by
  have htfae := (tfae_lipschitz_maximization (X := I) hL hn (2 * n : ℝ≥0)⁻¹).out 1 3
  refine htfae.2 ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [coveringNumber_I (by positivity)]
  have hc : 1 / (2 * (((2 * n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) = n := by
    push_cast
    field_simp
  rw [hc, Nat.ceil_natCast, max_eq_right (Nat.one_le_iff_ne_zero.2 hn)]

-- No guarantee `Lε` with `ε < 1 / (2n)` is achievable with `n` evaluations.
example {L : ℝ≥0} (hL : 0 < L) {n : ℕ} (hn : n ≠ 0) {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / (2 * n)) :
    ¬ ∃ q r : List ℝ → I, ∀ f : I → ℝ, LipschitzWith L f → ∀ x,
      f x ≤ f (r (observations q f n)) + L * ε := by
  have htfae := (tfae_lipschitz_maximization (X := I) hL hn ε).out 1 3
  rw [htfae]
  intro h
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  -- a positive radius `ρ` with `ε ≤ ρ < 1 / (2n)`
  set ρ : ℝ≥0 := ⟨((ε : ℝ) + 1 / (2 * n)) / 2, by positivity⟩
  have hρ0 : 0 < ρ := by
    rw [← NNReal.coe_pos]
    change 0 < ((ε : ℝ) + 1 / (2 * n)) / 2
    positivity
  have hερ : ε ≤ ρ := by
    rw [← NNReal.coe_le_coe]
    change (ε : ℝ) ≤ ((ε : ℝ) + 1 / (2 * n)) / 2
    linarith
  have hρ : (ρ : ℝ) < 1 / (2 * n) := by
    change ((ε : ℝ) + 1 / (2 * n)) / 2 < 1 / (2 * n)
    linarith
  have hle := (Metric.coveringNumber_anti hερ).trans h
  rw [coveringNumber_I hρ0, Nat.cast_le] at hle
  have hlt : (n : ℝ) < 1 / (2 * (ρ : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hρ
    linarith
  exact absurd ((le_max_right _ _).trans hle) (not_le.2 (Nat.lt_ceil.2 hlt))

end MathlibExtTest.Topology.MetricSpace.LipschitzOptimizationCovering
