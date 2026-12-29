/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Mesh
import Mathlib.Tactic.Linarith

/-! # Height, separation and projection in a cone graph -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh

open Node

variable {X I : Type} [MetricSpace X] {M : Mesh X I} {i j : I} {a b : M.Node}

/-- The height, viewed as a real-valued function. -/
@[expose] public noncomputable def level (a : M.Node) : ℝ := height a

/-- The base has height zero. -/
@[simp] public theorem ground_level (x : X) : level (ground (M := M) x) = 0 := by
  simp [level, height]

/-- All peaks have the same height. -/
@[simp] public theorem peak_level (i : I) : level (peak (M := M) i) = (M.depth : ℝ) + 1 := by
  simp [level, height]

/-- A tag is present exactly at positive height. -/
public theorem tag_iff (a : M.Node) : 0 < level a ↔ ∃ i, tag a = some i := by
  cases a with
  | ground => simp [tag]
  | col i x hx j hj => exact iff_of_true (by unfold level; rw [height]; positivity) ⟨i, rfl⟩
  | peak i => exact iff_of_true (by rw [peak_level]; positivity) ⟨i, rfl⟩

/-- A directed step never decreases the level and raises it by at most one. -/
private theorem Step.levels (h : Step a b) : level a ≤ level b ∧ level b ≤ level a + 1 := by
  unfold level
  cases h with
  | base => simp [height]
  | up hx k hk =>
    rw [post_height hx (by omega), post_height hx (by omega)]
    simp
  | across hx hy k hk _ =>
    rw [post_height hx (by omega), post_height hy (by omega)]
    simp

/-- Height is Lipschitz with constant one. -/
public theorem level_le (a b : M.Node) : level b ≤ level a + dist a b := by
  apply M.cuts.real_bound (f := level) _ a b
  intro u w e
  rcases edge e with h | h
  · exact h.levels.2
  · linarith [h.levels.1]

private theorem Step.tags (h : Step a b) (ha : 0 < level a) : tag a = tag b := by
  cases h with
  | base => simp at ha
  | up hx k hk =>
    have he : 0 < k := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he, post_zero, ground_level] at ha
      exact lt_irrefl _ ha
    rw [post_tag hx he, post_tag hx (Nat.succ_pos _)]
  | across hx hy k hk _ =>
    cases k with
    | zero => rfl
    | succ k => rw [post_tag hx (Nat.succ_pos _), post_tag hy (Nat.succ_pos _)]

/-- For endpoints with different tags, some point on a shortest path has height zero. -/
public theorem cross_ground (h : tag a ≠ tag b) :
    ∃ p, dist a p + dist p b = dist a b ∧ level p = 0 := by
  obtain ⟨n, hn⟩ := M.cuts.integer a b
  induction n generalizing a with
  | zero => rw [Nat.cast_zero, dist_eq_zero] at hn; exact (h (congrArg tag hn)).elim
  | succ n ih =>
    by_cases ha : 0 < level a
    swap
    · exact ⟨a, by simp, le_antisymm (not_lt.mp ha) (Nat.cast_nonneg _)⟩
    obtain ⟨z, hz, he⟩ := M.cuts.cut a b 1 (by rw [hn]; exact_mod_cast Nat.succ_pos n)
    rw [Nat.cast_one] at hz
    by_cases hu : 0 < level z
    swap
    · exact ⟨z, he, le_antisymm (not_lt.mp hu) (Nat.cast_nonneg _)⟩
    have ht : tag a = tag z := (edge hz).elim (fun e => e.tags ha) (fun e => (e.tags hu).symm)
    rw [Nat.cast_succ] at hn
    obtain ⟨p, hp, hl⟩ := ih (a := z) (ht ▸ h) (by linarith)
    exact ⟨p, by linarith [dist_triangle a z p, dist_triangle a p b], hl⟩

/-- A short displacement of a high vertex keeps its cone index. -/
public theorem same_tag (h : dist a b < level a) : tag a = tag b := by
  by_contra he
  obtain ⟨p, hp, hl⟩ := cross_ground he
  linarith [level_le p a, dist_comm a p, dist_nonneg (x := p) (y := b)]

/-- Distinct peaks are at least twice the full height apart. -/
public theorem separated (M : Mesh X I) (h : i ≠ j) :
    2 * ((M.depth : ℝ) + 1) ≤ dist (peak (M := M) i) (peak j) := by
  obtain ⟨p, hp, he⟩ := cross_ground (a := peak (M := M) i) (b := peak j)
    (by simpa [tag] using h)
  linarith [level_le p (peak i), level_le p (peak j), peak_level (M := M) i,
    peak_level (M := M) j, dist_comm p (peak i)]

/-- A directed step ending at level at most `k ≤ M.depth` has shadow distance at most `2 ^ k`. -/
public theorem Step.shadow_le (h : Step a b) {k : ℕ} (hk : k ≤ M.depth)
    (hb : level b ≤ k) : dist (shadow a) (shadow b) ≤ 2 ^ k := by
  cases h with
  | base e => exact e.trans (one_le_pow₀ (by norm_num))
  | up hx j hj =>
    unfold level at hb
    rw [post_height hx (by omega)] at hb
    have ht : j + 1 ≤ k := by exact_mod_cast hb
    rw [post_shadow hx hj, post_shadow hx (ht.trans hk), dist_self]
    positivity
  | across hx hy j hj e =>
    unfold level at hb
    rw [post_height hy (by omega)] at hb
    rw [post_shadow hx hj, post_shadow hy hj]
    exact e.trans (pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hb))

/-- Shadow distance bound when the starting level plus the distance is at most `k ≤ M.depth`. -/
public theorem shadow_radius {k : ℕ} (hk : k ≤ M.depth) (ha : level a + dist a b ≤ k) :
    dist (shadow a) (shadow b) ≤ dist a b * 2 ^ k := by
  obtain ⟨n, hn⟩ := M.cuts.integer a b
  induction n generalizing b with
  | zero => rw [Nat.cast_zero, dist_eq_zero] at hn; subst b; simp
  | succ n ih =>
    obtain ⟨z, hz, he⟩ := M.cuts.cut a b n (by rw [hn]; exact_mod_cast Nat.le_succ n)
    rw [Nat.cast_succ] at hn
    have e : dist z b = 1 := by linarith
    have h₁ := ih (b := z) (by linarith) hz
    have h₂ : dist (shadow z) (shadow b) ≤ 2 ^ k := by
      rcases edge e with hs | hs
      · exact hs.shadow_le hk ((level_le a b).trans ha)
      · rw [dist_comm]; exact hs.shadow_le hk (by linarith [level_le a z])
    rw [← he, e, add_mul, one_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₁ h₂)

/-- Distance to the peak of the tagged cone equals the remaining height. -/
public theorem to_peak (h : tag a = some i) :
    dist a (peak i) = M.depth + (1 : ℝ) - level a := by
  obtain ⟨hx, he⟩ := of_tag h
  have H := vertical hx (height_le a) (le_refl _)
  rw [he, post_top, Nat.cast_succ] at H
  have K := level_le a (peak i)
  rw [peak_level] at K
  exact le_antisymm H (by linarith)

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh
