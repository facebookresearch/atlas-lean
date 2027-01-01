/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.IntervalLevels
public import MathlibExt.Geometry.TorusCollapse.Lift
public import MathlibExt.Geometry.TorusCollapse.Hinge
import Mathlib.Tactic.Linarith

/-!
# A lifted segment parametrized by height

For a lifted nonempty compact metric space, use a closest lift of a
farthest point to choose a segment. When the Gromov–Hausdorff distance
to `[0, L]` is less than `δ` and `2 * δ < L`, rescale to unit speed.
Every point upstairs is then within `6 * δ` of a translate of the
segment at the same height.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)

/-- A periodic metric with uniform bounds and coordinate curvature lower
bound, equipped with an invariant height in `[0, l]` and a continuous curve `σ`.
The height is nonexpanding, and on `[0, l]` the curve is a nonexpanding
section of the height. Each point is within `ε` of a lattice translate
of the section at the same height. -/
public structure Axis (n : ℕ) (l ε : ℝ) where
  G : SmoothMetric E(n)
  B : ℝ
  bounds : G.Bounds B
  periodic : G.Periodic
  lower : G.LowerBound
  H : E(n) → ℝ
  σ : ℝ → E(n)
  mem : ∀ x, H x ∈ Set.Icc 0 l
  move : ∀ x y, |H x - H y| ≤ G.distance x y
  invariant : ∀ x k, H (x + shift k) = H x
  continuous : Continuous σ
  travel : ∀ {s t}, s ∈ Set.Icc 0 l → t ∈ Set.Icc 0 l → G.distance (σ s) (σ t) ≤ |s - t|
  level : ∀ {t}, t ∈ Set.Icc 0 l → H (σ t) = t
  cover : ∀ x, ∃ k, G.distance x (σ (H x) + shift k) ≤ ε

variable {n : ℕ} {M : Type*} [MetricSpace M]

private theorem section_of_segment (A : Lift n M) {x y : E(n)} {l : ℝ}
    (hl : 0 < l) (he : A.G.distance x y = l) (hp : dist (A.p x) (A.p y) = l) :
    ∃ σ : ℝ → E(n), Continuous σ ∧
      (∀ {s t}, s ∈ Set.Icc 0 l → t ∈ Set.Icc 0 l → A.G.distance (σ s) (σ t) ≤ |s - t|) ∧
      ∀ {t}, t ∈ Set.Icc 0 l → dist (A.p x) (A.p (σ t)) = t := by
  obtain ⟨X, hx⟩ := A.bounds.segment x y
  let σ := fun t => X (t / l)
  have travel {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ l) :
      A.G.distance (σ s) (σ t) ≤ t - s := by
    have h := hx.travel A.bounds (div_nonneg hs hl.le)
      (div_le_div_of_nonneg_right hst hl.le) ((div_le_one hl).mpr ht)
    rwa [he, ← sub_div, div_mul_cancel₀ _ hl.ne'] at h
  refine ⟨σ, hx.smooth.continuous.comp (continuous_id.div_const _), ?_, ?_⟩
  · intro s t hs ht
    rcases le_total s t with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact travel hs.1 h ht.2
    · rw [A.bounds.symm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact travel ht.1 h hs.2
  intro t ht
  have h₀ := travel le_rfl ht.1 ht.2
  have h₁ := travel ht.1 ht.2 le_rfl
  rw [show σ 0 = x by simp [σ, hx.start]] at h₀
  rw [show σ l = y by simp [σ, div_self hl.ne', hx.finish]] at h₁
  linarith only [h₀, h₁, hp, A.project x (σ t), A.project (σ t) y,
    dist_triangle (A.p x) (A.p (σ t)) (A.p y)]

/-- For a lifted nonempty compact metric space at Gromov–Hausdorff
distance less than `δ` from `[0, L]` with `L ≥ 0` and `2 * δ < L`,
there is an axis of length at least `L - 2 * δ` with error `6 * δ`. -/
public theorem Lift.axis [CompactSpace M] [Nonempty M] (A : Lift n M)
    {L δ : ℝ} [Fact (0 ≤ L)] (hl : 2 * δ < L)
    (hd : GromovHausdorff.ghDist M (Set.Icc (0 : ℝ) L) < δ) :
    ∃ l, L - 2 * δ ≤ l ∧ Nonempty (Axis n l (6 * δ)) := by
  obtain ⟨a, b, hab, hmax, hlev⟩ := interval_levels hd
  obtain ⟨x, rfl⟩ := A.onto a
  obtain ⟨y, rfl, hy⟩ := A.attain x b
  obtain ⟨σ, hc, ht, hs⟩ :=
    section_of_segment A ((sub_pos.mpr hl).trans_le hab) hy rfl
  let H := fun z => dist (A.p x) (A.p z)
  have hm (z) : H z ∈ Set.Icc 0 (dist (A.p x) (A.p y)) := ⟨dist_nonneg, hmax _⟩
  refine ⟨_, hab, ⟨⟨A.G, A.B, A.bounds, A.periodic, A.lower, H, σ, hm,
    fun u v => ?_, fun u k => ?_, hc, ht, hs, fun z => ?_⟩⟩⟩
  · simpa only [H, dist_comm (A.p x)] using
      (abs_dist_sub_le (A.p u) (A.p v) (A.p x)).trans (A.project _ _)
  · simp only [H, (A.fibers _ u).mpr ⟨k, rfl⟩]
  · obtain ⟨w, hw, hw'⟩ := A.attain z (A.p (σ (H z)))
    obtain ⟨k, rfl⟩ := (A.fibers _ _).mp hw
    exact ⟨k, hw'.le.trans (hlev _ _ (hs (hm z)).symm)⟩

end MathlibExt.Geometry.TorusCollapse
