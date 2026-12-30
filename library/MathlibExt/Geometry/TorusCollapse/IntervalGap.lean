/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.Layers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A uniform lower bound on interval approximation

Fix the number of layers before choosing their spacing. Both the
packing radius and the threshold on the approximation error then
depend only on the dimension and the length of the interval.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)

private theorem scales (n : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ (a : ℕ) (r s : ℝ), let m : ℕ := 3 ^ a
      32 ^ n < m ∧ 0 < r ∧ m * r ≤ L / 2 ∧ 4 * m * r ≤ 1 / (100 * m) ∧
      0 < s ∧ s ≤ 1 / 100 ∧ n * (12 * s) ≤ r := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (32 ^ n) (by decide : 1 < (3 : ℕ))
  let m : ℕ := 3 ^ a
  let R := min L (1 / (100 * (m : ℝ)))
  let r := R / (4 * m)
  let s := min (1 / 100) (r / (12 * (n + 1)))
  have hm : 0 < m := by unfold m; positivity
  have hr : 0 < r := by unfold r R; positivity
  have he : 4 * m * r = R := by unfold r; field_simp
  have hl : R ≤ L := min_le_left _ _
  have hs : s ≤ r / (12 * (n + 1)) := min_le_right _ _
  have hs' : 0 < s := by unfold s; positivity
  rw [le_div_iff₀ (by positivity)] at hs
  refine ⟨a, r, s, ha, hr, ?_, ?_, hs', min_le_left _ _, ?_⟩
  · change (m : ℝ) * r ≤ _
    linarith
  · exact he.le.trans (min_le_right _ _)
  · linarith

/-- For fixed dimension and positive length `L`, some `δ > 0` bounds
from below the Gromov–Hausdorff distance to `[0, L]` for every nonempty
compact metric space admitting a lift of that dimension. -/
public theorem interval_gap (n : ℕ) {L : ℝ} [Fact (0 ≤ L)] (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (M : Type) [MetricSpace M] [CompactSpace M] [Nonempty M],
      Lift n M → δ ≤ GromovHausdorff.ghDist M (Set.Icc (0 : ℝ) L) := by
  obtain ⟨a, r, s, ha, hr, hl, hR, hs, hs', hsr⟩ := scales n hL
  let δ := min (L / 4) (s / 4800)
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ L / 4 := min_le_left _ _
  have h₂ : δ ≤ s / 4800 := min_le_right _ _
  refine ⟨δ, hd, ?_⟩
  intro M _ _ _ B
  by_contra! he
  obtain ⟨l, h, ⟨A⟩⟩ := B.axis (by linarith) he
  refine ha.not_ge (A.layers (a := a) rfl hr (hl.trans (by linarith)) hR ?_)
  intro t ht v
  obtain ⟨k, hk, hk'⟩ := A.representative (by positivity) (by linarith) hs hs' ht v
  exact ⟨k, hk, hk'.trans hsr⟩

end MathlibExt.Geometry.TorusCollapse
