/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Excursion
import Mathlib.Tactic.Linarith

/-! # Slimness on the base of the cone graph -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh

open Node

variable {X I : Type} [MetricSpace X] {M : Mesh X I} {a b c p : M.Node} {i : I} {u w : X}

/-- Distance estimate from a ground vertex to the start of an arm under the stated gate
proximity and non-farness conditions. -/
public theorem near_start (he : dist u (M.gate i u) ≤ 200000) (hd : ¬ Far i a u) :
    dist (ground u) (arm i a (start i a)) ≤ 1000200000 := by
  have hn : tag a ≠ some i := fun e => hd (Or.inl e)
  have hg : M.gap i (shadow a) u ≤ 1000000000 := le_of_not_gt fun e => hd (Or.inr e)
  rw [start_zero hn, arm, post_zero]
  refine (M.ground_dist _ _).trans ?_
  unfold gap at hg
  linarith [dist_triangle u (M.gate i u) (M.gate i (shadow a)),
    dist_comm (M.gate i u) (M.gate i (shadow a))]

private theorem ground_near (h : Geometry M) (hv : Visible a b u) (hw : Chord a c w)
    (he : dist u w ≤ 20) : ∃ p, dist (ground u) p ≤ 1000000000000 ∧
      (p ∈ preferred a c ∨ p ∈ preferred c b) := by
  by_cases hc : Visible a c w
  · exact ⟨ground w, ((M.ground_dist u w).trans he).trans (by norm_num),
      Or.inl (Or.inl ⟨w, hw, hc, rfl⟩)⟩
  unfold Visible at hc
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  obtain ⟨hd, ht⟩ := hi.controls h hw
  have h₀ : dist u (M.gate i u) ≤ 200000 := by linarith [M.move_gate i u w]
  have close {x y : M.Node} (ha : Active i x y) (hx : tag x ≠ some i)
      (hg : M.gap i (shadow x) u ≤ 10000000000) : ∃ p ∈ preferred x y,
        dist (ground u) p ≤ 1000000000000 := by
    refine ⟨_, ha.first hx, (M.ground_dist _ _).trans ?_⟩
    unfold gap at hg
    linarith [dist_triangle u (M.gate i u) (M.gate i (shadow x)),
      dist_comm (M.gate i u) (M.gate i (shadow x))]
  by_cases h₁ : Far i a u
  swap
  · exact ⟨_, (near_start h₀ h₁).trans (by norm_num),
      Or.inl (ht.member le_rfl (floor_le _ _ _))⟩
  have h₂ : ¬ Far i b u := fun e => hv i ⟨h₁, e⟩
  have hb : tag b ≠ some i := fun e => h₂ (Or.inl e)
  have hg : M.gap i (shadow b) u ≤ 1000000000 := le_of_not_gt fun e => h₂ (Or.inr e)
  by_cases h₃ : Active i b c
  · refine ⟨_, (near_start h₀ h₂).trans (by norm_num), Or.inr ?_⟩
    rw [preferred_comm c b]
    exact h₃.member le_rfl (floor_le _ _ _)
  have h₄ : tag c ≠ some i := fun e => h₃ (Or.inr (Or.inl e))
  have h₅ : M.gap i (shadow c) (shadow b) ≤ 1000000000 := by
    rw [gap_comm]; exact le_of_not_gt fun e => h₃ (Or.inr (Or.inr e))
  obtain ⟨p, hp, hd'⟩ := close ht.symm h₄
    (by linarith [M.gap_triangle i (shadow c) (shadow b) u])
  rw [preferred_comm] at hp
  exact ⟨p, hd', Or.inl hp⟩

/-- Under `Geometry M`, preferred sets form slim triangles in the cone metric. -/
public theorem preferred_split (h : Geometry M) (c : M.Node) (hp : p ∈ preferred a b) :
    ∃ q, dist p q ≤ 1000000000000 ∧ (q ∈ preferred a c ∨ q ∈ preferred c b) := by
  rcases hp with ⟨u, hu, hv, rfl⟩ | ⟨i, hi, he⟩
  · obtain ⟨w, hw, e⟩ := hu.near h c
    rcases e with e | e
    · exact ground_near h hv e hw
    obtain ⟨p, hp', he'⟩ := ground_near h hv.symm e hw
    rw [preferred_comm b c, preferred_comm c a] at he'
    exact ⟨p, hp', Or.symm he'⟩
  · exact he.near h hi c

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh
