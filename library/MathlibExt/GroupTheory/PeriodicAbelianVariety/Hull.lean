/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Exterior
import Mathlib.Tactic.Linarith

/-! # Enlargement of the invariant region by taking a thick hull -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Spin.Region

open Metric Subgroup

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ : ℝ} {F : Family G X δ} {U : Region F} {x y z : X} {g : G}

/-- The overlap hull of the new subgroup's orbit of the old set. -/
@[expose] public def hull (U : Region F) : Set X :=
  {z | ∃ a ∈ U.W, ∃ b ∈ U.W, ∃ g ∈ U.more, ∃ f ∈ U.more,
    gromovProduct z (g • a) (f • b) ≤ 100 * δ}

omit [IsIsometricSMul G X] in
/-- The hull contains the unit neighbourhood. -/
public theorem near_hull (hx : x ∈ U.W) (he : dist z x ≤ 1) : z ∈ U.hull := by
  refine ⟨x, hx, x, hx, 1, one_mem _, 1, one_mem _, ?_⟩
  rw [gromovProduct_self, one_smul]
  linarith [F.pos]

/-- The enlarged subgroup acts on the hull. -/
public theorem hull_smul (hg : g ∈ U.more) (hz : z ∈ U.hull) : g • z ∈ U.hull := by
  obtain ⟨a, ha, b, hb, r, hr, s, hs, h⟩ := hz
  exact ⟨a, ha, b, hb, g*r, mul_mem hg hr, g*s, mul_mem hg hs,
    by rwa [mul_smul, mul_smul, translated]⟩

omit [IsIsometricSMul G X] in
private theorem patch_hull (hx : x ∈ U.patch) : x ∈ U.hull := by
  rcases hx with h | h
  · exact near_hull h (by simp)
  obtain ⟨g, hg, hn⟩ := F.large x h.1
  obtain ⟨a, ha, _⟩ := h.2.2
  have H := far h ha
  refine ⟨a, ha, a, ha, 1, one_mem _, g, U.rotation h hg, ?_⟩
  rw [one_smul]
  exact (F.turn x a a g h.1 hg hn (by rw [gromovProduct_self]; linarith [F.pos])).trans
    (by linarith [F.pos])

private theorem out_of_notMem (hz : z ∈ F.poles) (hn : z ∉ U.hull) : U.Out z := by
  refine ⟨hz, fun g hg he => hn ?_⟩
  simpa using hull_smul (inv_mem hg) (patch_hull he)

private theorem Out.witness (p : U.Out z) (hx : x ∈ U.hull) :
    ∃ a ∈ U.W, ∃ g ∈ U.more, 8500 * δ ≤ gromovProduct z x (g • a) := by
  obtain ⟨a, ha, b, hb, r, hr, s, hs, h⟩ := hx
  have h₁ := p.orbit hr hs ha hb
  have hd := F.pos
  have H := F.hyp.four_point x (r • a) z (s • b)
  have hz : 8900 * δ ≤ dist z x := by
    rw [gromovProduct_eq] at h h₁
    linarith [dist_triangle z x (r • a), dist_triangle z x (s • b)]
  rcases min_choice (gromovProduct x (r • a) z) (gromovProduct x z (s • b)) with e | e
  · rw [e, gromovProduct_comm x (r • a) z] at H
    exact ⟨a, ha, r, hr, by linarith [gromovProduct_add_gromovProduct₁₂ z x (r • a)]⟩
  · rw [e] at H
    exact ⟨b, hb, s, hs, by linarith [gromovProduct_add_gromovProduct₁₂ z x (s • b)]⟩

/-- Exterior poles satisfy the overlap estimate on the entire hull. -/
public theorem hull_exterior (hz : z ∈ F.poles) (hn : z ∉ U.hull)
    (hx : x ∈ U.hull) (hy : y ∈ U.hull) : 1000 * δ ≤ gromovProduct z x y := by
  have p := out_of_notMem hz hn
  obtain ⟨a, ha, r, hr, h₁⟩ := p.witness hx
  obtain ⟨b, hb, s, hs, h₂⟩ := p.witness hy
  rw [gromovProduct_comm] at h₂
  have H := fork F.hyp h₁ (show 8500 * δ ≤ gromovProduct z (r • a) (s • b) by
    linarith [p.orbit hr hs ha hb, F.pos])
  linarith [fork F.hyp H (by linarith [F.pos] : 8500 * δ - δ ≤ gromovProduct z (s • b) y), F.pos]

/-- Poles in the hull contribute their rotation groups to the enlarged subgroup. -/
public theorem hull_included (hz : z ∈ F.poles) (hn : z ∈ U.hull) : F.rot z ≤ U.more := by
  have hh : ¬ U.Out z := by
    intro p
    obtain ⟨a, ha, b, hb, r, hr, s, hs, h⟩ := hn
    linarith [p.orbit hr hs ha hb, F.pos]
  have h : ∃ g ∈ U.more, g • z ∈ U.patch := by
    by_contra! h
    exact hh ⟨hz, h⟩
  obtain ⟨g, hg, he⟩ := h
  have hR : F.rot (g • z) ≤ U.more := by
    rcases he with hx | hx
    · exact (U.included _ (F.perm _ _ hz) hx).trans U.grows
    · exact U.rotation hx
  intro r hr
  have h₀ := hR (F.conjugate z g r hz hr)
  simpa [mul_assoc] using U.more.mul_mem (U.more.inv_mem hg) (U.more.mul_mem h₀ hg)

/-- One step of the expansion. -/
@[expose] public def expand (U : Region F) : Region F where
  W := U.hull
  H := U.more
  action _ _ := fun hg hz => hull_smul hg hz
  included _ := fun hz hn => hull_included hz hn
  exterior _ _ _ := fun hz hn hx hy => hull_exterior hz hn hx hy

/-- An element in the enlargement but not in the old subgroup moves an old point by at least
`2 * D - 40 * δ` if every front pole is at distance at least `D` from it. -/
public theorem move_new (hx : x ∈ U.W) {D : ℝ} (hd : ∀ y ∈ U.front, D ≤ dist y x)
    (hg : g ∈ U.more) (hn : g ∉ U.H) : 2 * D - 40 * δ ≤ dist x (g • x) := by
  obtain ⟨q, hq⟩ := U.reduced hg
  cases q with
  | none => cases hq with | base _ h => exact (hn h).elim
  | some s =>
    have hs := hq.first
    have H := hq.depart hx s rfl x (Or.inl hx) (fun e => hs.2.1 (e ▸ hx))
    have K := hq.length (D := D) hx (fun a ha y hy => by
      have h₁ := hd _ (U.front_smul (inv_mem ha) hy)
      rwa [← dist_smul a, smul_inv_smul] at h₁) s rfl
    rw [gromovProduct_eq] at H
    linarith [hd s hs]

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Spin.Region
