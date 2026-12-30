/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.StraightRuns

/-!
# Ray counts around a rectangle

A bounded face made of four left turns and straight subdivisions
can claim the northeast sector only when the cell center lies inside.
The exterior can claim it only outside its frame. Subtracting signed
crossings thus leaves at most one on the exterior and at most zero
on each bounded face.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open StatMech.Onsager
open scoped Fin.CommRing

variable {z x a b c : ℤ × ℤ} {l : List Step} {p : Placement}

/-- For any site, the excesses around a rectangle traversed east, north, west, then
south sum to at most zero. -/
theorem left_rectangle (z : ℤ × ℤ) (ha : Goes x a 0) (hb : Goes a b 1)
    (hc : Goes b c 2) (hd : Goes c x 3) :
    excess z x a 0 1 + (excess z a b 1 1 + (excess z b c 2 1 + excess z c x 3 1)) ≤ 0 := by
  simp [excess, Claims, Between, Goes, Prod.ext_iff, crossing] at *
  grind

/-- For any site, the excesses around a rectangle traversed east, south, west, then
north sum to at most one. -/
theorem right_rectangle (z : ℤ × ℤ) (ha : Goes x a 0) (hb : Goes a b 3)
    (hc : Goes b c 2) (hd : Goes c x 1) :
    excess z x a 0 (-1) + (excess z a b 3 (-1) +
      (excess z b c 2 (-1) + excess z c x 1 (-1))) ≤ 1 := by
  simp [excess, Claims, Between, Goes, Prod.ext_iff, crossing] at *
  grind

private theorem right_departure (h : Face l) (hr : rotation l = -4)
    (hn : ∀ b ∈ l, b.turn ≤ 0) : ∃ b ∈ l, b.edge.dir = 0 ∧ b.turn = -1 := by
  by_contra! hm
  obtain ⟨u, ht⟩ := h.cycle
  have he : ∀ i j : Fin 4, j ≠ i + 2 → ons_turnPow i j ≤ 0 →
      (j = 0 → ons_turnPow i j ≠ -1) →
        ons_turnPow i j = ((j - 1).val : ℤ) - (i - 1).val := by decide
  rw [ht.lift_rotation 1 (fun b hb hd => he _ _ hd (hn _ hb) (hm _ hb)), sub_self] at hr
  contradiction

private theorem runs_at_east {t : ℤ} (h : Face l) (hr : rotation l = 4 * t)
    (hf : ∀ d ∈ l, Fits p d.edge) (hn : ∀ d ∈ l, d.turn = 0 ∨ d.turn = t)
    (ht : t ≠ 0) (d : Step) (hd : d ∈ l) (hi : d.edge.dir = 0)
    (he : d.turn = t) (z : ℤ × ℤ) :
    Runs p z t 0 (p d.edge.src) (p d.edge.src) (4 * t) (l.map (weight p z)).sum := by
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hd
  obtain ⟨w, hw⟩ := h.rotate.cycle
  change Trace (d :: (v ++ u)) w w at hw
  have hh := hw
  rw [Trace] at hh
  obtain ⟨rfl, hne, _⟩ := hh
  refine ⟨_, _, _, hw, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · simp [StartsTurn, he, ht]
  · intro j hj
    have hj' : j ∈ u ++ d :: v := by simp at hj ⊢; tauto
    exact ⟨hf _ hj', hn _ hj'⟩
  · rw [← he, ← hi]
    exact (by decide : ∀ i j : Fin 4, j ≠ i + 2 → i + (ons_turnPow i j : Fin 4) = j) _ _ hne
  · rw [← hr]
    simp [rotation]
    omega
  · simp
    omega

/-- Suppose a placement respects each heading of a face, and that for rotation four all
its turns are nonnegative. At each lattice site the sum of the face weights is bounded
by the exterior indicator. -/
theorem Face.weight_le (h : Face l) (hf : ∀ d ∈ l, Fits p d.edge)
    (hn : rotation l = 4 → ∀ d ∈ l, 0 ≤ d.turn) (z : ℤ × ℤ) :
    (l.map (weight p z)).sum ≤ (exteriorMark l : ℤ) := by
  rcases h.angle with hr | ⟨hr, hm⟩
  · obtain ⟨d, hd, hi, he⟩ := h.left_departure hr (hn hr) 0
    have hs := runs_at_east (t := 1) h (by omega) hf (fun b hb => by
      have := b.turn_le
      have := hn hr _ hb
      omega) (by decide) d hd hi he z
    obtain ⟨a, b, c, ha, hb, hc, hd, hw⟩ := hs.four (.inl rfl)
    rw [hw, show exteriorMark l = 0 by simp [exteriorMark, hr]]
    exact left_rectangle z ha hb hc hd
  · obtain ⟨d, hd, hi, he⟩ := right_departure h hr hm
    have hs := runs_at_east (t := -1) h (by omega) hf (fun b hb => by
      rcases (hm _ hb).eq_or_lt with h | h
      · exact .inl h
      · exact .inr (b.right h).1) (by decide) d hd hi he z
    obtain ⟨a, b, c, ha, hb, hc, hd, hw⟩ := hs.four (.inr rfl)
    rw [hw, show exteriorMark l = 1 by simp [exteriorMark, hr]]
    exact right_rectangle z ha hb hc hd

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
