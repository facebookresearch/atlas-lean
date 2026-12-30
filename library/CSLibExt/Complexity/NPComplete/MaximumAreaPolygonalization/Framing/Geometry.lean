/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Framing.Ports

/-!
# The vertical base and the ordinary points between the diagonals
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing

open PartitionIntoFourCyclesPlanar (stretch)
open FlipDistancePointSetTriangulation.Hardness (parabola)
open PartitionIntoCliquesCubicPlanar.Hardness (realPt)

variable {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r : ι}

private theorem coarse_cone (h : Board d s adj r) {i : ι} (hi : i ≠ r) :
    |(coarse d.bound (s i).pos).2| < (coarse d.bound (s i).pos).1 := by
  have hb := h.large
  have h₁ := abs_lt.mp (h.cone i hi)
  have hp : 0 < (d.bound : ℤ) ^ 3 := by positivity
  have hm := GapEstimates.momentBox (Int.add_one_le_of_lt hp)
    (GapEstimates.index_bound hb (site_box h i))
  have h₂ := abs_le.mp hm.1
  have h₃ := abs_le.mp hm.2
  rw [← pow_mul, show 3 * 2 = 6 by decide] at h₂ h₃
  have h₄ := GapEstimates.step (n := d.bound) (by omega) (show 6 < 40 by decide)
  have h₅ : 0 < (d.bound : ℤ) ^ 6 := by positivity
  have aux {y x : ℤ} (hy : y < x) :=
    mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hy)
      (show 0 ≤ (d.bound : ℤ) ^ 40 by positivity)
  have h₆ := aux h₁.1
  have h₇ := aux h₁.2
  rw [mul_add, mul_one, mul_neg] at h₆
  rw [mul_add, mul_one] at h₇
  simp only [coarse, Prod.fst_add, Prod.snd_add, mul, stretch]
  exact abs_lt.mpr ⟨by omega, by omega⟩

/-- On a board, some nonroot site is at the start’s wire endpoint. -/
theorem attachment (h : Board d s adj r) :
    ∃ j, j ≠ r ∧ (s j).pos = d.start.wire := by
  have hm : d.start.wire ∈ neighbors (s r) := by rw [h.start]; simp [neighbors]
  obtain ⟨j, hj⟩ := h.listed r _ hm
  refine ⟨j, ?_, hj⟩
  rintro rfl
  exact (List.nodup_cons.mp (h.distinct _)).1 (hj.symm ▸ hm)

private theorem wire_pos (h : Board d s adj r) : 0 < (coarse d.bound d.start.wire).1 := by
  obtain ⟨j, hj, e⟩ := attachment h
  rw [← e]
  exact (abs_nonneg _).trans_lt (coarse_cone h hj)

/-- On a board with the scale estimates the rise lies in `[1, scale ^ 80]`. -/
theorem rise_bounds (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) :
    1 ≤ rise d ∧ rise d ≤ scale d.bound ^ 80 := by
  have hn := GapEstimates.scale_ge h.large
  have hw := wire_pos h
  obtain ⟨j, _, hj⟩ := attachment h
  have hc := he.coarseBound _ (site_box h j)
  rw [hj] at hc
  have hu := (le_abs_self _).trans hc.1
  have ht : scale d.bound ≤ scale d.bound ^ 10 := le_self_pow₀ (by omega) (by decide)
  simp only [rise, rounded, ite_eq_right hw.not_gt]
  constructor
  · have hh : 1 ≤ scale d.bound ^ 10 / (coarse d.bound d.start.wire).1 := by
      apply (Int.le_ediv_iff_mul_le hw).mpr
      rw [one_mul]
      omega
    exact Int.add_one_le_of_lt (mul_pos (by positivity) (by omega))
  · rw [show scale d.bound ^ 80 = scale d.bound ^ 70 * scale d.bound ^ 10 from pow_add _ 70 10]
    exact mul_le_mul_of_nonneg_left (Int.ediv_le_self _ (by positivity)) (by positivity)

private theorem at_origin (h : Board d s adj r) :
    points d.bound d.start = [(0, 0), (0, rise d)] := by
  have hc : coarse d.bound 0 = 0 := by simp [coarse, mul, stretch, moment, parabola, index]
  have hw := (wire_pos h).ne'
  have he : (0, 0) = (0 : Z) := rfl
  simp only [points, ports, h.terminal, h.origin, hc, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, center, delta, tilt, index, moment, parabola, he, sub_zero, Prod.fst_zero,
    Prod.snd_zero, hw, ↓reduceIte, mul, stretch, rise]
  simp

/-- For a board, the points listed at its start are the lower base endpoint
and the point at the prescribed rise, in that order. -/
theorem start_points (h : Board d s adj r) :
    (points d.bound d.start).map Tiles.pt = [Anchors.B, (0, (rise d : ℝ))] := by
  rw [at_origin h]
  simp [Tiles.pt, realPt, Anchors.B]

/-- Any two pins at the root of a board coincide. -/
theorem root_unique (h : Board d s adj r) {a c : Pin d s} (ha : a.site = r)
    (hc : c.site = r) : a = c := by
  obtain ⟨i, p, hp⟩ := a
  obtain ⟨j, q, hq⟩ := c
  change i = r at ha
  change j = r at hc
  subst i j
  simp only [h.start, ports, h.terminal, List.mem_singleton] at hp hq
  subst p q
  rfl

/-- A root pin on a board gives the two endpoints of the vertical base. -/
theorem base_ends (h : Board d s adj r) {a : Pin d s} (ha : a.site = r) :
    a.vertex false = Anchors.B ∧ a.vertex true = (0, (rise d : ℝ)) := by
  have hp := a.valid
  rw [ha, h.start] at hp
  have hu : ports d.bound d.start = [a.port] := by
    simp only [ports, h.terminal, List.mem_singleton] at hp ⊢
    rw [hp]
  have hh := start_points h
  rw [points, hu] at hh
  simpa only [Pin.vertex, twin, Pin.mark, ha, h.start, Bool.false_eq_true, ↓reduceIte,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    List.cons.injEq, and_true] using hh

private theorem twin_box (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    (a : Pin d s) (u : Bool) : Box (scale d.bound ^ 702) (twin d.bound a.mark u) := by
  have hn := GapEstimates.scale_ge h.large
  have hc := (he.coarseBound a.mark.x (site_box h a.site)).mono
    (show scale d.bound / 10 ≤ scale d.bound by omega)
  have hv := (he.close _ (a.small h he.coarseBound) u).add (hc.scale (s := scale d.bound ^ 700)
    (by positivity))
  rw [sub_add_cancel, ← pow_succ, show 700 + 1 = 701 by decide] at hv
  have := GapEstimates.step hn (show 701 < 702 by decide)
  have := pow_le_pow_right₀ (a := scale d.bound) (by omega) (show 645 ≤ 701 by decide)
  have : 0 ≤ scale d.bound ^ 701 := by positivity
  exact hv.mono (by omega)

private theorem twin_cone (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    (a : Pin d s) (ha : a.site ≠ r) (u : Bool) :
    let x := twin d.bound a.mark u
    rise d ≤ x.1 - x.2 ∧ rise d ≤ x.1 + x.2 := by
  have hn := GapEstimates.scale_ge h.large
  have hv := he.close _ (a.small h he.coarseBound) u
  have hx := abs_le.mp hv.1
  have hy := abs_le.mp hv.2
  simp only [Prod.fst_sub, Prod.snd_sub, mul, stretch] at hx hy
  have h₁ : |(coarse d.bound a.mark.x).2| < (coarse d.bound a.mark.x).1 := coarse_cone h ha
  have h₂ := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt (abs_lt.mp h₁).1)
    (show 0 ≤ scale d.bound ^ 700 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt (abs_lt.mp h₁).2)
    (show 0 ≤ scale d.bound ^ 700 by positivity)
  rw [mul_add, mul_one, mul_neg] at h₂
  rw [mul_add, mul_one] at h₃
  have := GapEstimates.step hn (show 645 < 700 by decide)
  have := pow_le_pow_right₀ (a := scale d.bound) (by omega) (show 80 ≤ 645 by decide)
  have := rise_bounds h he
  dsimp only
  constructor <;> omega

/-- Anchor parameters for a board with the scale estimates, using the
encoded far coordinate, radius `scale ^ 702`, and encoded rise. -/
def anchors (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) : Anchors where
  M := (far d.bound : ℝ)
  R := (scale d.bound ^ 702 : ℤ)
  e := (rise d : ℝ)
  pos := by
    have hp : 0 < rise d := lt_of_lt_of_le (by decide) (rise_bounds h he).1
    exact_mod_cast hp
  near := by
    have hn := GapEstimates.scale_ge h.large
    exact_mod_cast (rise_bounds h he).2.trans
      (pow_le_pow_right₀ (by omega) (show 80 ≤ 702 by decide))
  far := by
    have hn := GapEstimates.scale_ge h.large
    unfold far
    exact_mod_cast pow_lt_pow_right₀ (a := scale d.bound) (by omega) (show 702 < 1700 by decide)

/-- For a board satisfying the scale estimates, both vertices of each
nonroot pin are inside the anchor box and satisfy both diagonal bounds. -/
theorem inside (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) (a : Pin d s)
    (ha : a.site ≠ r) (u : Bool) : (anchors h he).Inside (a.vertex u) := by
  obtain ⟨hx, hy⟩ := twin_box h he a u
  obtain ⟨hl, hr⟩ := twin_cone h he a ha u
  simp only [Anchors.Inside, anchors, Pin.vertex, Tiles.pt, realPt]
  exact_mod_cast And.intro hx (And.intro hy (And.intro hl hr))

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing
