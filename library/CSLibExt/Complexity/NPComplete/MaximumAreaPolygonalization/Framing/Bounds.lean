/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Charges
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.GapEstimates.Coarse

/-!
# Coordinate and slot bounds for the ports of a board
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing

variable {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r : ι}

/-- By `Box.mono` applied to `Board.bounded`, each site of a board lies
in the box of radius the drawing bound. -/
theorem site_box (h : Board d s adj r) (i : ι) : Box (d.bound : ℤ) (s i).pos :=
  (h.bounded i).mono (by omega)

private theorem corner_bounds {n : ℤ} {r u v : Z} (hn : 1000 ≤ n)
    (hr : Box n r) (hu : Box n u) (hv : Box n v) :
    let w := mul (2 * |det r v| + 1) u
    Box (n ^ 4) (mul 2 w + v) ∧ Box (n ^ 4) (w + mul 2 v) := by
  have hd := hr.area hv
  have hw := hu.scale (s := 2 * |det r v| + 1) (by positivity)
  have hw' : Box (5 * n ^ 3) (mul (2 * |det r v| + 1) u) := by
    apply hw.mono
    rw [pow_succ, ← mul_assoc, sq]
    have := mul_le_mul_of_nonneg_right hn (show 0 ≤ n by omega)
    exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h₁ := GapEstimates.step hn (show 3 < 4 by decide)
  have h₂ : n ≤ n ^ 3 := le_self_pow₀ (by omega) (by decide)
  exact ⟨((hw'.scale (s := 2) (by decide)).add hv).mono (by omega),
    (hw'.add (hv.scale (s := 2) (by decide))).mono (by omega)⟩

private theorem sign_opposite (z : ℤ) : |opposite z| = 1 := by
  unfold opposite
  split <;> decide

/-- A port listed at a specified site of a drawing with site assignment `s`. -/
structure Pin (d : Drawing) (s : ι → Site) where
  site : ι
  port : Port
  valid : port ∈ ports d.bound (s site)

/-- The position and port carried by a pin. -/
def Pin.mark (a : Pin d s) : Mark := ⟨(s a.site).pos, a.port⟩

/-- On a board where the coarse image of the grid box lies in the box
of radius one tenth of the scale, the mark of any pin satisfies the
position, ray, offset, slot, and sign bounds of `Small`. -/
theorem Pin.small (a : Pin d s) (h : Board d s adj r)
    (hc : ∀ x, Box (d.bound : ℤ) x → Box (scale d.bound / 10) (coarse d.bound x)) :
    Small d.bound a.mark := by
  obtain ⟨i, p, hp⟩ := a
  change Small d.bound ⟨(s i).pos, p⟩
  have hn := GapEstimates.scale_ge h.large
  have hr (y : Z) (hy : y ∈ neighbors (s i)) :
      Box (scale d.bound) (coarse d.bound y - coarse d.bound (s i).pos) := by
    obtain ⟨j, rfl⟩ := h.listed i y hy
    exact ((hc _ (site_box h j)).sub
      (hc _ (site_box h i))).mono (by omega)
  have hw := hr (s i).wire (by simp [neighbors])
  have hz : Box (scale d.bound ^ 4) (0, 0) := by
    simp only [Box, abs_zero]
    constructor <;> positivity
  refine ⟨site_box h i, ?_⟩
  cases ho : (s i).other with
  | terminal =>
    simp only [ports, ho, List.mem_singleton] at hp
    subst p
    exact ⟨hw, hz, by norm_num, by norm_num, by norm_num⟩
  | bend a =>
    have hu := hr a (by simp [neighbors, ho])
    simp only [ports, ho, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨hw, hz, by norm_num, by norm_num, sign_opposite _⟩
    · have ht := GapEstimates.step hn (show 1 < 4 by norm_num)
      rw [pow_one] at ht
      exact ⟨hu, (hu.sub hw).mono (by omega), by norm_num, by norm_num, sign_opposite _⟩
  | corner a b =>
    have hu := hr a (by simp [neighbors, ho])
    have hv := hr b (by simp [neighbors, ho])
    obtain ⟨hl, ht⟩ := corner_bounds hn hw hu hv
    simp only [ports, ho, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨hw, hz, by norm_num, by norm_num, sign_opposite _⟩
    · exact ⟨hu, hl, by norm_num, by norm_num, sign_opposite _⟩
    · exact ⟨hv, ht, by norm_num, by norm_num, sign_opposite _⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing
