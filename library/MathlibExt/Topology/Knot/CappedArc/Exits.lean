/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.Geometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Exits from endpoint balls

In either direction the distance from a point of the loop increases strictly
over a quarter of the short gap. The unique exit offset lies in a compact
interval, so its closed graph gives continuity in the center parameter.
-/

public noncomputable section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff RealInnerProductSpace

namespace Scales

variable {f : ℝ → R3} (s : Scales f) {e : ℝ}

private theorem radial (he : e = 1 ∨ e = -1) (x : ℝ) :
    StrictMonoOn (fun t => dist (f (x + e * t)) (f x)) (Icc 0 (s.δ / 4)) := by
  let g := fun t => f (x + e * t) - f x
  have hd (t : ℝ) : HasDerivAt (fun t => ‖g t‖ ^ 2)
      (2 * ⟪g t, e • deriv f (x + e * t)⟫) t := by
    have h : HasDerivAt (fun u => x + e * u) e t := by
      simpa using ((hasDerivAt_id' t).const_mul e).const_add x
    exact (((s.velocity _).scomp t h).sub_const (f x)).norm_sq
  have hm : StrictMonoOn (fun t => ‖g t‖ ^ 2) (Icc 0 (s.δ / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t _ =>
      (hd t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨h₀, h₁⟩ := ht
    rw [(hd t).deriv, real_inner_comm, real_inner_smul_left]
    apply mul_pos (by norm_num)
    unfold g
    rcases he with rfl | rfl
    · rw [one_mul, one_mul]
      exact s.chord (by linarith) (by linarith [s.gap, s.pos]) (by linarith [s.window_pos])
    · rw [neg_one_mul, neg_one_mul, ← inner_neg_right, neg_sub]
      exact s.chord (by linarith) (by linarith [s.window_pos]) (by linarith [s.gap, s.pos])
  intro a ha b hb h
  simp only [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hm ha hb h)

private theorem offsets (he : e = 1 ∨ e = -1) :
    ∃ u : ℝ → ℝ, Continuous u ∧ ∀ x, u x ∈ Ioo 0 (s.δ / 4) ∧
      dist (f (x + e * u x)) (f x) = s.ρ := by
  let D := fun x t => dist (f (x + e * t)) (f x)
  let I := Icc (0 : ℝ) (s.δ / 4)
  have hp : 0 < s.δ / 4 := by linarith [s.pos]
  have lo (x) : D x 0 < s.ρ := by simpa [D] using s.radius
  have hi (x) : s.ρ < D x (s.δ / 4) := by
    unfold D
    apply lt_of_lt_of_le (show s.ρ < 4 * s.ρ by linarith [s.radius])
    rcases he with rfl | rfl
    · rw [one_mul, dist_comm]
      exact s.sep _ _ le_rfl (by linarith [s.gap_lt])
    · rw [neg_one_mul]
      exact s.sep _ _ (by linarith) (by linarith [s.gap_lt])
  have cf := s.loop.smooth.continuous
  have aux (x) : ∃ u : I, D x u = s.ρ := by
    have c : Continuous (D x) := by unfold D; fun_prop
    obtain ⟨u, hu, h⟩ := intermediate_value_Icc hp.le c.continuousOn ⟨(lo x).le, (hi x).le⟩
    exact ⟨⟨u, hu⟩, h⟩
  choose u hu using aux
  have ct : Continuous u := by
    apply continuous_of_isClosed_graph
    have eq : Function.graph u = {z : ℝ × I | D z.1 z.2 = s.ρ} := by
      ext ⟨x, t⟩
      rw [Function.mem_graph]
      exact ⟨fun h => h ▸ hu x, fun h =>
        Subtype.ext ((s.radial he x).injOn (u x).property t.property ((hu x).trans h.symm))⟩
    rw [eq]
    exact isClosed_eq (by unfold D; fun_prop) continuous_const
  refine ⟨fun x => u x, continuous_subtype_val.comp ct, fun x => ⟨?_, hu x⟩⟩
  have hx := hu x
  exact ⟨lt_of_le_of_ne (u x).property.1 fun e' => (lo x).ne (e'.symm ▸ hx),
    lt_of_le_of_ne (u x).property.2 fun e' => (hi x).ne' (e' ▸ hx)⟩

/-- The parameter of the forward exit from the ball of radius `ρ` about `f x`,
within the first quarter-gap after `x`. -/
def forward (x : ℝ) : ℝ := x + (s.offsets (e := 1) (Or.inl rfl)).choose x

/-- The parameter of the backward exit from the ball of radius `ρ` about `f x`,
within the first quarter-gap before `x`. -/
def backward (x : ℝ) : ℝ := x - (s.offsets (e := -1) (Or.inr rfl)).choose x

/-- For any cutting scales `s`, the forward exit parameter depends continuously on the starting
parameter. -/
theorem continuous_forward : Continuous s.forward :=
  continuous_id.add (s.offsets (e := 1) (Or.inl rfl)).choose_spec.1

/-- For any cutting scales `s`, the backward exit parameter depends continuously on the starting
parameter. -/
theorem continuous_backward : Continuous s.backward :=
  continuous_id.sub (s.offsets (e := -1) (Or.inr rfl)).choose_spec.1

/-- For cutting scales `s` and any `x`, the forward exit lies strictly between `x` and
`x + s.δ / 4`. -/
theorem forward_mem (x : ℝ) : s.forward x ∈ Ioo x (x + s.δ / 4) := by
  obtain ⟨h, k⟩ := ((s.offsets (e := 1) (Or.inl rfl)).choose_spec.2 x).1
  exact ⟨lt_add_of_pos_right _ h, add_lt_add_right k _⟩

/-- For cutting scales `s` and any `x`, the backward exit lies strictly between `x - s.δ / 4`
and `x`. -/
theorem backward_mem (x : ℝ) : s.backward x ∈ Ioo (x - s.δ / 4) x := by
  obtain ⟨h, k⟩ := ((s.offsets (e := -1) (Or.inr rfl)).choose_spec.2 x).1
  exact ⟨sub_lt_sub_left k _, sub_lt_self _ h⟩

/-- For cutting scales `s` and any `x`, the point at the forward exit is exactly `s.ρ` from
`f x`. -/
theorem forward_dist (x : ℝ) : dist (f (s.forward x)) (f x) = s.ρ := by
  simpa only [forward, one_mul] using ((s.offsets (e := 1) (Or.inl rfl)).choose_spec.2 x).2

/-- For cutting scales `s` and any `x`, the point at the backward exit is exactly `s.ρ` from
`f x`. -/
theorem backward_dist (x : ℝ) : dist (f (s.backward x)) (f x) = s.ρ := by
  simpa only [backward, neg_one_mul, sub_eq_add_neg] using
    ((s.offsets (e := -1) (Or.inr rfl)).choose_spec.2 x).2


/-- For cutting scales `s`, if `x + s.δ ≤ y` then the forward exit from `x` precedes the
backward exit from `y`. -/
theorem cuts_lt {x y : ℝ} (h : x + s.δ ≤ y) : s.forward x < s.backward y := by
  linarith [(s.forward_mem x).2, (s.backward_mem y).1, s.pos]

/-- For cutting scales `s` and `s.forward x ≤ t ≤ x + 1 - s.δ / 4`, the distance from `f t` to
`f x` is at least `s.ρ`. -/
theorem after_forward {x t : ℝ} (hl : s.forward x ≤ t) (hr : t ≤ x + 1 - s.δ / 4) :
    s.ρ ≤ dist (f t) (f x) := by
  rcases le_total (x + s.δ / 4) t with h | h
  · rw [dist_comm]
    exact (show s.ρ ≤ 4 * s.ρ by linarith [s.radius]).trans (s.sep _ _ h hr)
  obtain ⟨ha, hb⟩ := s.forward_mem x
  have hm := (s.radial (e := 1) (Or.inl rfl) x).monotoneOn
    (show s.forward x - x ∈ Icc 0 (s.δ / 4) by constructor <;> linarith)
    (show t - x ∈ Icc 0 (s.δ / 4) by constructor <;> linarith) (by linarith)
  simpa only [one_mul, add_sub_cancel, add_sub_cancel_left, s.forward_dist] using hm

/-- For cutting scales `s` and `x - 1 + s.δ / 4 ≤ t ≤ s.backward x`, the distance from `f t` to
`f x` is at least `s.ρ`. -/
theorem before_backward {x t : ℝ} (hl : x - 1 + s.δ / 4 ≤ t) (hr : t ≤ s.backward x) :
    s.ρ ≤ dist (f t) (f x) := by
  rcases le_total t (x - s.δ / 4) with h | h
  · exact (show s.ρ ≤ 4 * s.ρ by linarith [s.radius]).trans
      (s.sep _ _ (by linarith) (by linarith))
  obtain ⟨ha, hb⟩ := s.backward_mem x
  have hm := (s.radial (e := -1) (Or.inr rfl) x).monotoneOn
    (show x - s.backward x ∈ Icc 0 (s.δ / 4) by constructor <;> linarith)
    (show x - t ∈ Icc 0 (s.δ / 4) by constructor <;> linarith) (by linarith)
  simpa only [neg_one_mul, ← sub_eq_add_neg, sub_sub_cancel, s.backward_dist] using hm

end Scales

end MathlibExt.Topology.Knot.CappedArc
