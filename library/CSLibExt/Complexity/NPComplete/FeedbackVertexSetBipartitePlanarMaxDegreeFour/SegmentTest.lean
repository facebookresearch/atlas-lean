/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Drawing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation certificates for integer drawings

Check projections on the two coordinate axes and on normals to the two segments.
Only sufficiency of the test is needed. All comparisons can be made before casting
coordinates to the plane.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Grid

/-- Integer coordinates for a drawing template. -/
public abbrev Point := ℤ × ℤ

/-- Interpret the integer coordinates as a point of the complex plane. -/
@[expose] public noncomputable def plane (x : Point) : ℂ := ⟨x.1, x.2⟩

/-- Test whether both dot products with `u` for the first segment are strictly below
both for the second. -/
@[expose] public def before (u a b c d : Point) : Bool :=
  let dot (x : Point) := u.1 * x.1 + u.2 * x.2
  decide (max (dot a) (dot b) < min (dot c) (dot d))

/-- Check for strictly separated projected intervals along a coordinate axis or a normal. -/
@[expose] public def separated (a b c d : Point) : Bool :=
  let apart (u : Point) := before u a b c d || before u c d a b
  apart (1, 0) || apart (0, 1) || apart (b.2 - a.2, a.1 - b.1) || apart (d.2 - c.2, c.1 - d.1)

private theorem sound_before {u a b c d : Point} (h : before u a b c d) :
    Disjoint (segment ℝ (plane a) (plane b)) (segment ℝ (plane c) (plane d)) := by
  let f (z : ℂ) : ℝ := u.1 * z.re + u.2 * z.im
  have he : max (f (plane a)) (f (plane b)) < min (f (plane c)) (f (plane d)) := by
    simp only [before, decide_eq_true_eq] at h
    simp only [f, plane]
    exact_mod_cast h
  have bounds {x y z : ℂ} (hz : z ∈ segment ℝ x y) :
      min (f x) (f y) ≤ f z ∧ f z ≤ max (f x) (f y) := by
    rw [segment_eq_image] at hz
    obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hz
    have eq : f ((1 - t) • x + t • y) = (1 - t) * f x + t * f y := by
      simp only [f, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul]
      ring
    dsimp only
    rw [eq]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left (min_le_left (f x) (f y)) (sub_nonneg.mpr ht'),
        mul_le_mul_of_nonneg_left (min_le_right (f x) (f y)) ht]
    · nlinarith only [mul_le_mul_of_nonneg_left (le_max_left (f x) (f y)) (sub_nonneg.mpr ht'),
        mul_le_mul_of_nonneg_left (le_max_right (f x) (f y)) ht]
  exact Set.disjoint_left.mpr fun _ hx hy => he.not_ge ((bounds hy).1.trans (bounds hx).2)

/-- Passing the integer separation test guarantees disjoint closed segments. -/
public theorem separated_disjoint {a b c d : Point} (h : separated a b c d) :
    Disjoint (segment ℝ (plane a) (plane b)) (segment ℝ (plane c) (plane d)) := by
  have go (u : Point) (h : before u a b c d ∨ before u c d a b) :
      Disjoint (segment ℝ (plane a) (plane b)) (segment ℝ (plane c) (plane d)) :=
    h.elim (fun ha => sound_before ha) (fun ha => (sound_before ha).symm)
  simp only [separated, Bool.or_eq_true] at h
  rcases h with ((ha | ha) | ha) | ha <;> exact go _ ha

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Grid
