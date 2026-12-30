/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Wall

/-!
# The initial height and its supporting planes

Lift each group by the tangent to the parabola of abscissae at its macro point.
For clean coefficients the gap to another tangent exceeds half the scaled unit. We keep a margin
for the additional term used when exposing a particular lens.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

variable {n : ℕ} {t : Coeff n} {I : Instance} {M : Model t I} {w : Option (Fin n)}

/-- The scaled tangent at the macro abscissa of mark `a`, evaluated at vertex `p`. -/
def tangent (t : Coeff n) (a : Mark n) (p : Vertex n) : ℤ :=
  2 * (macroPt t a).1 * (site t p).1 - unit n ^ 6 * (macroPt t a).1 ^ 2

/-- Unperturbed integer height used for the initial triangulation. -/
def floorZ (t : Coeff n) (p : Vertex n) := tangent t (mark p) p

/-- In clean coordinates, a different tangent lies strictly below the initial height
by more than half the common scale. -/
theorem tangent_gap (ht : Clean t) {a : Mark n} {p : Vertex n} (hn : mark p ≠ a) :
    unit n ^ 6 < 2 * (floorZ t p - tangent t a p) := by
  let d := (macroPt t (mark p)).1 - (macroPt t a).1
  have hu := unit_pos n
  have hg : 1 ≤ d ^ 2 := (one_le_sq_iff_one_le_abs d).mpr
    (Int.one_le_abs (sub_ne_zero.mpr (fun h => hn (ht.inj h))))
  have hh : |d| ≤ bound n := by
    have hv := (macro_bounds t (mark p)).1
    have ha := (macro_bounds t a).1
    unfold d; rw [abs_le]; omega
  have he := mul_le_mul hh (shift_bounds p).1 (abs_nonneg _) (by positivity)
  rw [← abs_mul,abs_le] at he
  have hm := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ unit n ^ 6)
  have hs := mul_lt_mul_of_pos_right (dominates n) (by positivity : 0 < unit n ^ 5)
  have eq : floorZ t p - tangent t a p = unit n ^ 6 * d ^ 2 + 2 * (d * (shift p).1) := by
    simp only [floorZ, tangent, site, Prod.fst_add, Prod.smul_fst, smul_eq_mul, d]
    ring
  rw [eq]
  linarith [show 0 ≤ (bound n : ℤ) * unit n ^ 5 by positivity]

namespace Core

variable (C : Core M w)

/-- Restrict an integer height to the core and cast to the real numbers. -/
noncomputable def liftZ (z : Vertex n → ℤ) (i : Fin C.small.1) : ℝ := z (C.vertex i)

/-- An integer affine minorant, exact on a single group, supplies a real supporting
plane for that group in the core. -/
theorem supported_of_formula {z : Vertex n → ℤ} {a : Mark n} (f : Vertex n → ℤ) (r s u : ℤ)
    (eq : ∀ p, f p = r * (site t p).1 + s * (site t p).2 + u)
    (on : ∀ p, mark p = a → z p = f p) (off : ∀ p, mark p ≠ a → f p < z p) :
    Supported (pts C.small) (C.liftZ z) (C.group a) := by
  refine ⟨r,s,u,?_,?_⟩
  · intro i hi
    rw [liftZ,C.position,on _ hi,eq]
    push_cast
    rfl
  · intro i hi
    have h := off (C.vertex i) hi
    rw [eq] at h
    simp only [C.position,liftZ]
    exact_mod_cast h

/-- All groups admit supporting planes for the initial integer heights in clean coordinates. -/
theorem floor_support (ht : Clean t) (a : Mark n) :
    Supported (pts C.small) (C.liftZ (floorZ t)) (C.group a) := by
  apply C.supported_of_formula (tangent t a) (2 * (macroPt t a).1) 0
    (-(unit n ^ 6 * (macroPt t a).1 ^ 2))
  · intro p; unfold tangent; ring
  · intro p h; rw [floorZ,h]
  · intro p h
    have he := tangent_gap ht h
    have hu : 0 < unit n ^ 6 := pow_pos (unit_pos n) _
    omega

end Core

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
