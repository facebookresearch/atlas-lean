/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Route
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.RawArith
import Mathlib.Tactic.FieldSimp

/-!
# Integer tests for edges of the initial core

Clear the signed area denominator of the plane comparison by multiplying by the square
of the area. The same factor applies to all four coefficients. The resulting test uses
only the original vertex labels and integer coordinates, not the core enumeration.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry Internal.Diameter Internal.RawArith

variable {n : ℕ} {t : Coeff n} {I : Instance} {M : Model t I}

/-- The lifted comparison multiplied by the square of the base determinant. -/
def testZ (t : Coeff n) (z : Vertex n → ℤ) (a b c d : Vertex n) :=
  let o (x y u) := orientInt (site t x) (site t y) (site t u)
  o a b c * (o a b c * z d - (o b c d * z a + o c a d * z b + o a b d * z c))

/-- The positive-excess test with ties broken by the three powers of the vertex number. -/
def Above (t : Coeff n) (a b c d : Vertex n) :=
  let f (i : Vertex n) : ℤ := (number n i).val
  leading (testZ t (floorZ t) a b c d) (testZ t f a b c d)
    (testZ t (fun i => f i ^ 2) a b c d) (testZ t (fun i => f i ^ 3) a b c d)

/-- A nonloop between retained points lower than every crossing chord of the closed core. -/
def BaseEdge (t : Coeff n) (a b : Vertex n) := a ≠ b ∧ Keep none a ∧ Keep none b ∧
  ∀ c d, Keep none c → Keep none d →
    crossesInt (site t a) (site t b) (site t c) (site t d) = true → Above t a b c d

namespace Core

variable (C : Core M none) (a b c d : Fin C.small.1)

/-- Signed area computed on the original integer sites, by `Model.orient`. -/
theorem area_eq : Orient (pts C.small) a b c =
    (orientInt (site t (C.vertex a)) (site t (C.vertex b)) (site t (C.vertex c)) : ℝ) := by
  have ho := M.orient (C.vertex a) (C.vertex b) (C.vertex c)
  rw [C.vertex_idx,C.vertex_idx,C.vertex_idx] at ho
  simp only [Orient,C.coords] at ho
  exact ho

/-- The integer straddling test on retained vertices detects precisely the core crossings. -/
theorem int_cross : crossesInt (site t (C.vertex a)) (site t (C.vertex b)) (site t (C.vertex c))
    (site t (C.vertex d)) = true ↔ Crosses (pts C.small) a b c d := by
  simp only [Crosses,Cslib.Algorithms.Lean.Geometry.Straddles,C.area_eq,Int.cast_lt_zero,
    Int.cast_pos,crossesInt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]

private theorem clear (z : Vertex n → ℤ) (ho : Orient (pts C.small) a b c ≠ 0) :
    (testZ t z (C.vertex a) (C.vertex b) (C.vertex c) (C.vertex d) : ℝ) =
      Orient (pts C.small) a b c ^ 2 * excess (pts C.small) (C.liftZ z) a b c d := by
  let O := Orient (pts C.small)
  let f := C.liftZ z
  simp only [testZ, Int.cast_mul,Int.cast_sub,Int.cast_add,← C.area_eq]
  change O a b c * (O a b c * f d - (O b c d * f a + O c a d * f b + O a b d * f c)) =
    (O a b c)^2 * (f d - (O b c d / O a b c * f a + O c a d / O a b c * f b +
      O a b d / O a b c * f c))
  change O a b c ≠ 0 at ho
  field_simp

/-- On a noncollinear triple, the integer test gives the sign of the height excess
for every refinement of the initial heights by the full numbering. -/
theorem above_iff {v : Fin C.small.1 → ℝ}
    (hv : Refines (pts C.small) (C.liftZ (floorZ t)) C.label v)
    (ho : Orient (pts C.small) a b c ≠ 0) :
    Above t (C.vertex a) (C.vertex b) (C.vertex c) (C.vertex d) ↔
      0 < excess (pts C.small) v a b c d := by
  let f (i : Vertex n) : ℤ := (number n i).val
  have h₁ : C.liftZ f = C.label := by funext i; simp [liftZ,f,label]
  have h₂ : C.liftZ (fun i => f i ^ 2) = fun i => C.label i ^ 2 := by
    funext i; simp [liftZ,f,label]
  have h₃ : C.liftZ (fun i => f i ^ 3) = fun i => C.label i ^ 3 := by
    funext i; simp [liftZ,f,label]
  have hs := sq_pos_of_ne_zero ho
  dsimp only [Above]
  rw [← leading_cast,C.clear _ _ _ _ _ ho,C.clear _ _ _ _ _ ho,C.clear _ _ _ _ _ ho,
    C.clear _ _ _ _ _ ho,leading_scale hs,hv.above,← h₂,← h₃,← h₁]

end Core

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
