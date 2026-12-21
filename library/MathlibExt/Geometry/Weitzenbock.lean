/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Def
import Mathlib.Tactic.Linarith
import MathlibExt.Geometry.Euclidean.HadwigerFinsler

/-!
# Weitzenböck's inequality

For a nondegenerate triangle in the real Euclidean plane, the sum of the squared side lengths
is at least four times the square root of three times its area, with equality exactly when
all three side lengths agree. The proof uses the Hadwiger–Finsler inequality and nonnegativity
of the squared side differences.

## References

* D. Ş. Marinescu, M. Monea, M. Opincariu and M. Stroe,
  *Note on Hadwiger–Finsler's inequalities*, Journal of Mathematical Inequalities 6 (2012),
  no. 1, 57–64, §2.1 and inequality (1), https://files.ele-math.com/articles/jmi-06-05.pdf.
* Wikipedia, *Weitzenböck's inequality*, revision 1363842456.
* Wikipedia, *Hadwiger–Finsler inequality*, revision 1373522519, related inequalities.
-/

public section

namespace MetaMathlibExt

/-- **Weitzenböck's inequality.** For a nondegenerate triangle in the real Euclidean plane,
write `a`, `b`, `c` for the side lengths and `Δ` for its area. Then
`4 * Real.sqrt 3 * Δ ≤ a ^ 2 + b ^ 2 + c ^ 2`, with equality if and only if `a = b ∧ b = c`.
The binder `t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` encodes affine independence.

Source: D. Ş. Marinescu, M. Monea, M. Opincariu and M. Stroe,
*Note on Hadwiger–Finsler's inequalities*, Journal of Mathematical Inequalities 6 (2012),
no. 1, 57–64, §2.1 and inequality (1), https://files.ele-math.com/articles/jmi-06-05.pdf.
See also Wikipedia, *Weitzenböck's inequality*, revision 1363842456, and
*Hadwiger–Finsler inequality*, revision 1373522519, related inequalities. -/
public theorem weitzenbock_inequality
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    let a := dist (t.points 1) (t.points 2)
    let b := dist (t.points 2) (t.points 0)
    let c := dist (t.points 0) (t.points 1)
    let Δ := t.volume
    (4 * Real.sqrt 3 * Δ ≤ a ^ 2 + b ^ 2 + c ^ 2) ∧
      (4 * Real.sqrt 3 * Δ = a ^ 2 + b ^ 2 + c ^ 2 ↔ a = b ∧ b = c)
    := by
  intro a b c Δ
  have hbound : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 +
      4 * Real.sqrt 3 * Δ ≤ a ^ 2 + b ^ 2 + c ^ 2 :=
    (hadwiger_finsler_inequality t).1
  have heq : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 +
      4 * Real.sqrt 3 * Δ = a ^ 2 + b ^ 2 + c ^ 2 ↔ a = b ∧ b = c) :=
    (hadwiger_finsler_inequality t).2.2
  have hab := sq_nonneg (a - b)
  have hbc := sq_nonneg (b - c)
  have hca := sq_nonneg (c - a)
  refine ⟨by linarith only [hbound, hab, hbc, hca], ?_⟩
  constructor
  · intro h
    exact heq.mp (by linarith only [hbound, hab, hbc, hca, h])
  · rintro ⟨h₁, h₂⟩
    simpa only [h₁, h₂, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
      zero_add] using heq.mpr ⟨h₁, h₂⟩

end MetaMathlibExt
