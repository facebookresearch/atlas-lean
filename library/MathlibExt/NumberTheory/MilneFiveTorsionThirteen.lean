/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# An order-five point and a reduction with ten points

## References

* J. S. Milne, *Elliptic Curves*, second edition, Chapter II, §8, worked example.
-/

namespace WeierstrassCurve.Affine
private abbrev W : Affine ℚ := ⟨0,-4,0,0,16⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- **An order-five rational point and the trace of its curve at thirteen.**
On the rational curve $y^2=x^3-4x^2+16$, the point $(0,4)$ has order five. The admissible
change $(x,y)=(4X,8Y+4)$ gives the model $Y^2+Y=X^3-X^2$. Its reduction over the field of
thirteen elements has ten points, including infinity, and Frobenius trace four.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), 2021, Chapter II, §8, p. 83, gives the generator and its order, the model change, and the point count and trace at thirteen. -/
public theorem milne_five_torsion_curve_at_thirteen :
    letI : Fact (Nat.Prime 13) := ⟨by decide⟩
    let E : Affine ℚ := ⟨0,-4,0,0,16⟩
    let C : VariableChange ℚ := ⟨Units.mk0 2 (by decide),0,0,4⟩
    let E' : WeierstrassCurve ℤ := ⟨0,-1,1,0,0⟩
    let F := (E'.map (Int.castRingHom (ZMod 13))).toAffine
    (∃ h : E.Nonsingular 0 4, addOrderOf (Point.some 0 4 h) = 5) ∧
      C • E = E'.map (algebraMap ℤ ℚ) ∧ Nat.card F.Point = 10 ∧ F.frobeniusTrace = 4 := by
  dsimp only
  let E := W
  let C : VariableChange ℚ := ⟨Units.mk0 2 (by decide),0,0,4⟩
  let E' : WeierstrassCurve ℤ := ⟨0,-1,1,0,0⟩
  let F := (E'.map (Int.castRingHom (ZMod 13))).toAffine
  change (∃ h : E.Nonsingular 0 4, addOrderOf (Point.some 0 4 h)=5) ∧
    C • E = E'.map (algebraMap ℤ ℚ) ∧ Nat.card F.Point = 10 ∧ F.frobeniusTrace = 4
  have h : W.Nonsingular 0 4 := by norm_num [nonsingular_iff',equation_iff]
  have h' : W.Nonsingular 4 (-4) := by norm_num [nonsingular_iff',equation_iff]
  let P : W.Point := .some 0 4 h
  let Q : W.Point := .some 4 (-4) h'
  have twice : P+P=Q := by
    rw [show P+P = _ from Point.add_self_of_Y_ne (h₁ := h) (by norm_num [negY])]
    change Point.some _ _ _ = Point.some _ _ _
    rw [Point.some.injEq]; norm_num [slope,addX,addY,negAddY,negY]
  have three : Q+P = -Q := by
    rw [show Q+P=_ from Point.add_of_X_ne (h₁ := h') (h₂ := h) (by decide),
      show -Q=_ from Point.neg_some h',Point.some.injEq]
    norm_num [slope,addX,addY,negAddY,negY]
  have tors : 5 • P = 0 := by
    calc 5 • P = (P+P+P)+(P+P) := by abel
         _ = 0 := by rw [twice,three,neg_add_cancel]
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ord : addOrderOf P=5 := addOrderOf_eq_prime tors (Point.some_ne_zero h)
  have FΔ : F.Δ ≠ 0 := by decide +kernel
  let _ : F.IsElliptic := (isElliptic_iff F).mpr (isUnit_iff_ne_zero.mpr FΔ)
  have hcount : Nat.card F.Point=10 := by
    rw [natCard_point_eq_natCard_affineSolutions_add_one]
    have e : {xy : ZMod 13 × ZMod 13 // F.Equation xy.1 xy.2} ≃
        {xy : ZMod 13 × ZMod 13 // xy.2^2+xy.2=xy.1^3-xy.1^2} :=
      Equiv.subtypeEquivRight (fun xy => by
        rw [equation_iff]; change (_^2+0*_*_+1*_) = (_^3+(-1)*_^2+0*_+0) ↔ _; ring_nf)
    rw [Nat.card_congr e,Nat.card_eq_fintype_card]; decide +kernel
  refine ⟨⟨h,ord⟩,?_,hcount,?_⟩
  · ext <;> norm_num [C,E,E',variableChange_def,map]
  · rw [frobeniusTrace_eq,hcount,Nat.card_eq_fintype_card,ZMod.card]; norm_num

end WeierstrassCurve.Affine
