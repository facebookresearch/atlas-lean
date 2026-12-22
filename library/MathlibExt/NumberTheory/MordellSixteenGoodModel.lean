/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Good reduction at two for the Mordell curve with constant sixteen

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 24, §24.7.
-/

namespace WeierstrassCurve

/-- **Two models of the Mordell curve with constant sixteen at the prime two.**
Over the rationals, the admissible change $(x,y)=(4X,8Y+4)$ takes the integral model
$y^2=x^3+16$ to $Y^2+Y=X^3$. Their discriminants are respectively $-27\cdot2^{12}$ and
$-27$. The first equation therefore has singular reduction modulo two, while the second
defines an elliptic curve over the field with two elements.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 24](https://math.mit.edu/classes/18.783/2025/LectureNotes24.pdf), Fall 2025, §24.7, p. 10 (example before Definition 24.29), gives the isomorphism and the good reduction of the second equation. The numerical discriminants are derived here. -/
public theorem mordell_sixteen_good_model_at_two :
    let W : WeierstrassCurve ℤ := ⟨0,0,0,0,16⟩
    let V : WeierstrassCurve ℤ := ⟨0,0,1,0,0⟩
    let C : VariableChange ℚ := ⟨Units.mk0 2 (by decide),0,0,4⟩
    C • W.map (algebraMap ℤ ℚ) = V.map (algebraMap ℤ ℚ) ∧
      W.Δ = -27 * 2 ^ 12 ∧ V.Δ = -27 ∧
      ¬(W.map (Int.castRingHom (ZMod 2))).IsElliptic ∧
        (V.map (Int.castRingHom (ZMod 2))).IsElliptic := by
  intro W V C
  refine ⟨?_,by decide,by decide,?_,?_⟩
  · ext <;> norm_num [C,W,V,variableChange_def,map]
  · rw [isElliptic_iff, map_Δ]; change ¬IsUnit (Int.castRingHom (ZMod 2) (-110592)); decide
  · rw [isElliptic_iff, map_Δ]; change IsUnit (Int.castRingHom (ZMod 2) (-27)); decide

end WeierstrassCurve
