/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-!
# A signed tangent-line calculation on rational three-torsion over the field of order nineteen

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 23, §23.6.
-/

namespace WeierstrassCurve.Affine
local instance mfrnInst1 : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- **Two independent flexes and their signed Miller ratio over the field of order nineteen.**
On $E:y^2=x^3+2x+12$ over $K=\mathbb F_{19}$, the points $P=(2,9)$ and $Q=(3,8)$ have order
three and are independent over $\mathbb F_3$. For $R=(a,b)$ equal to either point, put
$L_R(x,y)=y-b-m_R(x-a)$, where $m_R$ is its tangent slope. The slopes at $P,Q$ are $5,3$,
and $L_P(Q)=13$, $L_Q(P)=4$. The signed ratio $-L_Q(P)/L_P(Q)=7$ has multiplicative order
three in $K$. Here independence means no nonzero pair of coefficients in $\{0,1,2\}$ gives
an additive relation. Only this tangent ratio is computed here; no general pairing is constructed.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 23](https://math.mit.edu/classes/18.783/2025/LectureNotes23.pdf), Fall 2025, Definition 23.27, Lemma 23.28 and Theorem 23.30 with Warning 23.31, pp. 14–15. The finite-field example is derived here using the signed ratio convention of Theorem 23.30. -/
public theorem miller_three_flex_ratio_F19 :
    letI : Fact (Nat.Prime 19) := ⟨by decide⟩
    let W : Affine (ZMod 19) := ⟨0, 0, 0, 2, 12⟩
    ∃ (hP : W.Nonsingular 2 9) (hQ : W.Nonsingular 3 8),
      let P := Point.some 2 9 hP
      let Q := Point.some 3 8 hQ
      let m := W.slope 2 2 9 9
      let n := W.slope 3 3 8 8
      let L := (8 - 9) - m * (3 - 2)
      let T := (9 - 8) - n * (2 - 3)
      addOrderOf P = 3 ∧ addOrderOf Q = 3 ∧
      (∀ i j : Fin 3, i.val • P + j.val • Q = 0 → i = 0 ∧ j = 0) ∧
      m = 5 ∧ n = 3 ∧ L = 13 ∧ T = 4 ∧ -T / L = 7 ∧ orderOf (-T / L) = 3 := by
  intro W
  let hP : W.Nonsingular 2 9 := by rw [nonsingular_iff,equation_iff]; decide
  let hQ : W.Nonsingular 3 8 := by rw [nonsingular_iff,equation_iff]; decide
  have nP : (9 : ZMod 19) ≠ W.negY 2 9 := by dsimp [W,negY]; decide
  have nQ : (8 : ZMod 19) ≠ W.negY 3 8 := by dsimp [W,negY]; decide
  have sP : W.slope 2 2 9 9 = 5 := by
    rw [slope_of_Y_ne rfl nP,div_eq_iff (sub_ne_zero.mpr nP)]; dsimp [W,negY]; decide
  have sQ : W.slope 3 3 8 8 = 3 := by
    rw [slope_of_Y_ne rfl nQ,div_eq_iff (sub_ne_zero.mpr nQ)]; dsimp [W,negY]; decide
  let P := Point.some 2 9 hP
  let Q := Point.some 3 8 hQ
  have dP : P + P = -P := by
    dsimp only [P]; rw [Point.add_self_of_Y_ne nP,Point.neg_some,Point.some.injEq]
    simp only [sP,addY,negAddY,addX,negY,W]; decide
  have dQ : Q + Q = -Q := by
    dsimp only [Q]; rw [Point.add_self_of_Y_ne nQ,Point.neg_some,Point.some.injEq]
    simp only [sQ,addY,negAddY,addX,negY,W]; decide
  have h₁ : P ≠ Q := by intro e; exact (by decide : (2 : ZMod 19) ≠ 3) (Point.some.inj e).1
  have h₂ : P ≠ -Q := by
    dsimp only [P,Q]; rw [Point.neg_some]; intro e
    exact (by decide : (2 : ZMod 19) ≠ 3) (Point.some.inj e).1
  refine ⟨hP,hQ,addOrderOf_eq_prime ?_ (Point.some_ne_zero _),
    addOrderOf_eq_prime ?_ (Point.some_ne_zero _),?_,sP,sQ,?_,?_,?_,?_⟩
  · change 3 • P = 0; rw [show 3 = 2+1 by decide, succ_nsmul, two_nsmul,dP,neg_add_cancel]
  · change 3 • Q = 0; rw [show 3 = 2+1 by decide, succ_nsmul, two_nsmul,dQ,neg_add_cancel]
  · change ∀ i j : Fin 3, i.val • P + j.val • Q = 0 → i = 0 ∧ j = 0
    have p0 : P ≠ 0 := Point.some_ne_zero _
    have q0 : Q ≠ 0 := Point.some_ne_zero _
    intro i j; fin_cases i <;> fin_cases j <;>
      simp_all [Fin.isValue, two_nsmul, add_eq_zero_iff_eq_neg, neg_eq_iff_eq_neg]
  all_goals simp only [sP,sQ]
  · decide
  · decide
  · apply (div_eq_iff (by decide)).mpr; decide
  · rw [show -(9-8-3*(2-3 : ZMod 19))/(8-9-5*(3-2)) = 7 from
      (div_eq_iff (by decide)).mpr (by decide)]; apply orderOf_eq_prime <;> decide

end WeierstrassCurve.Affine
