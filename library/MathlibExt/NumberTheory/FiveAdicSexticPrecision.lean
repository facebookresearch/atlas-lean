/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A sextic discriminant and a factorization to fourth-order 5-adic precision

## References

* J. S. Milne, *Algebraic Number Theory*, version 3.08, Example 8.5.
-/

namespace Polynomial

private lemma euclid_step (A B R Q : ℚ[X]) (c : ℚ) (n : ℕ)
    (h : A = C c * R + B * Q) (hb : B.natDegree ≤ n + 1) (hq : Q.natDegree ≤ 1)
    (hr : R.natDegree ≤ n) (hc : B.coeff (n + 1) = 1) :
    resultant A B (n+2) (n+1) = c^(n+1) * resultant B R (n+1) n := by
  rw [resultant_comm, h, resultant_add_mul_right _ _ _ _ _ (by lia) hb,
    resultant_C_mul_right, resultant_add_right_deg B R (n+1) n 2 hr,hc,one_pow,one_mul]
  have he : Even ((n+2)*(n+1)) := by
    rw [Nat.even_mul]; simp only [Nat.even_iff]; omega
  rw [he.neg_one_pow,one_mul]

private noncomputable def P0 : ℚ[X] :=
  X^6 +
    C (5 : ℚ) * X^5 +
    C (5 : ℚ) * X^3 +
    C (25 : ℚ) * X +
    C (125 : ℚ)
private noncomputable def P1 : ℚ[X] :=
  X^5 +
    C (25 / 6 : ℚ) * X^4 +
    C (5 / 2 : ℚ) * X^2 +
    C (25 / 6 : ℚ)
private noncomputable def P2 : ℚ[X] :=
  X^4 +
    C (-18 / 25 : ℚ) * X^3 +
    C (3 / 5 : ℚ) * X^2 +
    C (-6 : ℚ) * X +
    C (-35 : ℚ)
private noncomputable def P3 : ℚ[X] :=
  X^3 +
    C (145 / 76 : ℚ) * X^2 +
    C (1675 / 76 : ℚ) * X +
    C (9125 / 152 : ℚ)
private noncomputable def P4 : ℚ[X] :=
  X^2 +
    C (125 / 253 : ℚ) * X +
    C (-11345 / 1518 : ℚ)
private noncomputable def P5 : ℚ[X] :=
  X +
    C (142705 / 58244 : ℚ)
private noncomputable def P6 : ℚ[X] :=
  1

private lemma certificate : resultant P0 P1 6 5 = -16851275781250000 / 6^6 := by
  have h0 := euclid_step P0 P1 P2
    (X + C (5 / 6 : ℚ)) (-125 / 36 : ℚ) 4
    (by apply Polynomial.funext; intro x; norm_num [P0,P1,P2]; ring)
    (by dsimp [P1]; compute_degree!) (by compute_degree!)
    (by dsimp [P2]; compute_degree!) (by norm_num [P1,coeff_X_pow])
  have h1 := euclid_step P1 P2 P3
    (X + C (733 / 150 : ℚ)) (1824 / 625 : ℚ) 3
    (by apply Polynomial.funext; intro x; norm_num [P1,P2,P3]; ring)
    (by dsimp [P2]; compute_degree!) (by compute_degree!)
    (by dsimp [P3]; compute_degree!) (by norm_num [P2,coeff_X_pow])
  have h2 := euclid_step P2 P3 P4
    (X + C (-4993 / 1900 : ℚ)) (-94875 / 5776 : ℚ) 2
    (by apply Polynomial.funext; intro x; norm_num [P2,P3,P4]; ring)
    (by dsimp [P3]; compute_degree!) (by compute_degree!)
    (by dsimp [P4]; compute_degree!) (by norm_num [P3,coeff_X_pow])
  have h3 := euclid_step P3 P4 P5
    (X + C (27185 / 19228 : ℚ)) (5533180 / 192027 : ℚ) 1
    (by apply Polynomial.funext; intro x; norm_num [P3,P4,P5]; ring)
    (by dsimp [P4]; compute_degree!) (by compute_degree!)
    (by dsimp [P5]; compute_degree!) (by norm_num [P4,coeff_X_pow])
  have h4 := euclid_step P4 P5 P6
    (X + C (-28823865 / 14735732 : ℚ)) (-27285585745 / 10177090608 : ℚ) 0
    (by apply Polynomial.funext; intro x; norm_num [P4,P5,P6]; ring)
    (by dsimp [P5]; compute_degree!) (by compute_degree!)
    (by dsimp [P6]; compute_degree!) (by norm_num [P5,coeff_X_pow])
  rw [h0,h1,h2,h3,h4]; norm_num [P6,P5,coeff_X_pow]

/-- **A sextic discriminant and its three factors to precision five to the fourth.**
The integer polynomial $F=X^6+5X^5+5X^3+25X+125$ has discriminant
$2^4 5^{11}\cdot59\cdot365587$. In $(\mathbb Z/625)[X]$ it is the product
$(X+355)(X^2+75X+405)(X^3+200X^2+95X+5)$. The product identity is only at the indicated precision.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08, Example 8.5, p. 137, gives the discriminant and the coefficients of the three local factors modulo $5^4$. -/
public theorem five_adic_sextic_precision_four :
    let F : ℤ[X] := X ^ 6 + 5 * X ^ 5 + 5 * X ^ 3 + 25 * X + 125
    F.discr = 2 ^ 4 * 5 ^ 11 * 59 * 365587 ∧
      F.map (Int.castRingHom (ZMod 625)) = (X + 355) * (X ^ 2 + 75 * X + 405) *
        (X ^ 3 + 200 * X ^ 2 + 95 * X + 5) := by
  intro F; constructor
  · have hm : F.Monic := by dsimp [F]; monicity!
    have hd : F.natDegree=6 := by dsimp [F]; compute_degree!
    have H := resultant_deriv (f := F) (natDegree_pos_iff_degree_pos.mp (hd ▸ by decide))
    rw [hd,hm.leadingCoeff] at H
    let φ : ℤ →+* ℚ := Int.castRingHom ℚ
    have A : F.map φ=P0 := by simp [F,P0,φ,map_ofNat]
    have B : F.derivative.map φ=C 6*P1 := by
      rw [←derivative_map,A]; apply Polynomial.funext; intro x
      norm_num [P0,P1,derivative_X_pow]; ring
    have E := congrArg φ H
    rw [←resultant_map_map,A,B,resultant_C_mul_right,certificate] at E
    push_cast [φ] at E; norm_num at E ⊢; exact_mod_cast E.symm
  · simp only [F,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,
      Polynomial.map_ofNat]
    have zero : (625 : (ZMod 625)[X]) = 0 := by
      rw [← map_ofNat (C : ZMod 625 →+* (ZMod 625)[X]),show (625 : ZMod 625)=0 by decide,map_zero]
    linear_combination -(1150*X^0 + 22070*X^1 + 50120*X^2 + 8945*X^3 + 181*X^4 + 1*X^5)*zero

end Polynomial
