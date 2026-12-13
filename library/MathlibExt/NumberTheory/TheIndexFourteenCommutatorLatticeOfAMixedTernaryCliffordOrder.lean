/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # An index-fourteen commutator lattice in a ternary Clifford order -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def mul (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![(a 0) * (b 0) - 6 * (a 1) * (b 1) + 3 * (a 1) * (b 2) - (a 1) * (b 3) -
                2 * (a 2) * (b 1) -
              3 * (a 2) * (b 2) +
            (a 2) * (b 3) +
          4 * (a 3) * (b 1) -
        2 * (a 3) * (b 2) -
      2 * (a 3) * (b 3),
    (a 0) * (b 1) + (a 1) * (b 0) + (a 1) * (b 1) + (a 1) * (b 3) + 2 * (a 2) * (b 1) -
        (a 2) * (b 3) +
      (a 3) * (b 2),
    (a 0) * (b 2) + 2 * (a 1) * (b 3) + (a 2) * (b 0) + (a 2) * (b 1) + 2 * (a 2) * (b 2) -
        2 * (a 3) * (b 1) +
      (a 3) * (b 2),
    (a 0) * (b 3) - 3 * (a 1) * (b 2) + (a 1) * (b 3) + 3 * (a 2) * (b 1) + (a 3) * (b 0) +
        2 * (a 3) * (b 2) +
      (a 3) * (b 3)]

private def tr (a : Fin 4 → ℤ) : ℤ :=
  2 * a 0 + a 1 + 2 * a 2 + a 3

private def bar (a : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![tr a - a 0, -a 1, -a 2, -a 3]

private def form (x y z : ℤ) : ℤ :=
  x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + y * z + 2 * x * z + x * y

private def bas (i : Fin 4) : Fin 4 → ℤ := fun j ↦ if j = i then 1 else 0

private def br (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  mul a b - mul b a

private def gens : Fin 3 → Fin 4 → ℤ :=
  ![![3, -2, -1, -2], ![5, -1, -4, -1], ![5, -2, -1, -6]]

private def C : Matrix (Fin 3) (Fin 3) ℤ :=
  !![3, 5, 5; -1, -4, -1; -2, -1, -6]

private def take3 (v : Fin 4 → ℤ) : Fin 3 → ℤ :=
  ![v 0, v 2, v 3]

private def lift3 (w : Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![w 0, -2 * w 0 - 2 * w 1 - w 2, w 1, w 2]

private def com (v : Fin 3 → ℤ) : Fin 4 → ℤ := fun j ↦
  v 0 * gens 0 j + v 1 * gens 1 j + v 2 * gens 2 j

private def pure (v : Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![0, v 0, v 1, v 2]

private def cross (u v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private theorem ass (x y z : Fin 4 → ℤ) : mul (mul x y) z = mul x (mul y z) := by
  funext i
  fin_cases i <;> simp [mul] <;> ring

private theorem ids (v : Fin 4 → ℤ) :
    mul (bas 0) v = v ∧
      mul v (bas 0) = v ∧ mul v (bar v) = fun j ↦ if j = 0 then mul v (bar v) 0 else 0 :=
  by refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> simp [mul, bas, bar, tr] <;> ring

private theorem free3 (w : Fin 3 → ℤ) : tr (lift3 w) = 0 ∧ take3 (lift3 w) = w := by
  constructor
  · simp [tr, lift3]; ring
  · funext i; fin_cases i <;> rfl

private theorem free4 (z : Fin 4 → ℤ) (hz : tr z = 0) : lift3 (take3 z) = z := by
  unfold tr at hz
  funext i
  fin_cases i <;> simp [lift3, take3]
  omega

private theorem cnc (v : Fin 3 → ℤ) :
    com v = lift3 (C.mulVec v) ∧ mul (com v) (bar (com v)) 0 = 14 * form (v 0) (v 1) (v 2) := by
  constructor
  · funext i;
    fin_cases i <;>
        simp [com, lift3, C, gens, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      ring
  · simp [com, gens, mul, bar, tr, form]; ring

private theorem smith :
    ∃ L R : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit L ∧ IsUnit R ∧ L * C * R = Matrix.diagonal ![1, 1, 14] := by
  let L : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; -1, -3, 0; -5, -17, 1]
  let R : Matrix (Fin 3) (Fin 3) ℤ := !![1, -7, 15; 0, 1, -2; 0, 3, -7]
  refine
    ⟨L, R, L.isUnit_iff_isUnit_det.mpr ?_, R.isUnit_iff_isUnit_det.mpr ?_, by decide +kernel⟩
  · rw [show L.det = -1 by decide +kernel]; norm_num
  · rw [show R.det = -1 by decide +kernel]; norm_num

/-- **An index-fourteen commutator lattice in a ternary Clifford order**

For $q=x^2+2y^2+3z^2+yz+2xz+xy$ the half-discriminant is $14$. In its even Clifford
order write coordinates in the good basis $1,i,j,k$. The commutators $[j,k],[k,i],[i,j]$
are $(3,-2,-1,-2),(5,-1,-4,-1),(5,-2,-1,-6)$. The trace of $(s,I,J,K)$ is
$2s+I+2J+K$, so $(s,J,K)$ are free coordinates at trace zero. In these coordinates the
inclusion of the commutator lattice is
$\begin{pmatrix}3&5&5\\-1&-4&-1\\-2&-1&-6\end{pmatrix}$, with Smith invariants
$1,1,14$ and index fourteen. The norm on the three generators is $14q(x,y,z)$.
For pure vectors $u,v$, with product having pure part $w$, the exterior form satisfies
$-\det(u,v,w)=q(u\times v)$.

Source: John Voight, [Characterizing quaternion rings over an arbitrary base](https://jvoight.github.io/articles/quatchar-052618.pdf#page=8),
Example 1.11, p. 6; Example 2.5, p. 8; equation (3.2), p. 9, and Remark 3.5, p. 10.
The multiplication, norm and integral lattice index for this particular form are derived here. -/
public theorem the_index_fourteen_commutator_lattice_of_a_mixed_ternary_clifford_order :
    let mul (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
      ![(a 0) * (b 0) - 6 * (a 1) * (b 1) + 3 * (a 1) * (b 2) - (a 1) * (b 3) -
                    2 * (a 2) * (b 1) -
                  3 * (a 2) * (b 2) +
                (a 2) * (b 3) +
              4 * (a 3) * (b 1) -
            2 * (a 3) * (b 2) -
          2 * (a 3) * (b 3),
        (a 0) * (b 1) + (a 1) * (b 0) + (a 1) * (b 1) + (a 1) * (b 3) + 2 * (a 2) * (b 1) -
            (a 2) * (b 3) +
          (a 3) * (b 2),
        (a 0) * (b 2) + 2 * (a 1) * (b 3) + (a 2) * (b 0) + (a 2) * (b 1) +
              2 * (a 2) * (b 2) -
            2 * (a 3) * (b 1) +
          (a 3) * (b 2),
        (a 0) * (b 3) - 3 * (a 1) * (b 2) + (a 1) * (b 3) + 3 * (a 2) * (b 1) +
              (a 3) * (b 0) +
            2 * (a 3) * (b 2) +
          (a 3) * (b 3)]
    let tr (a : Fin 4 → ℤ) : ℤ := 2 * a 0 + a 1 + 2 * a 2 + a 3
    let bar (a : Fin 4 → ℤ) : Fin 4 → ℤ := ![tr a - a 0, -a 1, -a 2, -a 3]
    let form (x y z : ℤ) : ℤ := x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + y * z + 2 * x * z + x * y
    let bas (i : Fin 4) : Fin 4 → ℤ := fun j ↦ if j = i then 1 else 0
    let br (a b : Fin 4 → ℤ) : Fin 4 → ℤ := mul a b - mul b a
    let gens : Fin 3 → Fin 4 → ℤ := ![![3, -2, -1, -2], ![5, -1, -4, -1], ![5, -2, -1, -6]]
    let C : Matrix (Fin 3) (Fin 3) ℤ := !![3, 5, 5; -1, -4, -1; -2, -1, -6]
    let take3 (v : Fin 4 → ℤ) : Fin 3 → ℤ := ![v 0, v 2, v 3]
    let lift3 (w : Fin 3 → ℤ) : Fin 4 → ℤ := ![w 0, -2 * w 0 - 2 * w 1 - w 2, w 1, w 2]
    let com (v : Fin 3 → ℤ) : Fin 4 → ℤ := fun j ↦
      v 0 * gens 0 j + v 1 * gens 1 j + v 2 * gens 2 j
    let pure (v : Fin 3 → ℤ) : Fin 4 → ℤ := ![0, v 0, v 1, v 2]
    let cross (u v : Fin 3 → ℤ) : Fin 3 → ℤ :=
      ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
    (∀ x y z : Fin 4 → ℤ, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ v : Fin 4 → ℤ,
          mul (bas 0) v = v ∧
            mul v (bas 0) = v ∧
              mul v (bar v) = fun j ↦ if j = 0 then mul v (bar v) 0 else 0) ∧
        br (bas 2) (bas 3) = gens 0 ∧
          br (bas 3) (bas 1) = gens 1 ∧
            br (bas 1) (bas 2) = gens 2 ∧
              (∀ w : Fin 3 → ℤ, tr (lift3 w) = 0 ∧ take3 (lift3 w) = w) ∧
                (∀ z : Fin 4 → ℤ, tr z = 0 → lift3 (take3 z) = z) ∧
                  (∀ v : Fin 3 → ℤ,
                      com v = lift3 (C.mulVec v) ∧
                        mul (com v) (bar (com v)) 0 = 14 * form (v 0) (v 1) (v 2)) ∧
                    C.det = 14 ∧
                      (∃ L R : Matrix (Fin 3) (Fin 3) ℤ,
                          IsUnit L ∧ IsUnit R ∧ L * C * R = Matrix.diagonal ![1, 1, 14]) ∧
                        (∀ u v : Fin 3 → ℤ,
                          let w := mul (pure u) (pure v);
                          let d := cross u v;
                          -(u 0 * (v 1 * w 3 - v 2 * w 2) - u 1 * (v 0 * w 3 - v 2 * w 1) +
                                u 2 * (v 0 * w 2 - v 1 * w 1)) =
                            form (d 0) (d 1) (d 2)) := by
  intro mul tr bar form bas br gens C take3 lift3 com pure cross
  refine
    ⟨ass, ids, by decide +kernel, by decide +kernel, by decide +kernel, free3, free4, cnc, by
      decide +kernel, smith, ?_⟩
  intro u v w d; dsimp [w, d, mul, pure, cross, form]; ring

end MetaMathlibExt
