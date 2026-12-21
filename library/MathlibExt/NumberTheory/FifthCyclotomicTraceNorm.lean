/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate trace and norm for the fifth cyclotomic field

## References

* T. Weston, [*Algebraic Number Theory*](https://sites.google.com/view/taweston/home),
  Exercise 1.19, p. 23, and Solution 1.19, pp. 138–139.
-/

namespace MetaMathlibExt
open Polynomial Matrix
open scoped Matrix

private def mat (a b c d : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![a, -d, d-c, c-b; b, a-d, -c, d-b; c, b-d, a-c, -b; d, c-d, b-c, a-b]

private lemma determinant (a b c d : ℚ) :
    (mat a b c d).det = (a^2+b^2+c^2+d^2-(a*b+b*c+c*d+a*c+a*d+b*d)/2)^2 -
      5*(a*c+a*d+b*d-a*b-b*c-c*d)^2/4 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  let D (i j k l m n o p q : ℚ) := i*m*q-i*n*p-j*l*q+j*n*o+k*l*p-k*m*o
  change (-1:ℚ)^0 * a * D (a-d) (-c) (d-b) (b-d) (a-c) (-b) (c-d) (b-c) (a-b) +
    (-1:ℚ)^1 * (-d) * D b (-c) (d-b) c (a-c) (-b) d (b-c) (a-b) +
    (-1:ℚ)^2 * (d-c) * D b (a-d) (d-b) c (b-d) (-b) d (c-d) (a-b) +
    (-1:ℚ)^3 * (c-b) * D b (a-d) (-c) c (b-d) (a-c) d (c-d) (b-c) = _
  dsimp [D]; ring

private lemma coord_matrix {K : Type*} [Field K] [Algebra ℚ K] {ζ : K}
    (e : Module.Basis (Fin 4) ℚ K) (hb : ∀ i, e i = ζ ^ (i : ℕ))
    (h : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (a b c d : ℚ) :
    let z := algebraMap ℚ K a + algebraMap ℚ K b*ζ + algebraMap ℚ K c*ζ^2 + algebraMap ℚ K d*ζ^3
    Algebra.leftMulMatrix e z = mat a b c d := by
  let z := algebraMap ℚ K a + algebraMap ℚ K b*ζ + algebraMap ℚ K c*ζ^2 + algebraMap ℚ K d*ζ^3
  have power (x : K) (r s t u : ℚ) (hx : x=r • e 0+s • e 1+t • e 2+u • e 3) (i : Fin 4) :
      e.repr x i = ![r,s,t,u] i := by
    rw [hx]; fin_cases i <;> simp [Module.Basis.repr_self]
  have H (j : Fin 4) : z*e j = (mat a b c d 0 j) • e 0 + (mat a b c d 1 j) • e 1 +
      (mat a b c d 2 j) • e 2 + (mat a b c d 3 j) • e 3 := by
    simp only [hb,Algebra.smul_def]; fin_cases j <;> dsimp [z,mat] <;> push_cast
    · ring
    · linear_combination (algebraMap ℚ K d)*h
    · linear_combination ((algebraMap ℚ K d)*ζ+algebraMap ℚ K c-algebraMap ℚ K d)*h
    · linear_combination ((algebraMap ℚ K d)*ζ^2+(algebraMap ℚ K c-algebraMap ℚ K d)*ζ+
        algebraMap ℚ K b-algebraMap ℚ K c)*h
  ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul]; change e.repr (z*e j) i = _
  rw [power _ _ _ _ _ (H j)]; fin_cases i <;> rfl

/-- **The rational trace and norm on the fifth cyclotomic power basis.**
Let $K$ be the fifth cyclotomic field over $\mathbb Q$, $\zeta$ any primitive fifth root
in $K$, and $z=a+b\zeta+c\zeta^2+d\zeta^3$ for rationals $a,b,c,d$. Write
$A=a^2+b^2+c^2+d^2$, $B=ab+bc+cd$, $C=ac+ad+bd$. Then the trace of $z$ is $4a-b-c-d$,
and its norm is $(A-(B+C)/2)^2-5(C-B)^2/4$.

Source: T. Weston, [*Algebraic Number Theory*](https://sites.google.com/view/taweston/home),
Exercise 1.19, p. 23, and Solution 1.19, pp. 138–139. -/
public theorem cyclotomic_five_coordinate_trace_norm {K : Type*} [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {5} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 5) (a b c d : ℚ) :
    let z := algebraMap ℚ K a + algebraMap ℚ K b*ζ + algebraMap ℚ K c*ζ^2 + algebraMap ℚ K d*ζ^3
    let A := a^2+b^2+c^2+d^2
    let B := a*b+b*c+c*d
    let C := a*c+a*d+b*d
    Algebra.trace ℚ K z = 4*a-b-c-d ∧ Algebra.norm ℚ z = (A-(B+C)/2)^2-5*(C-B)^2/4 := by
  classical
  let pb := hζ.powerBasis ℚ
  have hd : pb.dim=4 := by
    rw [show pb.dim = _ from hζ.powerBasis_dim ℚ,← hζ.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat (by decide)),natDegree_cyclotomic]; decide
  let e := pb.basis.reindex (finCongr hd)
  have he (i : Fin 4) : e i = ζ^(i:ℕ) := by
    rw [Module.Basis.reindex_apply,pb.basis_eq_pow]
    exact congrArg (· ^ (i : ℕ)) (hζ.powerBasis_gen ℚ)
  have hg := hζ.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,zero_add] at hg
  have hm := coord_matrix e he (by linear_combination hg) a b c d
  dsimp only at hm ⊢; rw [Algebra.trace_eq_matrix_trace e,Algebra.norm_eq_matrix_det e,hm]
  refine ⟨?_,?_⟩
  · simp [Matrix.trace,Fin.sum_univ_four,mat]; ring
  · rw [determinant]; ring

end MetaMathlibExt
