/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Compute the norm and trace of an arbitrary pure cubic element

## References

* W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf), November 14, 2012, §2.4, Definition 2.4.2 and Proposition 2.4.3, pp. 33–34, and Exercise 19(e), p. 203, which asks for an example of such a matrix in a cubic field.
-/

namespace Algebra

/-- **Norm and trace in a pure cubic power basis.** Let $R$ be a commutative ring, $S$ a
commutative $R$-algebra, $d \in R$ and $t \in S$ with $t^3 = d$, such that $1, t, t^2$ is an
$R$-basis $B$ of $S$. For $a, b, c \in R$ and $x = a + bt + ct^2$, the matrix of multiplication by
$x$ in $B$ (column $j$ holds the coordinates of $x B_j$) is
$\begin{pmatrix} a & dc & db \\ b & a & dc \\ c & b & a \end{pmatrix}$; the trace of $x$ over
$R$ is $3a$ and its norm is $a^3 + db^3 + d^2c^3 - 3dabc$.

Source: W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf), November 14, 2012, §2.4, Definition 2.4.2 and Proposition 2.4.3, pp. 33–34, and Exercise 19(e), p. 203, which asks for an example of such a matrix in a cubic field. The coordinate formulas and their extension to a commutative base ring are
derived here from the multiplication matrix. -/
public theorem pure_cubic_norm_trace {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (B : Module.Basis (Fin 3) R S) (t : S) (d : R) (ht : t ^ 3 = algebraMap R S d)
    (h₀ : B 0 = 1) (h₁ : B 1 = t) (h₂ : B 2 = t ^ 2) (a b c : R) :
    let x := a • B 0 + b • B 1 + c • B 2
    leftMulMatrix B x = !![a, d*c, d*b; b, a, d*c; c, b, a] ∧
      trace R S x = 3*a ∧ norm R x = a^3 + d*b^3 + d^2*c^3 - 3*d*a*b*c := by
  intro x
  have hx₀ : x * B 0 = a • B 0 + b • B 1 + c • B 2 := by
    change x * B 0 = x
    rw [h₀, mul_one]
  have hx₁ : x * B 1 = (d*c) • B 0 + a • B 1 + b • B 2 := by
    dsimp [x]; rw [h₀,h₁,h₂]; simp only [Algebra.smul_def,map_mul,mul_one]
    rw [← ht]; ring
  have hx₂ : x * B 2 = (d*b) • B 0 + (d*c) • B 1 + a • B 2 := by
    dsimp [x]; rw [h₀,h₁,h₂]; simp only [Algebra.smul_def,map_mul,mul_one]
    rw [← ht]; ring
  have M : leftMulMatrix B x = !![a, d*c, d*b; b, a, d*c; c, b, a] := by
    ext i j
    rw [leftMulMatrix_eq_repr_mul]
    fin_cases j
    · change B.repr (x * B 0) i = _
      rw [hx₀]; fin_cases i <;> simp [Module.Basis.repr_self]
    · change B.repr (x * B 1) i = _
      rw [hx₁]; fin_cases i <;> simp [Module.Basis.repr_self]
    · change B.repr (x * B 2) i = _
      rw [hx₂]; fin_cases i <;> simp [Module.Basis.repr_self]
  refine ⟨M, ?_, ?_⟩
  · rw [trace_eq_matrix_trace B, M, Matrix.trace_fin_three]; simp; ring
  · rw [norm_eq_matrix_det B, M, Matrix.det_fin_three]; simp; ring

end Algebra
