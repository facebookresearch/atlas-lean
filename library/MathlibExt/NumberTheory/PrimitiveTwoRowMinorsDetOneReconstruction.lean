/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Gauss's reconstruction lemma for two-row integer matrices -/

namespace MetaMathlibExt
open Matrix Finset
open scoped MatrixGroups

private abbrev d {n : ℕ} (T : Matrix (Fin 2) (Fin n) ℤ) (i j : Fin n) :=
  T 0 i * T 1 j - T 0 j * T 1 i

private lemma mix {n : ℕ} (M N : Matrix (Fin 2) (Fin n) ℤ) (H : ∀ i j, d M i j = d N i j)
    (r : Fin 2) (i j k : Fin n) :
    (N r i * M 1 j - N r j * M 1 i)*M 0 k + (M 0 i * N r j - M 0 j * N r i)*M 1 k =
      d M i j * N r k := by
  calc _ = N r i * d M k j + N r j * d M i k := by dsimp only [d]; ring
       _ = _ := by rw [H,H,H]
                   rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> dsimp only [d] <;> ring

/-- **Primitive two-row matrices with the same corresponding minors differ by a unimodular map.**
Suppose the two-by-two minors of a two-row integral matrix $M$ generate the unit ideal in
$\mathbb Z$. If another matrix $N$ has the same corresponding minors, there is a single
matrix $A$ in $\mathrm{SL}_2(\mathbb Z)$ with $N=AM$.

Source: F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf),
Chapter 4, §4.3, Lemma 4.13 and its determinant-one application, pp. 70–71. -/
public theorem primitive_two_row_minors_det_one_reconstruction (n : ℕ)
    (M N : Matrix (Fin 2) (Fin n) ℤ) :
    let Δ (T : Matrix (Fin 2) (Fin n) ℤ) (i j : Fin n) := T 0 i * T 1 j - T 0 j * T 1 i
    Ideal.span (Set.range (fun s : Fin n × Fin n ↦ Δ M s.1 s.2)) = ⊤ →
    (∀ i j, Δ M i j = Δ N i j) → ∃ A : SL(2, ℤ), N = (A : Matrix _ _ ℤ) * M := by
  dsimp only; intro prim H
  change ∀ i j, d M i j = d N i j at H
  obtain ⟨w,hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp prim)
  change ∑ s, w s * d M s.1 s.2 = 1 at hw
  let a (r : Fin 2) (s : Fin n × Fin n) := N r s.1 * M 1 s.2 - N r s.2 * M 1 s.1
  let b (r : Fin 2) (s : Fin n × Fin n) := M 0 s.1 * N r s.2 - M 0 s.2 * N r s.1
  let A : Matrix (Fin 2) (Fin 2) ℤ := fun r ↦ ![∑ s, w s*a r s, ∑ s, w s*b r s]
  have eq : A * M = N := by
    ext r k; rw [Matrix.mul_apply, Fin.sum_univ_two]
    change (∑ s, w s*a r s)*M 0 k + (∑ s, w s*b r s)*M 1 k = N r k
    rw [sum_mul,sum_mul,← sum_add_distrib]
    calc _ = ∑ s, (w s * d M s.1 s.2) * N r k := by
           apply sum_congr rfl; intro s _
           have h := mix M N H r s.1 s.2 k
           change (w s*a r s)*M 0 k + (w s*b r s)*M 1 k = _
           rw [mul_assoc,mul_assoc,← mul_add,show a r s * M 0 k + b r s * M 1 k = _ from h]
           ring
         _ = _ := by rw [← sum_mul,hw,one_mul]
  have mult (i j : Fin n) : A.det * d M i j = d N i j := by
    rw [← eq,Matrix.det_fin_two]; simp only [d,Matrix.mul_apply,Fin.sum_univ_two]; ring
  have det : A.det = 1 := by
    calc A.det = A.det * ∑ s, w s * d M s.1 s.2 := by rw [hw,mul_one]
         _ = ∑ s, w s * d M s.1 s.2 := by
           rw [mul_sum]; apply sum_congr rfl; intro s _
           rw [mul_left_comm,mult,← H]
         _ = 1 := hw
  exact ⟨⟨A,det⟩,eq.symm⟩

end MetaMathlibExt
