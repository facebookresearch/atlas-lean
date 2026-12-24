/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Unsigned cube measurements identify a real linear form with three nonzero coefficients.**
For a coefficient vector $a$, measure the absolute value of its signed sum at each cube point.
An alternating four-corner difference of the squared measurements equals $8a_i a_j$ for
distinct coordinates. If at least three coordinates of $a$ are nonzero, another vector has
the same unsigned table exactly when it is $a$ or $-a$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.55(a–c), p. 66, studies the norm of a signed vector sum. The
inverse problem for real scalar coefficients with at least three nonzero entries, determined up
to a single global sign by the magnitudes of all signed sums, is proved here. -/
theorem unsigned_cube_linear_measurements {n : ℕ} (a b : Fin n → ℝ) :
    let L := fun (w : Fin n → ℝ) (x : BoolCube n) => ∑ i,w i*cubeVal (x i)
    let x := fun (U : Finset (Fin n)) (i : Fin n) => decide (i∉U)
    let E := fun w U => L w (x U)^2
    (∀ w i j,i≠j → E w ∅-E w {i}-E w {j}+E w {i,j}=8*w i*w j) ∧
      (∀ i j k,i≠j → i≠k → j≠k → a i≠0 → a j≠0 → a k≠0 →
        ((∀ y, |L a y|=|L b y|) ↔ b=a ∨ b=fun l => -a l)) := by
  classical
  intro L x E
  have form w U : L w (x U)=(∑ i,w i)-2*∑ i∈U,w i := by
    have term i : w i*cubeVal (x U i)=w i-2*(if i∈U then w i else 0) := by
      by_cases mem : i∈U <;> simp [x,mem]; ring
    dsimp only [L]; simp_rw [term,sum_sub_distrib,←mul_sum]; simp
  have mixed w i j (ne : i≠j) : E w ∅-E w {i}-E w {j}+E w {i,j}=8*w i*w j := by
    dsimp only [E]; simp only [form,sum_empty,sum_singleton,sum_pair ne]; ring
  refine ⟨mixed,?_⟩; intro i j k ij ik jk ai aj ak; constructor
  · intro same
    have e U : E a U=E b U := by
      change L a (x U)^2=L b (x U)^2; rw [←sq_abs, same, sq_abs]
    have pair u v (ne : u≠v) : b u*b v=a u*a v := by
      have h := mixed a u v ne; simp_rw [e] at h; linarith only [h,mixed b u v ne]
    have eq : b i^2=a i^2 := by
      apply mul_right_cancel₀ (mul_ne_zero aj ak)
      calc b i^2*(a j*a k)=b i^2*(b j*b k) := by rw [pair j k jk]
           _ = (b i*b j)*(b i*b k) := by ring
           _ = _ := by rw [pair i j ij,pair i k ik]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with plus|minus
    · left; funext l; by_cases il : i=l
      · exact il ▸ plus
      · have v := pair i l il; rw [plus] at v; exact mul_left_cancel₀ ai v
    · right; funext l; by_cases il : i=l
      · exact il ▸ minus
      · apply mul_left_cancel₀ ai; have v := pair i l il; rw [minus] at v; linarith only [v]
  · rintro (rfl|rfl) y
    · rfl
    · simp only [L,neg_mul,sum_neg_distrib,abs_neg]

end BooleanCube
