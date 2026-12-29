/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Computational-basis measurements in the two possible orders -/

@[expose] public section
namespace BornRegisters

/-- **Marginal mass of one register outcome.**
For a complex amplitude vector on a finite slice, sum the squared moduli of its entries.
For a row of a joint state this is the probability of that first-register outcome; a column
plays the symmetric role if the second register is measured first.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 20 exercises, Exercise 3, p. 431,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the finite-outcome Born mass
used for the exercise's measurements. -/
def weight {I : Type*} [Fintype I] (v : I → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

/-- **Conditional amplitude after observing a slice.**
Divide each surviving amplitude by the square root of the slice mass. On an impossible
outcome return the zero vector only as a total-function convention; that vector is not a
normalized post-measurement state. A branch of positive mass is normalized.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 20 exercises, Exercise 3, p. 431,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This supplies the conditional-state
normalization used to compare orders. -/
noncomputable def post {I : Type*} [Fintype I] (v : I → ℂ) (i : I) : ℂ :=
  if weight v = 0 then 0 else v i / (Real.sqrt (weight v) : ℂ)

private theorem atom {I : Type*} [Fintype I] (v : I → ℂ) (i : I) :
    weight v * Complex.normSq (post v i) = Complex.normSq (v i) := by
  have nonneg : 0 ≤ weight v := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have le : Complex.normSq (v i) ≤ weight v := Finset.single_le_sum
    (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
  by_cases h : weight v = 0
  · simp [post,h]; linarith [Complex.normSq_nonneg (v i)]
  · rw [post,ite_eq_right h,Complex.normSq_div,Complex.normSq_ofReal,←pow_two,Real.sq_sqrt nonneg]
    field_simp

private theorem normalized {A : Type*} [Fintype A] (v : A → ℂ) (pos : 0 < weight v) :
    weight (post v) = 1 := by
  have eq : weight v * weight (post v) = weight v := by
    change weight v * (∑ i, Complex.normSq (post v i)) = _
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => atom v i)
  apply mul_left_cancel₀ pos.ne'
  simpa using eq

/-- **Either sequential order recovers the joint measurement law.**
Take normalized amplitudes on a finite product of basis labels. For any pair of outcomes,
the row mass times the conditional second probability and the column mass times the
conditional first probability both equal the original squared modulus. Every positive-mass
row or column is a normalized state after the first measurement. The joint probabilities
sum to one, and no independence or product-state hypothesis is needed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 20 exercises, Exercise 3, p. 431,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks this for two bits.
The finite product and treatment of impossible branches are proved here. -/
theorem order {I J : Type*} [Fintype I] [Fintype J] (ψ : I → J → ℂ)
    (norm : ∑ i, weight (ψ i) = 1) :
    (∀ i j, weight (ψ i)*Complex.normSq (post (ψ i) j) = Complex.normSq (ψ i j) ∧
      weight (fun k => ψ k j)*Complex.normSq (post (fun k => ψ k j) i) = Complex.normSq (ψ i j)) ∧
    (∀ i, 0 < weight (ψ i) → weight (post (ψ i)) = 1) ∧
    (∀ j, 0 < weight (fun k => ψ k j) → weight (post (fun k => ψ k j)) = 1) ∧
    (∑ j, weight (fun i => ψ i j)) = 1 := by
  refine ⟨fun i j => ⟨atom _ _,atom _ _⟩,fun i => normalized _,fun j => normalized _,?_⟩
  change (∑ j, ∑ i, Complex.normSq (ψ i j)) = 1
  rw [Finset.sum_comm]; exact norm

end BornRegisters
