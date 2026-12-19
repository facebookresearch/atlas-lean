/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.OverlappingParityExtraction
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum

/-!
# Fair marginal parities with nonuniform joint output

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 6.5, p. 170, uses disjoint parities. The tables examined
here use overlapping rows and are not the disjoint-block construction of the proposition. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace OverlappingParityExtractionTest

open MathlibExt.InformationTheory.OverlappingParityExtraction MathlibExt.Probability.MarkovMixing
open Finset

private def rationalMass {n : ℕ} (A : Fin 2 → Word n) (p : Fin n → ℚ) (y : Word 2) : ℚ :=
  ∑ x : Word n, if parity A x = y then ∏ i, (if x i = 0 then 1-p i else p i) else 0

private lemma castIf (P : Prop) [Decidable P] (a b : ℚ) :
    ((if P then a else b : ℚ) : ℝ) = if P then (a : ℝ) else b := by split_ifs <;> rfl

attribute [local simp] castIf

private abbrev liftRat (q : ℚ) : ℝ := q

private lemma castMass {n : ℕ} (A : Fin 2 → Word n) (p : Fin n → ℚ) (y : Word 2) :
    (rationalMass A p y : ℝ) = output A (fun i ↦ (p i : ℝ)) y := by
  simp [rationalMass, output]

/-- **Duplicating one fair input.** Both outputs are individually fair, but only the two
constant words occur; the joint statistical distance from uniform is one half.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 6.5, p. 170, avoids this overlap by disjoint blocks.
The duplicate-row example and its exact probabilities are computed here. -/
theorem duplicate :
    let q := output (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ZMod 2)) (fun _ ↦ (1/2 : ℝ))
    (∀ j : Fin 2, (∑ y, if y j = 1 then q y else 0) = 1/2) ∧
      (∀ y, q y = if y 0 = y 1 then 1/2 else 0) ∧ tvDist q (fun _ ↦ 1/4) = 1/2 := by
  intro q
  let w := rationalMass (fun (_ : Fin 2) (_ : Fin 1) ↦ 1) (fun _ ↦ 1/2)
  have mass (y : Word 2) : q y = (w y : ℝ) := by
    simpa [q,w] using (castMass (fun (_ : Fin 2) (_ : Fin 1) ↦ 1) (fun _ ↦ 1/2) y).symm
  have h₁ : ∀ j : Fin 2, (∑ y, if y j = 1 then w y else 0) = 1/2 := by dsimp [w]; decide +kernel
  have h₂ : ∀ y, w y = if y 0 = y 1 then 1/2 else 0 := by dsimp [w]; decide +kernel
  have h₃ : (∑ y, |w y - 1/4|) / 2 = 1/2 := by dsimp [w]; decide +kernel
  simp_rw [mass, tvDist_eq_sum_abs_sub_div_two, mass]
  exact ⟨fun j ↦ by simpa [liftRat] using congrArg liftRat (h₁ j),
    fun y ↦ by simpa [liftRat] using congrArg liftRat (h₂ y),
    by simpa [liftRat] using congrArg liftRat h₃⟩

/-- **A surjective overlap with unequal biases.** Output $x_0+x_1$ and $x_1+x_2$ from
independent bits with probabilities $(1/4,1/2,3/4)$ of one. Each output is fair, yet equal-bit
pairs each have mass $3/16$ and unequal pairs each have mass $5/16$. Their TV is $1/8$ and
collision probability $17/64$. Thus full row rank does not by itself give independence.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 6.5, p. 170, assumes independent *inputs*. The overlapping
full-rank example and these joint values are calculated here. -/
theorem adjacent :
    let A := fun (j : Fin 2) (i : Fin 3) ↦
      (if i.val = j.val ∨ i.val = j.val+1 then 1 else 0 : ZMod 2)
    let p := fun i : Fin 3 ↦ (i.val+1 : ℝ)/4
    let q := output A p
    Function.Surjective (parity A) ∧ (∀ j : Fin 2, (∑ y, if y j = 1 then q y else 0) = 1/2) ∧
      (∀ y, q y = if y 0 = y 1 then 3/16 else 5/16) ∧
      (∑ y, q y ^ 2) = 17/64 ∧ tvDist q (fun _ ↦ 1/4) = 1/8 := by
  intro A p q
  let w := rationalMass A (fun i ↦ (i.val+1 : ℚ)/4)
  have mass (y : Word 2) : q y = (w y : ℝ) := by
    simpa [q,p,w] using (castMass A (fun i ↦ (i.val+1 : ℚ)/4) y).symm
  have hf : ∀ y : Word 2, ∃ x : Word 3, parity A x = y := by dsimp [A]; decide +kernel
  have h₁ : ∀ j : Fin 2, (∑ y, if y j = 1 then w y else 0) = 1/2 := by dsimp [w,A]; decide +kernel
  have h₂ : ∀ y, w y = if y 0 = y 1 then 3/16 else 5/16 := by dsimp [w,A]; decide +kernel
  have h₃ : (∑ y, w y ^ 2) = 17/64 := by dsimp [w,A]; decide +kernel
  have h₄ : (∑ y, |w y - 1/4|) / 2 = 1/8 := by dsimp [w,A]; decide +kernel
  simp_rw [mass, tvDist_eq_sum_abs_sub_div_two, mass]
  exact ⟨hf, fun j ↦ by simpa [liftRat] using congrArg liftRat (h₁ j),
    fun y ↦ by simpa [liftRat] using congrArg liftRat (h₂ y),
    by simpa [liftRat] using congrArg liftRat h₃,
    by simpa [liftRat] using congrArg liftRat h₄⟩

end OverlappingParityExtractionTest
