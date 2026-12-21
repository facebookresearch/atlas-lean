/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.HankelSparseRecovery
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open Polynomial Finset Matrix MathlibExt.Combinatorics.Coding.Prony

namespace MathlibExtTest.Combinatorics.Coding.Prony

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev F := ZMod 7
private def data : Fin (2 * 2) → F := ![0, 6, 4, 0]

/-- **Recovery with vanishing first and last samples.** In the field with seven elements,
use ratio three, exponents below six, and two terms. The measured values $(0,6,4,0)$ give
an invertible Hankel matrix despite the cancellations; the algorithm finds exponents zero
and two and returns $1+3X^2$, not a polynomial with the shifted coefficient six.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.2(2)(e), pp. 262–263 asks for sparse term
recovery. The four-sample calculation over the seven-element field, including cancellation at
both endpoints, is a test chosen here. -/
public theorem four_sample_example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let s : Fin (2 * 2) → ZMod 7 := ![0, 6, 4, 0]
    (hankel s).det ≠ 0 ∧ scan 6 3 s = {0, 2} ∧ recover 6 3 s = 1 + C 3 * X ^ 2 := by
  let f : F[X] := 1 + C 3 * X ^ 2
  have hsupp : f.support = {0, 2} := by
    ext j
    simp only [f, mem_support_iff, coeff_add, coeff_one, coeff_C_mul_X_pow, mem_insert,
      mem_singleton]
    by_cases h₀ : j = 0 <;> by_cases h₂ : j = 2 <;> simp_all [show (3 : F) ≠ 0 by decide]
  have hdeg : f.degree < (6 : ℕ) := by
    apply (degree_add_le ..).trans_lt (max_lt ?_ ?_)
    · rw [degree_one]; decide
    · rw [degree_C_mul (by decide), degree_X_pow]; decide
  have hi : Function.Injective (fun i : Fin 6 ↦ (3 : F) ^ i.val) := by
    intro i j; exact (show ∀ i j : Fin 6, (3 : F) ^ i.val = 3 ^ j.val → i = j by decide) i j
  have hm : ∀ i : Fin (2 * 2), data i = f.eval (3 ^ (i.val + 1)) := by
    simp only [f, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X]; decide +kernel
  have h := recover_geometric (3 : F) (by decide) hi f hdeg (by simp [hsupp] : f.support.card = 2)
    data hm
  exact ⟨h.1, h.2.1.trans hsupp, h.2.2⟩

-- This is a monic annihilator on nodes, not their reciprocals. In this example the nodes
-- are 1 and 2; the two original coefficients 1 and 3 are shifted to weights 1 and 6.
example : annihilator data = (X - C (1 : F)) * (X - C (2 : F)) := by
  let β : Fin 2 → F := ![1, 2]
  let w : Fin 2 → F := ![1, 6]
  have hi : Function.Injective β := by
    intro i j; exact (show ∀ i j, β i = β j → i = j by dsimp [β]; decide) i j
  have h := (hankel_prediction data β w hi (by dsimp [w]; decide)
    (by dsimp [w, β, Fin.sum_univ_two, data]; decide +kernel)).2.2
  simpa only [Fin.prod_univ_two, show β 0 = 1 by rfl, show β 1 = 2 by rfl] using h

end MathlibExtTest.Combinatorics.Coding.Prony
