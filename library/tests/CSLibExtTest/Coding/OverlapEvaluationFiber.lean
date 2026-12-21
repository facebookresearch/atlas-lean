/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.OverlapEvaluationFiber
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open Cslib.CodingTheory.OverlapEvaluation Polynomial Finset Module

namespace CSLibExtTest.Coding.OverlapEvaluationFiber

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Two matches versus one on three-element sets.** Store the affine polynomial $X+1$ at
$0,1,2$ over the field of order seven. Querying $1,2,3$ recovers it at the exact two-node
threshold. Querying $2,3,4$ leaves seven possibilities and the decoder refuses to select one.
In particular the different constant polynomial three gives the identical partial response.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §21.2.2, Algorithm 21.2.1 and Lemma 21.2.1, p. 409. The book
states $(t-k)$-completeness and efficient implementation for equal-size sets; these specific
finite counts and the contrasting witness are checked here. -/
public theorem seven_element_grid :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let S : Finset (ZMod 7) := {0,1,2}
    let J : Finset (ZMod 7) := {1,2,3}
    let J' : Finset (ZMod 7) := {2,3,4}
    let f : (ZMod 7)[X] := X + 1
    let v := table S f
    decode J 2 v = some f ∧ candidates J 2 v = {f} ∧ decode J' 2 v = none ∧
      (candidates J' 2 v).card = 7 ∧ finrank (ZMod 7) (observe S J' 2).range = 1 ∧
      C (3 : ZMod 7) ≠ f ∧ ∀ a ∈ J', table S (C 3) a = v a := by
  intro _ S J J' f v
  have hf : f.degree < (2 : ℕ) := by
    rw [show f.degree = 1 by simpa only [C_1] using degree_X_add_C (1 : ZMod 7)]; decide
  have h : (S ∩ J).card = 2 := by decide +kernel
  have h' : (S ∩ J').card = 1 := by decide +kernel
  refine ⟨?_, (singleton_iff S J f hf).mpr h.ge, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [h, le_refl, ite_true] using (recovery S J f hf).1
  · simpa only [h', show ¬2 ≤ 1 by decide, ite_false] using (recovery S J' f hf).1
  · simpa only [h', ZMod.card, Nat.reduceSub, pow_one] using fiber_card S J' f hf
  · simpa only [h', show min 2 1 = 1 by decide] using (ranks S J' 2).1
  · intro he
    have hh := congrArg (fun p : (ZMod 7)[X] ↦ p.coeff 1) he
    simp [f, Polynomial.coeff_one] at hh
  · intro a ha
    by_cases hs : a ∈ S
    · have hval : a = 2 := by
        have hi : S ∩ J' = {2} := by decide +kernel
        simpa only [hi, mem_singleton] using (mem_inter.mpr ⟨hs,ha⟩ : a ∈ S ∩ J')
      subst a; simp only [v, table, ite_eq_left hs, f, eval_C, eval_add, eval_X, eval_one]; decide
    · simp [v, table, hs]

end CSLibExtTest.Coding.OverlapEvaluationFiber
