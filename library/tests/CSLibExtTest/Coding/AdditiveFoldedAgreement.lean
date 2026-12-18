/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.AdditiveFoldedAgreement
import Mathlib.Tactic

open Cslib.CodingTheory.AdditiveFoldedAgreement Polynomial Finset

namespace CSLibExtTest.Coding.AdditiveFoldedAgreement

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F := ZMod 7

-- At a zero start a vanishing jet need not propagate even a single step: both checks
-- of R=X vanish at 0 but its value at 1 is nonzero.
example : (iterate (X : F[X]) 0).eval 0 = 0 ∧ (iterate (X : F[X]) 1).eval 0 = 0 ∧
    (X : F[X]).eval 1 ≠ 0 := by simp [iterate]

/-- **Equality at the root-count threshold is insufficient.** Over the field with seven
elements use one fully agreeing block $(1,1,1)$ at start one, message $f=1$ with $k=1$,
and $s=2$ coefficients $(X-1)(X-2)$ and one, of degrees at most $D=2$. Both received local
checks vanish. The two prefix points are roots of the residual, but it is a nonzero quadratic:
the prefix length times the number of agreements equals, rather than exceeds, $D+k-1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.5, second part labeled (e), p. 369; The exercise asks for sufficient
agreement in the prime-field setting. Here a separate example over the field of order seven
shows why a strict root-count comparison is needed: a nonzero quadratic passes two checks at
equality. -/
public theorem boundary_example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let P := (X - 1) * (X - C (2 : ZMod 7))
    let A : Fin 2 → (ZMod 7)[X] := ![P, 1]
    (∀ i : Fin 2, check A 1 (fun _ : Fin 3 ↦ 1) i.val = 0) ∧
      residual A 1 = P ∧ P.natDegree = 2 ∧ P ≠ 0 := by
  intro _ P A
  have he : residual A 1 = P := by
    simp [Cslib.CodingTheory.AdditiveFoldedAgreement.residual, Fin.sum_univ_two, A, iterate]
  have hz : P ≠ 0 := mul_ne_zero (by simpa using X_sub_C_ne_zero (1 : F)) (X_sub_C_ne_zero _)
  refine ⟨?_, he, ?_, hz⟩
  · intro i
    rw [check_eq A 1 _ (1 : F[X]) (by simp) (by have := i.isLt; omega), he]
    fin_cases i <;> norm_num [iterate, P]
  · change ((X - 1) * (X - C (2 : F))).natDegree = 2
    rw [← C_1, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
      natDegree_X_sub_C]

-- The strict bound permits an actual erroneous block. With A=(-1,1), D=0 and k=2,
-- the received block at 1 comes from X, while the block at 4 is all zero, not (4,5,6).
-- Both satisfy the local certificates; only the first block is used for agreement.
example : let A : Fin 2 → F[X] := ![-1, 1]
    let w := fun (b : Fin 2) (h : Fin 3) ↦ if b = 0 then 1 + (h.val : F) else 0
    residual A X = 0 ∧ w 1 0 ≠ (X : F[X]).eval 4 := by
  intro A w
  refine ⟨?_, by change (0 : F) ≠ (X : F[X]).eval 4; rw [eval_X]; decide⟩
  apply prime_blocks (N := 2) (m := 3) (s := 2) (k := 2) (D := 0) (by decide) (by decide)
    (by decide) (by decide) A (by intro j; fin_cases j <;> simp [A]) (X : F[X])
    (by rw [degree_X]; decide) w {0}
  · intro b i hi
    have hi' : i < 2 := hi
    interval_cases i <;> fin_cases b <;>
      norm_num [check, table, A, w, Fin.sum_univ_two, eval_neg]
  · intro b hb j
    have h : b = 0 := mem_singleton.mp hb
    simp [h, w]
  · decide

end CSLibExtTest.Coding.AdditiveFoldedAgreement
