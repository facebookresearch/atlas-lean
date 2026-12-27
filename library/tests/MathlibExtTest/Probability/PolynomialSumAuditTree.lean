/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PolynomialSumAuditTree
import Mathlib.Tactic

/-! # Adaptive polynomial sum checks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, Algorithm 2.3 and Lemma 2.4, pp. 13–14. Vadhan gives a randomized polynomial identity test and its root bound, used here as background. The sum-check protocol is due to C. Lund, L. Fortnow, H. Karloff and N. Nisan (J. ACM 39(4), 1992) (not read; unverified); S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of January 2007, Chapter 8, §8.5.2, proof of Theorem 8.18, inequalities (8)–(10), give the recursion and the multiplicative soundness bound. Here the rounds have their own challenge sets and degree bounds. -/

open MathlibExt.Probability.PolynomialSumAuditTree Finset Polynomial
namespace PolynomialSumAuditTreeTest
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev F := ZMod 5
private def S : Finset F := univ
private def spec : List (Finset F × ℕ) := [(S,1),(S,1)]
private noncomputable def msg : List F → F[X]
  | [] => X
  | r::_ => C r * X
-- False initial claim 1 for the identically zero terminal function. The second polynomial
-- depends on the first challenge. Precisely 16 of the 25 challenge pairs reject: both
-- challenges must be nonzero. The independent uniform false acceptance rate is thus 9/25.
example : total spec = 25 ∧ safe spec = 16 ∧ reject (fun _ ↦ 0) msg spec [] 1 = 16 := by
  have deg (r : F) : (C r * X).natDegree ≤ 1 := (natDegree_mul_le ..).trans (by simp)
  norm_num [reject,total,safe,spec,msg,S,deg]; decide +kernel
-- A message of excessive degree is rejected without querying the next stage.
example : reject (fun _ ↦ 0) (fun _ ↦ (X : F[X])^2) spec [] 1 = 25 := by
  norm_num [reject,total,spec,S]
end PolynomialSumAuditTreeTest
