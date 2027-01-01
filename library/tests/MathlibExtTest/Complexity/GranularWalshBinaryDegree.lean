/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GranularWalshBinaryDegree
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f a : Finset (Fin 3) → ℤ)
    (h : ∀ R, (2:ℤ)^1*f R=∑ T,a T*∏ i∈T,if i∈R then (-1:ℤ) else 1) :
    ∃ b : Finset (Fin 3) → ℤ, (∀ R, f R=∑ S∈R.powerset,b S) ∧
      (∀ S, 1<S.card → (2:ℤ)^(S.card-1) ∣ b S) ∧
      ∀ R,(f R : ZMod 2)=∑ S∈R.powerset,if S.card≤1 then (b S : ZMod 2) else 0 :=
  granular_walsh_binary_degree 1 f a h

namespace GranularWalshBinaryDegreeTest

-- Boundary case `k = 1` with two-bit XOR: `2 f = 1 - χ_{0,1}`, so the quadratic coefficient is
-- `-2` (vanishing modulo two) while both linear coefficients survive.
/-- Two-bit XOR as a zero-one table on the set of negative signs. -/
def xor2 (R : Finset (Fin 2)) : ℤ := if R.card = 1 then 1 else 0

/-- Walsh coefficients of `2 * xor2`: `1` at the empty set and `-1` at `{0, 1}`. -/
def xorWalsh (T : Finset (Fin 2)) : ℤ := if T = ∅ then 1 else if T = univ then -1 else 0

example : ∃ b : Finset (Fin 2) → ℤ, (∀ R, xor2 R = ∑ S ∈ R.powerset, b S) ∧
    b univ = -2 ∧ b {0} = 1 ∧ b {1} = 1 ∧ (2:ℤ) ∣ b univ ∧
    (b univ : ZMod 2) = 0 ∧ (b {0} : ZMod 2) = 1 ∧ (b {1} : ZMod 2) = 1 ∧
    ∀ R, (xor2 R : ZMod 2) = ∑ S ∈ R.powerset, if S.card ≤ 1 then (b S : ZMod 2) else 0 := by
  have walsh : ∀ R, (2:ℤ)^1 * xor2 R =
      ∑ T, xorWalsh T * ∏ i ∈ T, if i ∈ R then (-1:ℤ) else 1 := by decide
  obtain ⟨b, hr, hd, hm⟩ := granular_walsh_binary_degree 1 xor2 xorWalsh walsh
  have h0 := hr ∅
  have h1 := hr {0}
  have h2 := hr {1}
  have h3 := hr {0, 1}
  have p0 : ({0} : Finset (Fin 2)).powerset = {∅, {0}} := by decide
  have p1 : ({1} : Finset (Fin 2)).powerset = {∅, {1}} := by decide
  rw [p0, sum_pair (by decide)] at h1
  rw [p1, sum_pair (by decide)] at h2
  rw [sum_powerset_insert (by decide), p1, sum_pair (by decide),
    sum_pair (by decide)] at h3
  simp only [xor2, powerset_empty, sum_singleton, insert_empty] at h0 h1 h2 h3
  have e0 : b ∅ = 0 := by simpa using h0.symm
  have e1 : b {0} = 1 := by norm_num [e0] at h1; omega
  have e2 : b {1} = 1 := by norm_num [e0] at h2; omega
  have hu : (univ : Finset (Fin 2)) = {0, 1} := by decide
  have e3 : b univ = -2 := by
    rw [hu]; norm_num [e0, e1, e2] at h3; omega
  refine ⟨b, hr, e3, e1, e2, by simpa [hu] using hd univ (by decide), ?_, ?_, ?_, hm⟩
  · rw [e3]; decide
  · rw [e1]; decide
  · rw [e2]; decide

end GranularWalshBinaryDegreeTest
