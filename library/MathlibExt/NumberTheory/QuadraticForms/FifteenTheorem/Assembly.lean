/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Reduction
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard

/-!
# The fifteen theorem from the ternary representation theorems

Combines the certificates for the four-dimensional escalators into `Univ4Statement` and, with
the escalation argument, proves the fifteen theorem for a positive definite integer matrix,
given the representation theorems of `TernaryFacts` and `HardFacts`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

/-- Every four-dimensional escalator represents every positive integer other than its recorded
exception, given the ternary representation theorems. -/
theorem univ4_of_facts (T : TernaryFacts) (X : HardFacts) : Univ4Statement := by
  intro j hj m hm hex
  by_cases h : j ∈ hard4
  · exact univ4_hard T X j hj h m hm
  · exact univ4_easy T j hj h m hm hex

/-- The fifteen theorem, given the ternary representation theorems: a positive definite integer
matrix represents every positive integer iff it represents `1, …, 15`. -/
theorem fifteen_of_facts (T : TernaryFacts) (X : HardFacts) {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℤ) (hQ : Q.PosDef) :
    (∀ m : ℕ, 0 < m → Represents Q m) ↔ ∀ k ∈ Finset.Icc (1 : ℤ) 15, Represents Q k := by
  refine ⟨fun hU k hk => ?_, reps_of_univ4 (univ4_of_facts T X) Q hQ⟩
  obtain ⟨h1, -⟩ := Finset.mem_Icc.mp hk
  have h := hU k.toNat (by omega)
  rwa [Int.toNat_of_nonneg (by omega)] at h

end MathlibExt.NumberTheory.FifteenTheorem
