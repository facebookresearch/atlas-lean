/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.SpeckerBlatterTernaryOpenGardenProblem37444

/-!
# Consequences of the ternary counterexample

One sentence and modulus defeat every positive period beyond every cutoff.
-/

open MathlibExt.ModelTheory.SpeckerBlatterTernaryOpenGardenProblem37444Wanted

private lemma witnesses : ∃ φ m, 1 < m ∧ ∀ p : ℕ, 0 < p → ∀ N : ℕ, ∃ n ≥ N,
    specCount φ (n + p) % m ≠ specCount φ n % m := by
  by_contra! h
  apply speckerBlatterTernary_refuted
  intro φ m hm
  by_cases e : m = 1
  · exact ⟨1, by decide, 0, fun n _ => by simp [e, Nat.mod_one]⟩
  exact h φ m (by omega)

example : ∃ φ m, 1 < m ∧
    (∃ n ≥ 1000, specCount φ (n + 6) % m ≠ specCount φ n % m) ∧
    (∃ n ≥ 1000, specCount φ (n + 35) % m ≠ specCount φ n % m) := by
  obtain ⟨φ, m, hm, h⟩ := witnesses
  exact ⟨φ, m, hm, h 6 (by decide) 1000, h 35 (by decide) 1000⟩
