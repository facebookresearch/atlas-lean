/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SharedExploration
import Mathlib.Tactic

/-! # Tests for shared exploration

The examples take a safe arm paying $s = 1/2$ and a risky arm good with probability $\mu = 2/5$, so
that $s/(2 - s) = 1/3 < \mu < s$ and $\kappa = 1/2$. A lone learner explores and gets $11/10$. With
two learners the unique symmetric equilibrium has each explore with probability $1/2$, nobody
explores with probability $1/4$, and each learner gets $11/10$; with three learners every symmetric
equilibrium has $(1 - q)^2 = 1/2$. These values satisfy $0 < s < 1$ and $s/(2 - s) < \mu < s$, so
also $s \in [0, 1]$ and $\mu \le s$, and the numbers of learners $2$ and $3$ are at least $2$, as
the theorems assume. The last example assumes a symmetric equilibrium $q$; one exists by the main
theorem. -/

open MathlibExt.GameTheory.SharedExploration

namespace MathlibExtTest.GameTheory.SharedExploration

-- The constant κ is 1/2 for s = 1/2 and μ = 2/5.
private lemma kappa_eq : kappa (2 / 5) (1 / 2) = 1 / 2 := by
  norm_num [kappa]

/-- A lone learner with $s = 1/2$ and $\mu = 2/5$ explores, and exploring is worth $11/10$. -/
example (q : ℝ) :
    expectedPayoff (2 / 5) (1 / 2) q 0 false ≤ expectedPayoff (2 / 5) (1 / 2) q 0 true ∧
    expectedPayoff (2 / 5) (1 / 2) q 0 true = 11 / 10 := by
  refine ⟨(lone_explores_iff (by norm_num) (by norm_num) (by norm_num) q).2 (by norm_num), ?_⟩
  rw [(expectedPayoff_eq (by norm_num) (by norm_num) (by norm_num) q 0).1]
  norm_num

/-- With $s = 1/2$, $\mu = 2/5$ and two learners, exploring with probability $1/2$ is the unique
symmetric equilibrium. -/
example : IsSymmetricEquilibrium (2 / 5) (1 / 2) (1 / 2) 2 ∧
    ∀ q, IsSymmetricEquilibrium (2 / 5) (1 / 2) q 2 → q = 1 / 2 := by
  have h := isSymmetricEquilibrium_iff (μ := 2 / 5) (s := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (le_refl 2)
  rw [kappa_eq] at h
  refine ⟨(h _).2 ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, fun q hq => ?_⟩
  have := ((h q).1 hq).2
  norm_num at this
  linarith

/-- With $s = 1/2$, $\mu = 2/5$ and two learners, in the symmetric equilibrium nobody explores with
probability $1/4$ and each learner gets $11/10$. -/
example : (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 4 ∧
    expectedPayoff (2 / 5) (1 / 2) (1 / 2) 1 false = 11 / 10 := by
  have hq : IsSymmetricEquilibrium (2 / 5) (1 / 2) (1 / 2) 2 := by
    rw [isSymmetricEquilibrium_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (le_refl 2), kappa_eq]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have h := (noneProb_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_refl 2)
    hq).2.1
  refine ⟨by norm_num, ?_⟩
  rw [h]
  norm_num

/-- With $s = 1/2$, $\mu = 2/5$ and three learners, every symmetric equilibrium has
$(1 - q)^2 = 1/2$. -/
example (q : ℝ) (hq : IsSymmetricEquilibrium (2 / 5) (1 / 2) q 3) : (1 - q) ^ 2 = 1 / 2 := by
  have h := ((isSymmetricEquilibrium_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : 2 ≤ 3) q).1 hq).2
  rw [kappa_eq] at h
  norm_num at h ⊢
  exact h

end MathlibExtTest.GameTheory.SharedExploration
