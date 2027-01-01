/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PersuadingAJudge
import Mathlib.Tactic

/-! # Tests for persuading a judge

The examples take the prior $\mu_0 = 3/10$ of guilt and the threshold $\tau = 1/2$, with the judge
convicting at a posterior of at least $1/2$. The binary policy that says guilty to every guilty
defendant and to $3/7$ of the innocent ones gives a conviction with probability $3/5$ and the
posterior $1/2$ after the message guilty; full disclosure gives $3/10$; and no finite scheme
gives more than $3/5$. The last example assumes a finite scheme: laws $g$ and $i$ that are
nonnegative and sum to $1$; every other hypothesis is proved. -/

open Finset MathlibExt.GameTheory.BinaryPersuasion MathlibExt.GameTheory.PersuadingAJudge

namespace MathlibExtTest.GameTheory.PersuadingAJudge

-- The policy that says guilty to every guilty defendant and to 3/7 of the innocent ones.
private noncomputable def advocate : Policy :=
  ⟨1, 4 / 7, ⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩

/-- The advocate's policy exaggerates guilt and says guilty to $3/7$ of the innocent defendants;
with $\mu_0 = 3/10$ and $\tau = 1/2$ the judge convicts with probability $3/5$, and the posterior
of guilt after the message guilty is $1/2$. -/
example : advocate.IsExaggeration ∧ advocate.prob true false = 3 / 7 ∧
    convictionProb (3 / 10) (1 / 2) (fun s => advocate.prob s true)
      (fun s => advocate.prob s false) = 3 / 5 ∧
    posterior (3 / 10) advocate true = 1 / 2 := by
  refine ⟨rfl, by simp only [advocate, Policy.prob]; norm_num, ?_, ?_⟩
  · rw [convictionProb, sum_filter, Fintype.sum_bool]
    simp only [advocate, Policy.prob]
    norm_num
  · rw [posterior, signalProb, Fintype.sum_bool]
    simp only [advocate, Policy.prob, stateProb]
    norm_num

/-- With $\mu_0 = 3/10$ and $\tau = 1/2$, full disclosure gives a conviction with probability
$3/10$. -/
example : convictionProb (3 / 10) (1 / 2) (fun s => Policy.fullDisclosure.prob s true)
    (fun s => Policy.fullDisclosure.prob s false) = 3 / 10 := by
  rw [convictionProb, sum_filter, Fintype.sum_bool]
  simp only [Policy.fullDisclosure, Policy.prob]
  norm_num

/-- With $\mu_0 = 3/10$ and $\tau = 1/2$, no finite scheme gives a conviction with probability
above $3/5$. -/
example {M : Type*} [Fintype M] (g i : M → ℝ) (hg : ∀ m, 0 ≤ g m) (hi : ∀ m, 0 ≤ i m)
    (hgs : ∑ m, g m = 1) (his : ∑ m, i m = 1) :
    convictionProb (3 / 10) (1 / 2) g i ≤ 3 / 5 := by
  have h := convictionProb_le_min (μ₀ := 3 / 10) (τ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) hg hi hgs his
  have hmin : min (1 : ℝ) (3 / 10 / (1 / 2)) = 3 / 5 := by norm_num
  rwa [hmin] at h

end MathlibExtTest.GameTheory.PersuadingAJudge
