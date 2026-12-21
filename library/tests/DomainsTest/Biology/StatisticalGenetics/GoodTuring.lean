/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.GoodTuring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.GoodTuring

open Finset WantedExt.Biology.StatisticalGenetics.GoodTuringWanted

example {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1) :
    expect 1 p (fun ω => (freqOfFreq ω 1 : ℝ)) = 1 := by
  have h := expect_missingMass p hp hp₁ 0
  simpa [expect, massSeen, count, sampleProb, hp₁] using h.symm

example :
    expect 1 (fun _ : Fin 2 => (1 / 2 : ℝ))
        (fun ω => massSeen (fun _ => (1 / 2 : ℝ)) ω 0) =
      expect 2 (fun _ : Fin 2 => (1 / 2 : ℝ))
        (fun ω => (freqOfFreq ω 1 : ℝ)) / 2 := by
  convert expect_missingMass (fun _ : Fin 2 => (1 / 2 : ℝ))
    (by intro a; norm_num) (by norm_num) 1 using 1
  norm_num

example :
    expect 2 (fun a : Fin 2 => if a = 0 then (1 : ℝ) else 0)
        (fun ω => massSeen (fun a => if a = 0 then (1 : ℝ) else 0) ω 0) =
      expect 3 (fun a : Fin 2 => if a = 0 then (1 : ℝ) else 0)
        (fun ω => (freqOfFreq ω 1 : ℝ)) / 3 := by
  convert expect_missingMass (fun a : Fin 2 => if a = 0 then (1 : ℝ) else 0)
    (by intro a; split_ifs <;> norm_num) (by norm_num) 2 using 1
  norm_num

-- The identity for species seen `r` times, at `r = 0`, is the identity for the missing mass.
example {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1) (N : ℕ) :
    expect N p (fun ω => massSeen p ω 0) =
      expect (N + 1) p (fun ω => (freqOfFreq ω 1 : ℝ)) / (N + 1) := by
  simpa using expect_massSeen p hp hp₁ N 0

-- Species seen once in one draw from the uniform distribution on two species.
example :
    expect 1 (fun _ : Fin 2 => (1 / 2 : ℝ))
        (fun ω => massSeen (fun _ => (1 / 2 : ℝ)) ω 1) =
      2 * expect 2 (fun _ : Fin 2 => (1 / 2 : ℝ))
        (fun ω => (freqOfFreq ω 2 : ℝ)) / 2 := by
  convert expect_massSeen (fun _ : Fin 2 => (1 / 2 : ℝ))
    (by intro a; norm_num) (by norm_num) 1 1 using 1
  norm_num

-- The general identity takes weights that are not a probability distribution: with the weights
-- `2` and `1` on two species, the sample of size `0` gives total weight `3` to the species seen
-- `0` times, so the weighted count of the species seen once in one draw is `3`.
example :
    expect 1 (fun a : Fin 2 => if a = 0 then (2 : ℝ) else 1) (fun ω => (freqOfFreq ω 1 : ℝ)) =
      3 := by
  have h := expect_massSeen_eq_expect_freqOfFreq
    (fun a : Fin 2 => if a = 0 then (2 : ℝ) else 1) 0 0
  have h0 : expect 0 (fun a : Fin 2 => if a = 0 then (2 : ℝ) else 1)
      (fun ω => massSeen (fun a : Fin 2 => if a = 0 then (2 : ℝ) else 1) ω 0) = 3 := by
    norm_num [expect, massSeen, count, sampleProb, Fin.sum_univ_two]
  rw [h0] at h
  simpa using h.symm

-- Negative weights are allowed too.
example (N r : ℕ) :
    expect N (fun a : Fin 2 => if a = 0 then (3 : ℝ) else -1)
        (fun ω => massSeen (fun a : Fin 2 => if a = 0 then (3 : ℝ) else -1) ω r) =
      (r + 1) * expect (N + 1) (fun a : Fin 2 => if a = 0 then (3 : ℝ) else -1)
        (fun ω => (freqOfFreq ω (r + 1) : ℝ)) / (N + 1) :=
  expect_massSeen_eq_expect_freqOfFreq _ N r

end DomainsTest.Biology.StatisticalGenetics.GoodTuring
