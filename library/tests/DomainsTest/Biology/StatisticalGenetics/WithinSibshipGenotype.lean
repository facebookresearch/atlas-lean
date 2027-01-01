/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.WithinSibshipGenotype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for within-sibship genotype decomposition -/

open WantedExt.Biology.WithinSibshipGenotypeWanted

-- Equal coefficients recover the population design, with the same covariates.
example {I : Type*} [Fintype I] (n : I → ℕ) (k : ℕ)
    (g x : (i : I) → Fin (n i) → ℝ) (c : (i : I) → Fin (n i) → Fin k → ℝ)
    (b : ℝ) (γ : Fin k → ℝ) :
    withinLoss n k g x c b b γ = populationLoss n k g x c b γ := by
  unfold withinLoss populationLoss
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold withinDeviation
  ring

-- At the minimum family size, identical genotypes leave the within coefficient unidentified.
example (x : Unit → Fin 2 → ℝ) (b t a : ℝ) :
    withinLoss (fun _ => 2) 0 (fun _ _ => 1) x (fun _ _ _ => 0) b a (fun _ => 0) =
      withinLoss (fun _ => 2) 0 (fun _ _ => 1) x (fun _ _ _ => 0) t a (fun _ => 0) := by
  norm_num [withinLoss, withinDeviation, familyMean, Fin.sum_univ_two]

-- For genotypes 0 and 2 with phenotypes 1 and 5 the slope is 2, independently of the mean fit.
example (b a : ℝ)
    (hfit : ∀ t s : ℝ,
      withinLoss (fun _ : Unit => 2) 0 (fun _ j => 2 * j.val) (fun _ j => 1 + 4 * j.val)
        (fun _ _ _ => 0) b a (fun _ => 0) ≤
      withinLoss (fun _ : Unit => 2) 0 (fun _ j => 2 * j.val) (fun _ j => 1 + 4 * j.val)
        (fun _ _ _ => 0) t s (fun _ => 0)) : b = 2 := by
  let G : Unit → Fin 2 → Fin 3 := fun _ j => if j = 0 then 0 else 2
  have h := (withinSibship_decomposition_and_direct_effects.{0, 0} Unit (fun _ => 2)
    (fun _ => le_rfl)).1 G
  have hratio := h.2.2 (fun _ j => 1 + 4 * j.val) b a
  norm_num [G, withinLoss, withinDeviation, familyMean, Fin.sum_univ_two] at hratio hfit
  exact hratio hfit |>.1
