/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.TwoStateSymmetricProcess

/-! # Tests for the moments of two-state laws with given agreement probabilities -/

namespace DomainsTest.Biology.Phylogenetics.TwoStateSymmetricProcess

open MeasureTheory ProbabilityTheory Domains.Biology.Phylogenetics.TwoStateSymmetricProcess

variable {V : Type*} (P : Measure (V → Fin 2)) [IsProbabilityMeasure P]
  (hstat : ∀ t, HasLaw (fun x : V → Fin 2 => x t) (bernoulliMeasure 1 0 ⟨1 / 2, by norm_num⟩) P)

include hstat

-- No graph is involved. With every pair of coordinates agreeing almost surely (all lengths `0`),
-- each covariance is `1/4` and each conditional variance vanishes.
example (hagree : ∀ s t, P.real {x | x t = x s} = 1) (u v : V) :
    cov[fun x : V → Fin 2 => ((x u).val : ℝ), fun x => ((x v).val : ℝ); P] = 1 / 4 := by
  have h := (cov_eq_and_variance_cond_eq P (fun _ _ => 0) hstat
    (fun s t => by rw [hagree]; norm_num)).1 u v
  simpa using h

example (hagree : ∀ s t, P.real {x | x t = x s} = 1) (t₁ t₂ : V) (b : Fin 2) :
    Var[fun x : V → Fin 2 => ((x t₂).val : ℝ); P[|{x | x t₁ = b}]] = 0 := by
  have h := (cov_eq_and_variance_cond_eq P (fun _ _ => 0) hstat
    (fun s t => by rw [hagree]; norm_num)).2 t₁ t₂ b
  simpa using h

-- With agreement probability `3/4` for distinct coordinates (lengths `log 2` off the diagonal),
-- the variance of one coordinate given another is `3/16`.
example [DecidableEq V] (hagree : ∀ s t, P.real {x | x t = x s} = if s = t then 1 else 3 / 4)
    (t₁ t₂ : V) (ht : t₁ ≠ t₂) (b : Fin 2) :
    Var[fun x : V → Fin 2 => ((x t₂).val : ℝ); P[|{x | x t₁ = b}]] = 3 / 16 := by
  have hexp : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hexp2 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    rw [show -2 * Real.log 2 = -Real.log 2 + -Real.log 2 by ring, Real.exp_add, hexp]
    norm_num
  have h := (cov_eq_and_variance_cond_eq P (fun s t => if s = t then 0 else Real.log 2) hstat
    (fun s t => by
      rw [hagree]
      by_cases hst : s = t
      · norm_num [hst]
      · norm_num [hst, hexp])).2 t₁ t₂ b
  simp only at h
  rw [h, ite_eq_right ht, hexp2]
  norm_num

end DomainsTest.Biology.Phylogenetics.TwoStateSymmetricProcess
