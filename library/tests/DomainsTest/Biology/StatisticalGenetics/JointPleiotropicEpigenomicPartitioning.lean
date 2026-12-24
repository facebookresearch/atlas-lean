/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.JointPleiotropicEpigenomicPartitioning
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for joint pleiotropic and epigenomic partitioning

Closed checks:

- the Pearson correlation of $(0, 1, 2)$ with itself is $1$, its $p$-value is $0$ and its penalty
  is $0$;
- the Pearson correlation of $(0, 1, 2)$ with its reverse $(2, 1, 0)$ is $-1$, its $p$-value is
  $1$ and its penalty is $\infty$;
- a constant vector has correlation $0$ with any vector, and on two entries its $p$-value is $1/2$
  with a finite penalty;
- the SNP-to-trait matrix puts a product of scores in the concordant or the discordant column of
  an auxiliary trait, according to the sign input;
- a tissue profile with two nonzero entries in one column is not feasible.

The definitions are real-valued and not executable.
-/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.JointPleiotropicEpigenomicPartitioning

open Domains.Biology.StatisticalGenetics.JointPleiotropicEpigenomicPartitioning
open Matrix

/-! ## Correlations, p-values and penalties -/

/-- $\sqrt 4 = 2$. -/
theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]

/-- The Pearson correlation of $(0, 1, 2)$ with itself is $1$. -/
theorem pearson_self : pearson ![(0 : ℝ), 1, 2] ![0, 1, 2] = 1 := by
  simp only [pearson, MathlibExt.Probability.FiniteProbability.sxy,
    MathlibExt.Probability.FiniteProbability.sampleMean, MathlibExt.Probability.Causality.popMean,
    Fin.sum_univ_three, Fintype.card_fin]
  norm_num [sqrt_four]

example : pCorr ![(0 : ℝ), 1, 2] ![0, 1, 2] = 0 := by
  simp [pCorr, pearson_self]

example : penalty ![(0 : ℝ), 1, 2] ![0, 1, 2] = 0 :=
  ((pCorr_mem_Icc_and_penalty _ _).2.2).2 (by simp [pCorr, pearson_self])

/-- The Pearson correlation of $(0, 1, 2)$ with $(2, 1, 0)$ is $-1$. -/
theorem pearson_reverse : pearson ![(0 : ℝ), 1, 2] ![2, 1, 0] = -1 := by
  simp only [pearson, MathlibExt.Probability.FiniteProbability.sxy,
    MathlibExt.Probability.FiniteProbability.sampleMean, MathlibExt.Probability.Causality.popMean,
    Fin.sum_univ_three, Fintype.card_fin]
  norm_num [sqrt_four]

example : penalty ![(0 : ℝ), 1, 2] ![2, 1, 0] = ⊤ :=
  ((pCorr_mem_Icc_and_penalty _ _).2.1).2 (by norm_num [pCorr, pearson_reverse])

/-- The Pearson correlation of the constant vector $(1, 1)$ with $(0, 3)$ is $0$. -/
theorem pearson_const : pearson ![(1 : ℝ), 1] ![0, 3] = 0 := by
  simp [pearson, MathlibExt.Probability.FiniteProbability.sxy,
    MathlibExt.Probability.FiniteProbability.sampleMean, MathlibExt.Probability.Causality.popMean,
    Fin.sum_univ_two]

example : pCorr ![(1 : ℝ), 1] ![0, 3] = 1 / 2 := by
  norm_num [pCorr, pearson_const]

example : penalty ![(1 : ℝ), 1] ![0, 3] ≠ ⊤ := fun h => by
  have h1 := ((pCorr_mem_Icc_and_penalty _ _).2.1).1 h
  norm_num [pCorr, pearson_const] at h1

/-! ## The SNP-to-trait matrix and the constraints -/

example (pf : Fin 2 → ℝ) (pa : Fin 2 → Unit → ℝ) (s : FineMapped pf) :
    traitMatrix pf pa (fun _ _ => true) s ((), true) = pf s.1 * pa s.1 () ∧
      traitMatrix pf pa (fun _ _ => true) s ((), false) = 0 := by
  simp [traitMatrix]

example : ¬ Feasible (0 : Matrix (Fin 1) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
    (fun _ _ => 1 : Matrix (Fin 2) (Fin 1) ℝ) := by
  rintro ⟨-, -, -, h⟩
  exact absurd (h 0 0 1 one_ne_zero one_ne_zero) (by decide)

end DomainsTest.Biology.StatisticalGenetics.JointPleiotropicEpigenomicPartitioning
