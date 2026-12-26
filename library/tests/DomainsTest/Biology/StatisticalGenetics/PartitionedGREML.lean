/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PartitionedGREML

/-! # Tests for partitioned GREML -/

open Matrix MathlibExt.Biology.StatisticalGenetics GREMLREML

namespace DomainsTest.Biology.StatisticalGenetics.PartitionedGREML

-- Two blocks of different sizes: the second block has identity GRM.
private def blocks : (c : Fin 2) → Matrix (Fin 2) (Fin (c.val + 1)) ℝ
  | 0 => !![1; -1]
  | 1 => !![1, 1; 1, -1]

example : partitionedGreml blocks ![2, 3] 5 10 =
    (!![10, -2; -2, 10], ![1 / 5, 3 / 10]) := by
  refine Prod.ext ?_ ?_
  · simp only [partitionedGreml, gremlCov, one_smul, Fin.sum_univ_two]
    change (2 : ℝ) • Matrix.of (GREML.grm !![1; -1]) +
      (3 : ℝ) • Matrix.of (GREML.grm !![1, 1; 1, -1]) + (5 : ℝ) • 1 = _
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [GREML.grm, Fin.sum_univ_two, Matrix.one_apply]
  · funext c
    fin_cases c <;> norm_num [partitionedGreml]

-- A single block recovers the ordinary GREML covariance.
example {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) (s e v : ℝ) :
    (partitionedGreml (m := fun _ : Fin 1 => m) (fun _ => Z) (fun _ => s) e v).1 =
      gremlCov (Matrix.of (GREML.grm Z)) (s, e) := by
  simp [partitionedGreml, gremlCov]

-- With no blocks there is just one residual term.
example {n : ℕ} (e v : ℝ) :
    (partitionedGreml (n := n) (m := fun _ : Fin 0 => 0) 0 0 e v).1 =
      e • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp [partitionedGreml, gremlCov]

-- No markers and a zero denominator use the total division convention.
example {n : ℕ} (s e : ℝ) :
    partitionedGreml (n := n) (m := fun _ : Fin 1 => 0) 0 (fun _ => s) e 0 =
      (e • (1 : Matrix (Fin n) (Fin n) ℝ), 0) := by
  refine Prod.ext ?_ ?_
  · ext i j
    simp [partitionedGreml, gremlCov, GREML.grm]
  · funext c
    simp [partitionedGreml]

end DomainsTest.Biology.StatisticalGenetics.PartitionedGREML
