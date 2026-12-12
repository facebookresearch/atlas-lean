/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.SharedTrainingNoveltyDependence
import Mathlib.Tactic

/-! # Dependence of two unseen-label probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent samples, p. 24; §3.5.4, second moments, pp. 68–69. Vadhan considers independent samples and variance. The shared training table and its sharp dependence exceptions are proved in the imported module; this example checks `miss = 1/2`. -/

open MathlibExt.Probability.SharedTrainingNoveltyDependence
namespace SharedTrainingNoveltyDependenceTest
example : miss (fun _ : Bool ↦ (1/2:ℝ)) (fun _ : Fin 1 ↦ true)=1/2 := by
  norm_num [miss_eq_sum,Fintype.sum_bool]
end SharedTrainingNoveltyDependenceTest
