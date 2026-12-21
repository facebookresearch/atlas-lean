/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Attention.NadarayaWatson
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for softmax attention as a Nadaraya–Watson kernel smoother
-/

set_option autoImplicit false

open Cslib.MachineLearning.Attention.NadarayaWatson

namespace CSLibExtTest.MachineLearning.Attention.NadarayaWatsonTests

/-- With one key, the smoother returns its value: the weight cancels. -/
example : nadarayaWatson (fun _ : Fin 1 => (2 : ℝ)) (fun _ => ![1, 3]) = ![1, 3] := by
  ext i
  fin_cases i <;> norm_num [nadarayaWatson]

/-- The exponential-kernel form at a negative inverse temperature and in dimension `0`, which the
page's form (`β > 0`, `d_k ≥ 1`) excludes. -/
example (q : EuclideanSpace ℝ (Fin 0)) (k : Fin 3 → EuclideanSpace ℝ (Fin 0))
    (v : Fin 3 → Fin 2 → ℝ) :
    ∑ j, Cslib.MachineLearning.softmax (fun j => -1 * inner ℝ q (k j)) j • v j
      = nadarayaWatson (fun j => exponentialKernel (-1) q (k j)) v :=
  sum_softmax_smul_eq_nadarayaWatson_exponentialKernel (-1) q k v

/-- The Gaussian form with no keys, which the page's form (`n ≥ 1`) excludes. -/
example (β : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (hq : q ∈ Metric.sphere 0 1)
    (k : Fin 0 → EuclideanSpace ℝ (Fin 2)) (v : Fin 0 → Fin 1 → ℝ) :
    ∑ j, Cslib.MachineLearning.softmax (fun j => β * inner ℝ q (k j)) j • v j
      = nadarayaWatson (fun j => gaussianKernel (2 / β) ‖q - k j‖) v :=
  sum_softmax_smul_eq_nadarayaWatson_gaussianKernel β q k v hq finZeroElim

/-- The Gaussian form at a negative inverse temperature, with the query and both keys equal to
the first standard basis vector of `ℝ²`. -/
example (v : Fin 2 → Fin 3 → ℝ) :
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ∑ j, Cslib.MachineLearning.softmax (fun _ : Fin 2 => -2 * inner ℝ e e) j • v j
      = nadarayaWatson (fun _ : Fin 2 => gaussianKernel (2 / -2) ‖e - e‖) v := by
  intro e
  have he : e ∈ Metric.sphere 0 1 :=
    mem_sphere_zero_iff_norm.mpr (EuclideanSpace.orthonormal_single.1 0)
  exact sum_softmax_smul_eq_nadarayaWatson_gaussianKernel (-2) e (fun _ => e) v he
    (fun _ => he)

end CSLibExtTest.MachineLearning.Attention.NadarayaWatsonTests
