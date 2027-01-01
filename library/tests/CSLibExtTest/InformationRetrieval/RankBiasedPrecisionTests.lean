/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.RankBiasedPrecision
import Mathlib.Tactic.NormNum

/-!
# Tests for rank-biased precision

* Patience $1/2$ and one relevant document, at rank $1$: rank-biased precision $1/2$.
* Every rank relevant, for every patience $0 \le p < 1$: rank-biased precision $1$.
* Patience $4/5$ and $10$ judged ranks: every completion of the judgments lies within
  $(4/5)^{10} = 1048576/9765625$ above the value with $0$ beyond rank $10$.
* Patience $1/2$: the reader looks at $2$ ranks on average.

The second example assumes $0 \le p < 1$, the third relevance values in $[0, 1]$; the others have no
hypothesis.
-/

namespace CSLibExtTest.InformationRetrieval.RankBiasedPrecision

open MeasureTheory ProbabilityTheory Cslib.InformationRetrieval

/-- Patience $1/2$ and one relevant document, at rank $1$: rank-biased precision $1/2$. -/
example : rbp (1 / 2) (fun i => if i = 0 then 1 else 0) = 1 / 2 := by
  simp only [rbp, ite_mul, one_mul, zero_mul]
  rw [tsum_ite_eq]
  norm_num

/-- Every rank relevant, for every patience $0 \le p < 1$: rank-biased precision $1$. -/
example {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) : rbp p (fun _ => 1) = 1 := by
  have h := (rbp_residual hp hp1 (r := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) 0).2.2
  simpa [rbp] using h

/-- Patience $4/5$ and $10$ judged ranks: every completion lies within $1048576/9765625$ above the
value with $0$ beyond rank $10$. -/
example {r : ℕ → ℝ} (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) :
    rbp (4 / 5) (fun i => if i < 10 then r i else 0) ≤ rbp (4 / 5) r ∧
      rbp (4 / 5) r ≤ rbp (4 / 5) (fun i => if i < 10 then r i else 0) + 1048576 / 9765625 := by
  obtain ⟨h1, h2, -⟩ := rbp_residual (p := 4 / 5) (by norm_num) (by norm_num) hr 10
  refine ⟨h1, h2.trans_eq ?_⟩
  norm_num

/-- Patience $1/2$: the reader looks at $2$ ranks on average. -/
example : ∫ n, ((n : ℝ) + 1) ∂geometricMeasure ⟨1 - 1 / 2, by norm_num, by norm_num⟩ = 2 := by
  have h := (rbp_eq_integral (p := 1 / 2) (by norm_num) (by norm_num)
    (r := fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)).2.2
  rw [h]
  norm_num

end CSLibExtTest.InformationRetrieval.RankBiasedPrecision
