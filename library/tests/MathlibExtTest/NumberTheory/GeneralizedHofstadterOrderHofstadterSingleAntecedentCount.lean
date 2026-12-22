/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterSingleAntecedentCount
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for counts of singleton Hofstadter fibres
-/

open Filter Topology MetaMathlibExt
open scoped goldenRatio

-- When k = 1, every nonempty initial segment contains just one value with a singleton fibre.
example (n : ℕ) :
    ((Finset.range (n + 1)).filter fun j => Nat.card {m // hofstadterF 1 m = j} = 1).card = 1 := by
  have h := hofstadter_single_antecedent_count (k := 1) le_rfl (α := 1 / 2) (β := 2)
    (by norm_num) (by norm_num)
  simpa using (h.1 (n + 1) (Nat.succ_pos n)).2

-- Both descriptions of the count for Hofstadter's G and its density in terms of φ.
example :
    (∀ n, 0 < n →
      ((Finset.range n).filter fun j => Nat.card {m // hofstadterF 2 m = j} = 1).card =
          2 * n - 1 - hofL 2 (n - 1) ∧
        ((Finset.range n).filter fun j => Nat.card {m // hofstadterF 2 m = j} = 1).card =
          n - hofstadterF 2 (n - 1)) ∧
      Tendsto (fun n : ℕ =>
          (((Finset.range n).filter fun j => Nat.card {m // hofstadterF 2 m = j} = 1).card : ℝ) /
            n) atTop (𝓝 (2 - φ)) := by
  have h := hofstadter_single_antecedent_count (by decide : 1 ≤ 2) (α := φ - 1) (β := φ)
    ⟨sub_pos.mpr Real.one_lt_goldenRatio, by linarith [Real.goldenRatio_sq]⟩
    ⟨Real.goldenRatio_pos, by simp [Real.goldenRatio_sq]⟩
  exact ⟨by simpa only [Nat.reduceSub, Function.iterate_one] using h.1, h.2.2 ▸ h.2.1⟩
