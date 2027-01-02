/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.HedgeQuantile

/-!
# Tests for the quantile regret of Hedge

* A singleton set gives the Hoeffding bound against that expert.
* The whole set of experts: Hedge pays at most the average expert loss plus `η T / 8`.
* The quantile form with half of four experts: if two experts have loss at most `c`, Hedge pays
  at most `c + log 2 / η + η T / 8`.
-/

namespace CSLibExtTest.MachineLearning.HedgeQuantile

open Cslib.MachineLearning.Hedge Real

variable {n : ℕ}

example {η : ℝ} (hη : 0 < η) (ls : List (Fin n → ℝ)) (hb : Bounded ls) (i : Fin n) :
    algLoss η ls (fun _ => 1) ≤ expertLoss i ls + log n / η + η * ls.length / 8 := by
  simpa using algLoss_le_avg_hoeffding hη ls hb {i} (Finset.singleton_nonempty i)

example {η : ℝ} (hη : 0 < η) (ls : List (Fin (n + 1) → ℝ)) (hb : Bounded ls) :
    algLoss η ls (fun _ => 1) ≤
      (∑ i, expertLoss i ls) / (n + 1 : ℕ) + η * ls.length / 8 := by
  have h := algLoss_le_avg_hoeffding hη ls hb Finset.univ Finset.univ_nonempty
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Finset.card_univ, Fintype.card_fin, div_self hn, log_one, zero_div, add_zero] at h
  exact h

example {η : ℝ} (hη : 0 < η) (ls : List (Fin 4 → ℝ)) (hb : Bounded ls) (c : ℝ)
    (hcard : 2 ≤ (Finset.univ.filter fun i => expertLoss i ls ≤ c).card) :
    algLoss η ls (fun _ => 1) ≤ c + log 2 / η + η * ls.length / 8 := by
  have h := algLoss_le_of_le_card_filter hη ls hb c (k := 2) (by norm_num) hcard
  norm_num at h
  exact h

end CSLibExtTest.MachineLearning.HedgeQuantile
