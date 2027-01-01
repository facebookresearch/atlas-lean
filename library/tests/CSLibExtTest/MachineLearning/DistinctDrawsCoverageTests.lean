/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DistinctDrawsCoverage

/-!
# Tests for distinct draws and the right answers

* With a wrong answer of weight $9/10$ and a right one of weight $1/10$, two distinct draws miss the
  right answer with probability $0$, and two independent draws with probability $81/100$.
* With ten answers of weight $1/10$, one of them right, five distinct draws miss it with
  probability less than $(9/10)^5$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.DistinctDrawsCoverage

open Finset Cslib.Crypto.Privacy Cslib.MachineLearning.GumbelTopOrder
  Cslib.MachineLearning.DistinctDrawsCoverage

/-- With a wrong answer of weight $9/10$ and a right one of weight $1/10$, two distinct draws miss
the right answer with probability $0$, and two independent draws with probability $81/100$. -/
example :
    ∑ s ∈ univ.filter (fun s : Fin 2 → Fin 2 => ∀ m, s m ∉ ({1} : Finset (Fin 2))),
        drawProb ![9 / 10, 1 / 10] (List.ofFn s) = 0 ∧
    ∑ s ∈ univ.filter (fun s : Fin 2 → Fin 2 => ∀ m, s m ∉ ({1} : Finset (Fin 2))),
        ∏ m, ![(9 : ℝ) / 10, 1 / 10] (s m) / ∑ j, ![(9 : ℝ) / 10, 1 / 10] j = 81 / 100 := by
  refine ⟨?_, ?_⟩
  · have hf : univ.filter (fun s : Fin 2 → Fin 2 => ∀ m, s m ∉ ({1} : Finset (Fin 2))) =
        {fun _ => 0} := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.forall_fin_two]
      constructor
      · rintro ⟨h0, h1⟩
        funext m
        fin_cases m <;> simp_all <;> omega
      · rintro rfl; simp
    rw [hf, sum_singleton]
    simp [drawProb, orderedDrawProb_cons]
  · rw [sum_prod_miss]
    norm_num [Fin.sum_univ_two]

/-- With ten answers of weight $1/10$, one of them right, five distinct draws miss it with
probability less than $(9/10)^5$. -/
example :
    ∑ s ∈ univ.filter (fun s : Fin 5 → Fin 10 => ∀ m, s m ∉ ({0} : Finset (Fin 10))),
        drawProb (fun _ => (1 : ℝ) / 10) (List.ofFn s) < (9 / 10) ^ 5 := by
  have h := sum_drawProb_miss_lt (w := fun _ : Fin 10 => (1 : ℝ) / 10) (fun _ => by norm_num)
    ({0} : Finset (Fin 10)) (k := 5) (by norm_num) (by norm_num) (by norm_num)
  have e := sum_prod_miss (fun _ : Fin 10 => (1 : ℝ) / 10) {0} 5
  rw [e] at h
  norm_num at h
  norm_num
  exact h

end CSLibExtTest.MachineLearning.DistinctDrawsCoverage
