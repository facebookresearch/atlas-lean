/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.LGraphSuppressor.CompleteGraph
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Ecology.LGraphSuppressor.CompleteGraph`

The two populations compared have the same size. On `K_6` the fixation probability is `32/63` at
`r = 2` and `1/364` at `r = 1/3`; `ℓ_6` lies below the first and above the second. On a single
vertex a mutant is fixed from the start. The signs are also checked at `r = 3/2` for `ℓ_8` and at
`r = 1/2` for `ℓ_10`, and the neutral values at `N = 8`. The comparisons at `r = 2` and `r = 1/2`
are combined into one statement about a mutation and its reverse.
-/

namespace DomainsTest.Biology.Ecology.LGraphSuppressor.CompleteGraph

open Domains.Biology.Ecology.BirthDeathMoran Domains.Biology.Ecology.LGraphSuppressor
  WantedExt.Biology.Ecology.IsothermalTheoremWanted

-- `ℓ_N` and `K_N` have the same number of vertices.
example (n : ℕ) : Fintype.card (Fin 2 × Fin n ⊕ Fin 2) = Fintype.card (Fin (2 * n + 2)) := by simp

-- The well-mixed values at `N = 6`.
example : fixationProb (⊤ : SimpleGraph (Fin 6)) (fun _ => 2) (fun _ => 1) = 32 / 63 := by
  rw [(lGraph_suppressor_completeGraph (n := 2) (Or.inl rfl) two_pos).1 (by norm_num) 6
    (by norm_num)]
  norm_num [moranFixation]

example : fixationProb (⊤ : SimpleGraph (Fin 6)) (fun _ => 1 / 3) (fun _ => 1) = 1 / 364 := by
  rw [(lGraph_suppressor_completeGraph (n := 2) (r := 1 / 3) (Or.inl rfl) (by norm_num)).1
    (by norm_num) 6 (by norm_num)]
  norm_num [moranFixation]

-- The smallest population: one vertex, already mutant.
example : fixationProb (⊤ : SimpleGraph (Fin 1)) (fun _ => 2) (fun _ => 1) = 1 := by
  rw [(lGraph_suppressor_completeGraph (n := 2) (Or.inl rfl) two_pos).1 (by norm_num) 1 one_pos]
  norm_num [moranFixation]

example : fixationProb (lGraph 2) (fun _ => 2) (fun _ => 1) <
    fixationProb (⊤ : SimpleGraph (Fin 6)) (fun _ => 2) (fun _ => 1) :=
  (lGraph_suppressor_completeGraph (n := 2) (Or.inl rfl) two_pos).2.1 one_lt_two

example : fixationProb (⊤ : SimpleGraph (Fin 6)) (fun _ => 1 / 3) (fun _ => 1) <
    fixationProb (lGraph 2) (fun _ => 1 / 3) (fun _ => 1) :=
  (lGraph_suppressor_completeGraph (n := 2) (Or.inl rfl) (by norm_num)).2.2.1 (by norm_num)

example : fixationProb (lGraph 3) (fun _ => 3 / 2) (fun _ => 1) <
    fixationProb (⊤ : SimpleGraph (Fin 8)) (fun _ => 3 / 2) (fun _ => 1) :=
  (lGraph_suppressor_completeGraph (n := 3) (Or.inr (Or.inl rfl)) (by norm_num)).2.1 (by norm_num)

example : fixationProb (⊤ : SimpleGraph (Fin 10)) (fun _ => 1 / 2) (fun _ => 1) <
    fixationProb (lGraph 4) (fun _ => 1 / 2) (fun _ => 1) :=
  (lGraph_suppressor_completeGraph (n := 4) (Or.inr (Or.inr rfl)) (by norm_num)).2.2.1
    (by norm_num)

-- Neutral mutants: the formula for `r ≠ 1` reads `0 / 0` at `r = 1` and does not give this value.
example : fixationProb (lGraph 3) (fun _ => 1) (fun _ => 1) = 1 / 8 ∧
    fixationProb (⊤ : SimpleGraph (Fin 8)) (fun _ => 1) (fun _ => 1) = 1 / 8 ∧
    moranFixation 1 8 = 0 := by
  obtain ⟨-, -, -, h, hK⟩ :=
    lGraph_suppressor_completeGraph (n := 3) (Or.inr (Or.inl rfl)) one_pos
  exact ⟨by rw [h]; norm_num, by rw [hK]; norm_num, by norm_num [moranFixation]⟩

-- A doubling and a halving of the fitness are both felt less on the ℓ-graph.
example {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ n = 4) :
    fixationProb (lGraph n) (fun _ => 2) (fun _ => 1) -
        fixationProb (lGraph n) (fun _ => 1 / 2) (fun _ => 1) <
      fixationProb (⊤ : SimpleGraph (Fin (2 * n + 2))) (fun _ => 2) (fun _ => 1) -
        fixationProb (⊤ : SimpleGraph (Fin (2 * n + 2))) (fun _ => 1 / 2) (fun _ => 1) :=
  sub_lt_sub ((lGraph_suppressor_completeGraph hn two_pos).2.1 one_lt_two)
    ((lGraph_suppressor_completeGraph hn (by norm_num)).2.2.1 (by norm_num))

end DomainsTest.Biology.Ecology.LGraphSuppressor.CompleteGraph
