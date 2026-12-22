/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.TwoGraphMoranBounds

/-! Tests for the Moran process with type-specific connection graphs.
- With residents and mutants both on the clique on three vertices, the generalized isothermal
  theorem gives the Moran fixation probability, for `r = 2` and for `r = 1`.
- With residents on the star on four vertices and mutants on the clique, the fixation probability
  is at most `1 - 1/(r + 4)`, and exchanging the two graphs bounds it by `1 - f(K₄, S₄; 1/r)`.
- On five vertices with `r = 2`, residents on the star and mutants on the clique give a fixation
  probability of at least `1 - 1/5 - 1/6 - 1/8`; on four vertices with `r = 1/2`, residents on the
  clique and mutants on the star give at most `1/16`.
- Residents and mutants on the clique on `n` vertices with `r = 3` have a fixation probability of
  at least `2/3 - 1/10` for all large `n`, and on four vertices an expected absorption time of at
  most `24` from every set of mutants. -/

@[expose] public section

namespace DomainsTest.Biology.Ecology.TwoGraphMoran

open Finset Domains.Biology.Ecology.TwoGraphMoran Domains.Biology.Ecology.TwoGraphMoranBounds
open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation)

private theorem clique_three_col (i : Fin 3) : ∑ j, cliqueWeights 3 j i = 1 := by
  fin_cases i <;> simp [cliqueWeights_apply, Fin.sum_univ_three] <;> norm_num

private theorem clique_three_col_erase (i : Fin 3) :
    ∑ j ∈ univ.erase i, cliqueWeights 3 j i = 1 := by
  rw [← clique_three_col i, ← add_sum_erase _ _ (mem_univ i), cliqueWeights_diag, zero_add]

private theorem clique_three_conditions :
    (∀ i, ∑ j, cliqueWeights 3 j i = 1) ∧ (∀ i, ∑ j, cliqueWeights 3 j i = 1) ∧
      (∀ i, ∑ j ∈ univ.erase i, cliqueWeights 3 j i = 1) ∧
      (∀ i, ∑ j ∈ univ.erase i, cliqueWeights 3 j i = 1) ∧
      ∀ i j, cliqueWeights 3 i j + cliqueWeights 3 j i =
        cliqueWeights 3 i j + cliqueWeights 3 j i :=
  ⟨clique_three_col, clique_three_col, clique_three_col_erase, clique_three_col_erase,
    fun _ _ => rfl⟩

example : fixationProb (cliqueWeights 3) (cliqueWeights 3) 2 = moranFixation 2 3 1 := by
  have h := (generalized_isothermal_theorem (cliqueWeights_mem_rowStochastic (by norm_num))
    (cliqueWeights_mem_rowStochastic (by norm_num)) (cliqueWeights_irreducible (by norm_num))
    (r := 2) (by norm_num) (Or.inl clique_three_conditions)).2
  simpa using h

example : fixationProb (cliqueWeights 3) (cliqueWeights 3) 1 = 1 / 3 := by
  have h := (generalized_isothermal_theorem (cliqueWeights_mem_rowStochastic (by norm_num))
    (cliqueWeights_mem_rowStochastic (by norm_num)) (cliqueWeights_irreducible (by norm_num))
    (r := 1) (by norm_num) (Or.inl clique_three_conditions)).2
  rw [h]
  simp [moranFixation]

example {r : ℝ} (hr : 0 < r) :
    fixationProb (starWeights 4) (cliqueWeights 4) r ≤ 1 - 1 / (r + 4) := by
  have h := (fixationProb_le (starWeights_mem_rowStochastic (n := 4) (by norm_num))
    (cliqueWeights_mem_rowStochastic (n := 4) (by norm_num)) starWeights_diag hr).2
  simpa using h

example {r : ℝ} (hr : 0 < r) :
    fixationProb (starWeights 4) (cliqueWeights 4) r ≤
      1 - fixationProb (cliqueWeights 4) (starWeights 4) r⁻¹ :=
  (fixationFrom_mirror (starWeights_mem_rowStochastic (by norm_num))
    (cliqueWeights_mem_rowStochastic (by norm_num)) (cliqueWeights_irreducible (by norm_num))
    hr).2 (starWeights_irreducible (by norm_num)) (by simp)

example : 1 - 1 / 5 - 1 / 6 - 1 / 8 ≤ fixationProb (starWeights 5) (cliqueWeights 5) 2 := by
  have h := fixationProb_star_clique_ge 5 (by norm_num) (r := 2) (by norm_num) (by
    norm_num [Nat.factorial])
  norm_num at h ⊢
  linarith

example : fixationProb (cliqueWeights 4) (starWeights 4) (1 / 2) ≤ 1 / 16 := by
  have h := fixationProb_clique_star_le 4 (by norm_num) (r := 1 / 2) (by norm_num)
  norm_num [Nat.factorial] at h ⊢
  linarith

example : ∃ N₀ : ℕ, ∀ n ≥ N₀,
    2 / 3 - 1 / 10 ≤ fixationProb (cliqueWeights n) (cliqueWeights n) 3 := by
  obtain ⟨N₀, hN₀⟩ := fixationProb_undirected_clique_ge (c := 1) (r := 3) (by norm_num)
    (ε := 1 / 10) (by norm_num)
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have h := hN₀ n (le_of_max_le_left hn) (cliqueWeights n)
    (cliqueWeights_mem_rowStochastic (le_of_max_le_right hn)) (fun x y => by
      simp only [cliqueWeights_apply, one_mul, eq_comm (a := x)]
      exact le_rfl)
  norm_num at h ⊢
  linarith

example (S : Finset (Fin 4)) : absorptionTime (cliqueWeights 4) (cliqueWeights 4) 3 S ≤ 24 := by
  have h := (absorptionTime_le (n := 4) (by norm_num) (c := 1) (r := 3)
    (cliqueWeights_mem_rowStochastic (by norm_num)) (fun x y => by
      simp only [cliqueWeights_apply, one_mul, eq_comm (a := x)]
      exact le_rfl) (by norm_num) S).2
  norm_num at h
  linarith

end DomainsTest.Biology.Ecology.TwoGraphMoran
