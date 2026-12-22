/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.CobbDouglasDemandUnique
public import DomainsTest.Economics.Producer.CobbDouglasCost

@[expose] public section

/-! Tests for `Domains.Economics.CobbDouglasDemandUnique`: the uniqueness theorem on a concrete
non-degenerate instance, plus two corollaries concerning the output hypothesis `hout` and the
optimal-cost hypothesis `hopt`. -/

namespace DomainsTest.Economics.CobbDouglasDemandUnique

open _root_.MathlibExt.Economics.Producer
open _root_.Domains.Economics.CobbDouglasDemandUnique
open _root_.MathlibExtTest.Economics.Producer.CobbDouglasCost

/-- Test: every bundle producing `q = 2` at cost `8` equals `![4, 1]`, via
`Domains.Economics.CobbDouglasDemandUnique.cobbDouglasDemand_unique` and
`MathlibExtTest.Economics.Producer.CobbDouglasCost.test_demand`. -/
theorem test_unique_eq_four_one (x : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i)
    (hout : (2:ℝ) ≤ cobbDouglas 1 ![1/2, 1/2] x)
    (hopt : ((![1, 4] : Fin 2 → ℝ) ⬝ᵥ x)
      = cobbDouglasCost 1 ![1/2, 1/2] ![1, 4] 2) :
    x = ![4, 1] := by
  have ha : ∀ i : Fin 2, 0 < (((![1/2, 1/2] : Fin 2 → ℝ)) i) := by
    intro i
    fin_cases i <;> simp
  have hw : ∀ i : Fin 2, 0 < (((![1, 4] : Fin 2 → ℝ)) i) := by
    intro i
    fin_cases i <;> simp
  have hsum : (∑ i, (((![1/2, 1/2] : Fin 2 → ℝ)) i)) = 1 := by
    rw [Fin.sum_univ_two]
    simp
    norm_num
  have h := cobbDouglasDemand_unique (ι := Fin 2) (A := 1)
    (a := ![1/2, 1/2]) (w := ![1, 4]) (x := x) (q := 2)
    (by norm_num) ha hsum hw (by norm_num) hx hout hopt
  rw [test_demand] at h
  exact h

/-- Test: the off-demand bundle `![8, 1/2]` produces `q = 2` but differs from the demand bundle,
so by `Domains.Economics.CobbDouglasDemandUnique.cobbDouglasDemand_unique` its cost is
not `8` (the optimal-cost hypothesis is sharp). -/
theorem test_off_demand_cost_ne_eight :
    ((![1, 4] : Fin 2 → ℝ) ⬝ᵥ ![8, 1/2]) ≠ 8 := by
  intro hcon
  have ha : ∀ i : Fin 2, 0 < (((![1/2, 1/2] : Fin 2 → ℝ)) i) := by
    intro i
    fin_cases i <;> simp
  have hw : ∀ i : Fin 2, 0 < (((![1, 4] : Fin 2 → ℝ)) i) := by
    intro i
    fin_cases i <;> simp
  have hsum : (∑ i, (((![1/2, 1/2] : Fin 2 → ℝ)) i)) = 1 := by
    rw [Fin.sum_univ_two]
    simp
    norm_num
  have hx : ∀ i : Fin 2, 0 ≤ (((![8, 1/2] : Fin 2 → ℝ)) i) := by
    intro i
    fin_cases i <;> simp
  have hout : (2:ℝ) ≤ cobbDouglas 1 ![1/2, 1/2] ![8, 1/2] :=
    le_of_eq test_production_alt.symm
  have hopt : ((![1, 4] : Fin 2 → ℝ) ⬝ᵥ ![8, 1/2])
      = cobbDouglasCost 1 ![1/2, 1/2] ![1, 4] 2 := by
    rw [hcon, test_cost]
  have h := cobbDouglasDemand_unique (ι := Fin 2) (A := 1)
    (a := ![1/2, 1/2]) (w := ![1, 4]) (x := ![8, 1/2]) (q := 2)
    (by norm_num) ha hsum hw (by norm_num) hx hout hopt
  rw [test_demand] at h
  have h0 : ((![8, 1/2] : Fin 2 → ℝ) 0) = ((![4, 1] : Fin 2 → ℝ) 0) := by rw [h]
  simp at h0

/-- Test: the bundle `![0, 2]` costs `8` but differs from the demand bundle, so by
`Domains.Economics.CobbDouglasDemandUnique.cobbDouglasDemand_unique` it cannot produce
`q = 2` (the output hypothesis is sharp). -/
theorem test_zero_input_cannot_produce_two :
    ¬ (2:ℝ) ≤ cobbDouglas 1 (![1/2, 1/2] : Fin 2 → ℝ) ![0, 2] := by
  intro hout
  have ha : ∀ i : Fin 2, 0 < (((![1/2, 1/2] : Fin 2 → ℝ)) i) := by
    intro i
    fin_cases i <;> simp
  have hw : ∀ i : Fin 2, 0 < (((![1, 4] : Fin 2 → ℝ)) i) := by
    intro i
    fin_cases i <;> simp
  have hsum : (∑ i, (((![1/2, 1/2] : Fin 2 → ℝ)) i)) = 1 := by
    rw [Fin.sum_univ_two]
    simp
    norm_num
  have hx : ∀ i : Fin 2, 0 ≤ (((![0, 2] : Fin 2 → ℝ)) i) := by
    intro i
    fin_cases i <;> simp
  have hdot : ((![1, 4] : Fin 2 → ℝ) ⬝ᵥ ![0, 2]) = 8 := by
    simp only [dotProduct, Fin.sum_univ_two]
    simp
    norm_num
  have hopt : ((![1, 4] : Fin 2 → ℝ) ⬝ᵥ ![0, 2])
      = cobbDouglasCost 1 ![1/2, 1/2] ![1, 4] 2 := by
    rw [hdot, test_cost]
  have h := cobbDouglasDemand_unique (ι := Fin 2) (A := 1)
    (a := ![1/2, 1/2]) (w := ![1, 4]) (x := ![0, 2]) (q := 2)
    (by norm_num) ha hsum hw (by norm_num) hx hout hopt
  rw [test_demand] at h
  have h0 : ((![0, 2] : Fin 2 → ℝ) 0) = ((![4, 1] : Fin 2 → ℝ) 0) := by rw [h]
  simp at h0

end DomainsTest.Economics.CobbDouglasDemandUnique
