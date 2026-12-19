/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.RachfordRiceMonotonicity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Tests for Rachford–Rice monotonicity

These applications of `Domains.Chemistry.rachford_rice_monotonicity` check strict
decrease on `[0, 1]`, negative derivatives, an interior root and its uniqueness, each endpoint
root, and absence of an interior root for positive two-component feeds with a nonunit
equilibrium ratio. The degenerate case includes a zero-feed component with a nonunit ratio
and covers every real argument.

## Reference

M. Adewumi, *Phase Relations in Reservoir Engineering*, LibreTexts, §13.2,
[Objective Function and Newton–Raphson Procedure](https://eng.libretexts.org/Bookshelves/Chemical_Engineering/Phase_Relations_in_Reservoir_Engineering_(Adewumi)/13%3A_Elementary_Vapor-Liquid_Equilibrium_II/13.02%3A_Objective_Function_and_Newton-Raphson_Procedure).
-/

open scoped BigOperators
open Set
open Domains.Chemistry

namespace DomainsTest.Chemistry.RachfordRiceMonotonicity

example :
    let K : Bool → ℝ := fun i => if i then 2 else 1 / 2
    let g : ℝ → ℝ := fun β => ∑ i : Bool,
      (1 / 2 : ℝ) * (K i - 1) / (1 + β * (K i - 1))
    StrictAntiOn g (Icc (0 : ℝ) 1) ∧
    (∀ β ∈ Icc (0 : ℝ) 1, deriv g β < 0) ∧
    (∃ β ∈ Ioo (0 : ℝ) 1, g β = 0) ∧
    (∀ β ∈ Icc (0 : ℝ) 1, g β = 0 → β = 1 / 2) := by
  intro K g
  have h := rachford_rice_monotonicity (fun _ : Bool => (1 / 2 : ℝ)) K
    (by intro i; norm_num) (by norm_num [Fintype.sum_bool])
    (by intro i; cases i <;> norm_num [K])
  have hn := h.2.2.2.1 ⟨true, by norm_num, by norm_num [K]⟩
  refine ⟨hn.1, ?_, ?_, ?_⟩
  · intro β hβ
    rw [(h.2.2.1 β hβ).deriv]
    exact hn.2.1 β hβ
  · apply hn.2.2.2.1.mpr
    norm_num [Fintype.sum_bool, K]
  · intro β hβ hzero
    exact hn.2.2.2.2 β hβ (1 / 2) (by constructor <;> norm_num) hzero
      (by norm_num [g, Fintype.sum_bool, K])

example :
    let z : Bool → ℝ := fun i => if i then 1 / 3 else 2 / 3
    let K : Bool → ℝ := fun i => if i then 2 else 1 / 2
    let g : ℝ → ℝ := fun β => ∑ i, z i * (K i - 1) / (1 + β * (K i - 1))
    g 0 = 0 ∧ g 1 < 0 ∧ ¬ ∃ β ∈ Ioo (0 : ℝ) 1, g β = 0 := by
  intro z K g
  have h := rachford_rice_monotonicity z K
    (by intro i; cases i <;> norm_num [z]) (by norm_num [Fintype.sum_bool, z])
    (by intro i; cases i <;> norm_num [K])
  have hn := h.2.2.2.1 ⟨true, by norm_num [z], by norm_num [K]⟩
  have hzero : g 0 = 0 := h.2.2.2.2.1.mpr (by norm_num [Fintype.sum_bool, z, K])
  refine ⟨hzero, ?_, ?_⟩
  · have hg₁ : g 1 = 1 - ∑ i, z i / K i := h.2.1
    rw [hg₁]
    norm_num [Fintype.sum_bool, z, K]
  · intro hex
    have hsign := hn.2.2.1.mp hex
    change 0 < g 0 ∧ g 1 < 0 at hsign
    exact (ne_of_gt hsign.1) hzero

example :
    let z : Bool → ℝ := fun i => if i then 2 / 3 else 1 / 3
    let K : Bool → ℝ := fun i => if i then 2 else 1 / 2
    let g : ℝ → ℝ := fun β => ∑ i, z i * (K i - 1) / (1 + β * (K i - 1))
    0 < g 0 ∧ g 1 = 0 ∧ ¬ ∃ β ∈ Ioo (0 : ℝ) 1, g β = 0 := by
  intro z K g
  have h := rachford_rice_monotonicity z K
    (by intro i; cases i <;> norm_num [z]) (by norm_num [Fintype.sum_bool, z])
    (by intro i; cases i <;> norm_num [K])
  have hn := h.2.2.2.1 ⟨true, by norm_num [z], by norm_num [K]⟩
  have hzero : g 1 = 0 := h.2.2.2.2.2.1.mpr (by norm_num [Fintype.sum_bool, z, K])
  refine ⟨?_, hzero, ?_⟩
  · have hg₀ : g 0 = (∑ i, z i * K i) - 1 := h.1
    rw [hg₀]
    norm_num [Fintype.sum_bool, z, K]
  · intro hex
    have hsign := hn.2.2.1.mp hex
    change 0 < g 0 ∧ g 1 < 0 at hsign
    exact (ne_of_lt hsign.2) hzero

example :
    let K : Bool → ℝ := fun i => if i then 2 else 3
    let g : ℝ → ℝ := fun β => ∑ i : Bool,
      (1 / 2 : ℝ) * (K i - 1) / (1 + β * (K i - 1))
    0 < g 0 ∧ 0 < g 1 ∧ ¬ ∃ β ∈ Ioo (0 : ℝ) 1, g β = 0 := by
  intro K g
  have h := rachford_rice_monotonicity (fun _ : Bool => (1 / 2 : ℝ)) K
    (by intro i; norm_num) (by norm_num [Fintype.sum_bool])
    (by intro i; cases i <;> norm_num [K])
  have hn := h.2.2.2.1 ⟨true, by norm_num, by norm_num [K]⟩
  refine ⟨?_, ?_, ?_⟩
  · have hg₀ : g 0 = (∑ i : Bool, (1 / 2 : ℝ) * K i) - 1 := h.1
    rw [hg₀]
    norm_num [Fintype.sum_bool, K]
  · have hg₁ : g 1 = 1 - ∑ i : Bool, (1 / 2 : ℝ) / K i := h.2.1
    rw [hg₁]
    norm_num [Fintype.sum_bool, K]
  · rw [hn.2.2.2.1]
    norm_num [Fintype.sum_bool, K]

example :
    let z : Fin 3 → ℝ := fun i => if i = 2 then 0 else 1 / 2
    let K : Fin 3 → ℝ := fun i => if i = 2 then 2 else 1
    ∀ β : ℝ, (∑ i, z i * (K i - 1) / (1 + β * (K i - 1))) = 0 := by
  intro z K
  have h := rachford_rice_monotonicity z K
    (by intro i; simp only [z]; split <;> norm_num)
    (by norm_num [Fin.sum_univ_succ, z])
    (by intro i; simp only [K]; split <;> norm_num)
  apply h.2.2.2.2.2.2
  intro i hi
  by_cases heq : i = 2
  · simp [z, heq] at hi
  · simp [K, heq]

end DomainsTest.Chemistry.RachfordRiceMonotonicity
