/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LorentzianMConvexSymmetricExchange
import Mathlib.Tactic.FinCases

/-!
# Tests for `LorentzianMConvexSymmetricExchange`

Exercise `isMConvex_symmetric_exchange` on the empty M-convex set, the 2-variable degree-`2`
simplex, a 3-variable uniform-base zero-one M-convex set, and a chained double exchange in the
3-variable degree-`3` simplex.
-/

namespace MathlibExtTest.Combinatorics.LorentzianMConvexSymmetricExchange

open Finsupp
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

-- 1. Empty set edge case.
example :
    IsMConvex (∅ : Set (Fin 2 →₀ ℕ)) ∧
      ∀ α ∈ (∅ : Set (Fin 2 →₀ ℕ)), ∀ β ∈ (∅ : Set (Fin 2 →₀ ℕ)),
        ∀ i, β i < α i →
        ∃ j, α j < β j ∧ α - single i 1 + single j 1 ∈ (∅ : Set (Fin 2 →₀ ℕ)) ∧
          β - single j 1 + single i 1 ∈ (∅ : Set (Fin 2 →₀ ℕ)) := by
  have h0 : IsMConvex (∅ : Set (Fin 2 →₀ ℕ)) := fun _ h => False.elim h
  exact ⟨h0, fun _ hα _ hβ _ hi => isMConvex_symmetric_exchange h0 hα hβ hi⟩

-- Helper: any constant-sum simplex `{m : Fin n →₀ ℕ | ∑ k, m k = d}` is M-convex.
private theorem isMConvex_simplex (n d : ℕ) :
    IsMConvex {m : Fin n →₀ ℕ | ∑ k, m k = d} := by
  intro α hα β hβ i hi
  simp only [Set.mem_ofPred_eq] at hα hβ
  have hlt : ∃ j : Fin n, α j < β j := by
    by_contra h
    push Not at h
    have hsum : ∑ k, β k < ∑ k, α k :=
      Finset.sum_lt_sum (fun k _ => h k) ⟨i, Finset.mem_univ _, hi⟩
    omega
  obtain ⟨j, hj⟩ := hlt
  refine ⟨j, hj, ?_⟩
  simp only [Set.mem_ofPred_eq]
  have hij : i ≠ j := by rintro rfl; exact absurd hj (not_lt.mpr hi.le)
  have hsub : ∑ k, (α - single i 1 + single j 1 : Fin n →₀ ℕ) k = ∑ k, α k := by
    have h1 : ∀ k, (α - single i 1 + single j 1 : Fin n →₀ ℕ) k =
        if k = i then α k - 1 else if k = j then α k + 1 else α k := by
      intro k
      simp only [coe_add, coe_tsub, Pi.add_apply, Pi.sub_apply, single_apply]
      split_ifs with hki hkj hkj <;> subst_vars <;> omega
    calc ∑ k, (α - single i 1 + single j 1 : Fin n →₀ ℕ) k
        = ∑ k, (if k = i then α k - 1 else if k = j then α k + 1 else α k) :=
            Finset.sum_congr rfl fun k _ => h1 k
      _ = (α i - 1) + (α j + 1) +
            ∑ k ∈ (Finset.univ.erase i).erase j, α k := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hjmem : j ∈ Finset.univ.erase i :=
              Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hjmem]
            simp only [ite_true, hij.symm, ite_false]
            have hcongr : ∑ k ∈ (Finset.univ.erase i).erase j,
                (if k = i then α k - 1 else if k = j then α k + 1 else α k) =
                ∑ k ∈ (Finset.univ.erase i).erase j, α k := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Finset.mem_erase] at hk
              obtain ⟨hkj, hki⟩ := hk
              rw [Finset.mem_erase] at hki
              simp [hki.1, hkj]
            rw [hcongr]
            ring
      _ = α i + α j + ∑ k ∈ (Finset.univ.erase i).erase j, α k := by omega
      _ = ∑ k, α k := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hjmem : j ∈ Finset.univ.erase i :=
              Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hjmem]
            ring
  omega

-- 2. 2-variable degree-2 simplex `{2 e₀, e₀ + e₁, 2 e₁}`: exchanging `2 e₀` and `2 e₁`
-- at `i = 0` uniquely yields `j = 1` and places both reversed steps at `e₀ + e₁`.
example :
    let J : Set (Fin 2 →₀ ℕ) := {m | ∑ k, m k = 2}
    single (0 : Fin 2) 2 - single 0 1 + single 1 1 ∈ J ∧
      single (1 : Fin 2) 2 - single 1 1 + single 0 1 ∈ J := by
  let J : Set (Fin 2 →₀ ℕ) := {m | ∑ k, m k = 2}
  have hJ : IsMConvex J := isMConvex_simplex 2 2
  have hα : single (0 : Fin 2) 2 ∈ J := by simp [J]
  have hβ : single (1 : Fin 2) 2 ∈ J := by simp [J]
  obtain ⟨j, hj, hα', hβ'⟩ := isMConvex_symmetric_exchange hJ hα hβ (i := 0) (by simp)
  have hj1 : j = 1 := by
    fin_cases j
    · simp at hj
    · rfl
  subst hj1
  exact ⟨hα', hβ'⟩

-- 3. 3-variable zero-one M-convex set `{e₀ + e₁, e₀ + e₂, e₁ + e₂}` (bases of
-- `U_{2,3}`): exchanging `e₀ + e₁` and `e₀ + e₂` at `i = 1` uniquely yields `j = 2`.
example :
    let J : Set (Fin 3 →₀ ℕ) := {m | (∀ k, m k ≤ 1) ∧ ∑ k, m k = 2}
    IsMConvex J ∧
      ∃ j : Fin 3, j = 2 ∧
        (single 0 1 + single 1 1) - single 1 1 + single j 1 ∈ J ∧
        (single 0 1 + single 2 1) - single j 1 + single 1 1 ∈ J := by
  let J : Set (Fin 3 →₀ ℕ) := {m | (∀ k, m k ≤ 1) ∧ ∑ k, m k = 2}
  have hJ : IsMConvex J := by
    intro α hα β hβ i hi
    obtain ⟨j, hj, hstep⟩ := isMConvex_simplex 3 2 α hα.2 β hβ.2 i hi
    refine ⟨j, hj, fun k => ?_, hstep⟩
    have hαk := hα.1 k
    have hβk := hβ.1 k
    simp only [coe_add, coe_tsub, Pi.add_apply, Pi.sub_apply, single_apply]
    split_ifs with h1 h2 h2 <;> subst_vars <;> omega
  have hα : single (0 : Fin 3) 1 + single 1 1 ∈ J := by
    refine ⟨fun k => ?_, by simp [Fin.sum_univ_three]⟩
    fin_cases k <;> simp
  have hβ : single (0 : Fin 3) 1 + single 2 1 ∈ J := by
    refine ⟨fun k => ?_, by simp [Fin.sum_univ_three]⟩
    fin_cases k <;> simp
  obtain ⟨j, hj, hα', hβ'⟩ := isMConvex_symmetric_exchange hJ hα hβ (i := 1) (by simp)
  have hj2 : j = 2 := by
    fin_cases j <;> simp at hj ⊢
  exact ⟨hJ, j, hj2, hα', hβ'⟩

-- 4. Chained double exchange in the 3-variable degree-3 simplex: starting from `3 e₀` and
-- `e₁ + 2 e₂`, two consecutive symmetric exchanges preserve membership of both partners.
example :
    let J : Set (Fin 3 →₀ ℕ) := {m | ∑ k, m k = 3}
    ∃ (j₁ : Fin 3) (α₁ β₁ : Fin 3 →₀ ℕ),
      α₁ = single 0 3 - single 0 1 + single j₁ 1 ∧
      β₁ = (single 1 1 + single 2 2) - single j₁ 1 + single 0 1 ∧
      α₁ ∈ J ∧ β₁ ∈ J ∧
      β₁ 0 < α₁ 0 ∧
      ∃ j₂ : Fin 3, α₁ j₂ < β₁ j₂ ∧
        α₁ - single 0 1 + single j₂ 1 ∈ J ∧
        β₁ - single j₂ 1 + single 0 1 ∈ J := by
  let J : Set (Fin 3 →₀ ℕ) := {m | ∑ k, m k = 3}
  have hJ : IsMConvex J := isMConvex_simplex 3 3
  have hα : single (0 : Fin 3) 3 ∈ J := by simp [J]
  have hβ : single (1 : Fin 3) 1 + single 2 2 ∈ J := by
    simp [J, Fin.sum_univ_three]
  obtain ⟨j₁, hj₁, hα₁, hβ₁⟩ :=
    isMConvex_symmetric_exchange hJ hα hβ (i := 0) (by simp)
  have hj₁0 : j₁ ≠ 0 := by
    rintro rfl
    simp at hj₁
  let α₁ : Fin 3 →₀ ℕ := single 0 3 - single 0 1 + single j₁ 1
  let β₁ : Fin 3 →₀ ℕ := (single 1 1 + single 2 2) - single j₁ 1 + single 0 1
  have h0 : β₁ 0 < α₁ 0 := by
    simp [α₁, β₁, hj₁0.symm]
  obtain ⟨j₂, hj₂, hα₂, hβ₂⟩ := isMConvex_symmetric_exchange hJ hα₁ hβ₁ h0
  exact ⟨j₁, α₁, β₁, rfl, rfl, hα₁, hβ₁, h0, j₂, hj₂, hα₂, hβ₂⟩

end MathlibExtTest.Combinatorics.LorentzianMConvexSymmetricExchange
