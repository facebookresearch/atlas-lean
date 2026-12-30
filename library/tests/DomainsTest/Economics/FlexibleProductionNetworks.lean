/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.FlexibleProductionNetworks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for flexible production networks

For two firms with fixed labor costs of 3/4 each, no maximizing set contains both firms.
The GDP comparison uses the old set at the new productivity and the initial efficient
allocation's consumption on both sides.

At a fixed cost of exactly one, a single firm can still operate with zero variable labor.
With zero taste weight, both operating decisions attain zero consumption. An arbitrary
choice between them, including one which switches with productivity, yields continuous GDP.
-/

open WantedExt.Economics.ProductionNetworkWithEntryWanted
open Domains.Economics.ProductionNetwork

example (choose : {z : Fin 2 → ℝ // ∀ j, 0 < z j} → Finset (Fin 2)) :
    let Ω := fun i j : Fin 2 => if i = j then (1 : ℝ) else 0
    let E := fun z : {z : Fin 2 → ℝ // ∀ j, 0 < z j} =>
      productionNetworkWithEntry 2 (fun _ => 1) (by simp) 2 (by norm_num)
        (fun _ => 3 / 4) (by norm_num) Ω
        (by intro i j; by_cases h : i = j <;> simp [Ω, h])
        (by intro j; simp only [Ω, Fintype.sum_ite_eq', zero_lt_one])
        (fun _ => 2) (by norm_num) (fun _ => 1 / 2) (by norm_num) 1 zero_lt_one z.val z.property
    let active := fun (s : Finset (Fin 2)) (j : Fin 2) => if j ∈ s then (1 : ℝ) else 0
    let C := fun s z => sSup (insert (-1 : ℝ) {r : ℝ | ∃ c x l,
      (E z).1.Feasible c x l (active s) ∧ (E z).1.consumption c = r})
    (∀ z s, C s z ≤ C (choose z) z) →
      (∀ z, ¬ (0 ∈ choose z ∧ 1 ∈ choose z)) ∧
      (∀ z w s c x l d y k, (E z).1.IsEfficient c x l (active s) →
        (E w).1.Feasible d y k (active (choose z)) →
        (∀ d' y' k', (E w).1.Feasible d' y' k' (active (choose z)) →
          (E w).1.consumption d' ≤ (E w).1.consumption d) →
        (E w).1.consumption d - (E z).1.consumption c ≤
          C (choose w) w - (E z).1.consumption c) := by
  intro Ω E active C hmax
  have result := flexible_gdp_change_and_continuity (n := 2)
    (fun _ => 1) (by simp) 2 (by norm_num) (fun _ => 3 / 4) (by norm_num) Ω
    (by intro i j; by_cases h : i = j <;> simp [Ω, h])
    (by intro j; simp only [Ω, Fintype.sum_ite_eq', zero_lt_one])
    (fun _ => 2) (by norm_num) (fun _ => 1 / 2) (by norm_num) 1 zero_lt_one choose hmax
  constructor
  · rintro z ⟨h₀, h₁⟩
    obtain ⟨c, x, l, h⟩ := result.2.2.1 z z
    change (E z).1.Feasible c x l (active (choose z)) at h
    rw [(E z).2.2.2.2.1] at h
    have budget := h.2.2.2.2.2
    simp only [Fin.sum_univ_two, active, ite_eq_left h₀, ite_eq_left h₁, one_mul] at budget
    linarith [h.2.2.1 0, h.2.2.1 1]
  · intro z w s c x l d y k he hd hb
    have h : C (choose z) z = (E z).1.consumption c := result.2.2.2.1 z s c x l he
    have h' : C (choose z) w = (E w).1.consumption d :=
      result.2.2.2.2 w (choose z) d y k hd hb
    rw [← h, ← h']
    exact result.1 z w

example (choose : {z : Fin 1 → ℝ // ∀ j, 0 < z j} → Finset (Fin 1)) :
    let E := fun z : {z : Fin 1 → ℝ // ∀ j, 0 < z j} =>
      productionNetworkWithEntry 1 (fun _ => 0) (by simp) 2 (by norm_num)
        (fun _ => 1) (by simp) (fun _ _ => 1) (by simp)
        (by intro _; rw [Fin.sum_univ_one]; exact zero_lt_one)
        (fun _ => 2) (by norm_num) (fun _ => 1 / 2) (by norm_num) 1 zero_lt_one z.val z.property
    let active := fun (s : Finset (Fin 1)) (j : Fin 1) => if j ∈ s then (1 : ℝ) else 0
    let C := fun s z => sSup (insert (-1 : ℝ) {r : ℝ | ∃ c x l,
      (E z).1.Feasible c x l (active s) ∧ (E z).1.consumption c = r})
    Continuous (fun z => C (choose z) z) := by
  intro E active C
  have hzero (s) (z) : C s z = 0 := by
    have hc (c) : (E z).1.consumption c = 0 := by
      rw [(E z).2.1]
      simp only [Fin.sum_univ_one, Real.rpow_eq_pow, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0),
        zero_mul, Real.zero_rpow (by norm_num : (2 : ℝ) / (2 - 1) ≠ 0)]
    have hfeas : (E z).1.Feasible 0 0 0 (active s) := by
      rw [(E z).2.2.2.2.1]
      refine ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i ∈ s <;> simp [active, hi]
      · intro i
        rw [(E z).2.2.1]
        simp only [Pi.zero_apply, Fin.sum_univ_one, zero_add, Real.rpow_eq_pow,
          Real.zero_rpow (by norm_num : (1 : ℝ) - 1 / 2 ≠ 0), mul_zero, le_refl]
      · by_cases hs : (0 : Fin 1) ∈ s <;> simp [active, hs]
    apply le_antisymm
    · apply csSup_le (Set.insert_nonempty _ _)
      intro r hr
      rcases Set.mem_insert_iff.mp hr with rfl | ⟨c, x, l, _, rfl⟩
      · exact neg_one_lt_zero.le
      · exact (hc c).le
    · exact Real.sSup_nonneg' ⟨0, Set.mem_insert_of_mem _ ⟨0, 0, 0, hfeas, hc 0⟩, le_rfl⟩
  have hmax (z) (s) : C s z ≤ C (choose z) z :=
    (hzero s z).le.trans (hzero (choose z) z).ge
  have result := flexible_gdp_change_and_continuity (n := 1)
    (fun _ => 0) (by simp) 2 (by norm_num) (fun _ => 1) (by simp)
    (fun _ _ => 1) (by simp) (by intro j; rw [Fin.sum_univ_one]; exact zero_lt_one)
    (fun _ => 2) (by norm_num) (fun _ => 1 / 2) (by norm_num) 1 zero_lt_one choose hmax
  apply result.2.1
  intro s
  change Continuous (C s)
  rw [show C s = fun _ => 0 from funext (hzero s)]
  exact continuous_const
