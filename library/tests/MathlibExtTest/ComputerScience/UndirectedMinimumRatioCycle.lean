/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.UndirectedMinimumRatioCycle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for undirected minimum-ratio cycles

A loop, parallel edges with signed cancellation, a triangle with unequal positive lengths,
and a nonempty forest exercise the theorem, normalization, and approximation at `κ = 1 / 2`.

Sources: Li Chen et al., *Maximum Flow and Minimum-Cost Flow in Almost-Linear Time*, FOCS
(2022), arXiv:2203.00671; Jan van den Brand et al., *A Deterministic Almost-Linear Time
Algorithm for Minimum-Cost Flow*, FOCS (2023), arXiv:2309.16629.
-/

@[expose] public section

namespace MathlibExtTest.ComputerScience.UndirectedMinimumRatioCycle

open EndpointMapMultigraph Matrix

example : ∃ Δ : Fin 1 → ℝ,
    IsMinimumRatioCycle (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 0)
      (fun _ => 3) (fun _ => 2) Δ ∧ circulationLength (fun _ => 2) Δ = 1 ∧
      circulationRatio (fun _ => 3) (fun _ => 2) Δ ≤ 0 := by
  have hf : IsNonzeroCirculation (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 0)
      (fun _ => (1 : ℝ)) := by
    constructor
    · ext v
      simp [mulVec, dotProduct, orientedIncidence_apply]
    · intro h
      have he := congrFun h 0
      norm_num at he
  obtain ⟨hb, -, -, -, -, -, hm⟩ := undirected_minimum_ratio_cycle
    (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 0) (fun _ => 3) (fun _ => 2) (by norm_num)
  obtain ⟨Δ, hΔ, hl, hr, -⟩ := hm (hb.mp ⟨_, hf⟩)
  exact ⟨Δ, hΔ, hl, hr⟩

example : IsNonzeroCirculation (fun _ : Fin 2 => (0 : Fin 2)) (fun _ => 1)
    (![1, -1] : Fin 2 → ℝ) ∧
    circulationLength (![2, 3] : Fin 2 → ℝ) ![1, -1] = 5 ∧
    circulationRatio (![5, 1] : Fin 2 → ℝ) ![2, 3] ![1, -1] = 4 / 5 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · ext v
    fin_cases v <;> norm_num [mulVec, dotProduct, orientedIncidence_apply, Fin.sum_univ_two]
  · intro h
    have he := congrFun h 0
    norm_num at he
  · norm_num [circulationLength, Fin.sum_univ_two]
  · norm_num [circulationRatio, circulationLength, Fin.sum_univ_two]

example :
    IsNonzeroCirculation (fun _ : Fin 2 => (0 : Fin 2)) (fun _ => 1)
      (-(![1, -1] : Fin 2 → ℝ)) ∧
    circulationRatio (![5, 1] : Fin 2 → ℝ) ![2, 3] (-(![1, -1] : Fin 2 → ℝ)) = -4 / 5 := by
  have hf : IsNonzeroCirculation (fun _ : Fin 2 => (0 : Fin 2)) (fun _ => 1)
      (![1, -1] : Fin 2 → ℝ) := by
    constructor
    · ext v
      fin_cases v <;> norm_num [mulVec, dotProduct, orientedIncidence_apply, Fin.sum_univ_two]
    · intro h
      have he := congrFun h 0
      norm_num at he
  have hn := (undirected_minimum_ratio_cycle (fun _ : Fin 2 => (0 : Fin 2)) (fun _ => 1)
    ![5, 1] ![2, 3] (by intro e; fin_cases e <;> norm_num)).2.2.1 _ hf
  refine ⟨hn.1, ?_⟩
  rw [hn.2]
  norm_num [circulationRatio, circulationLength, Fin.sum_univ_two]

private def triangle₁ : Fin 3 → Fin 3 := ![0, 1, 2]
private def triangle₂ : Fin 3 → Fin 3 := ![1, 2, 0]

private theorem triangle_flow : IsNonzeroCirculation triangle₁ triangle₂
    (fun _ : Fin 3 => (1 : ℝ)) := by
  constructor
  · ext v
    fin_cases v <;> simp only [mulVec, dotProduct, Fin.sum_univ_succ] <;>
      norm_num [orientedIncidence_apply, triangle₁, triangle₂]
  · intro h
    have he := congrFun h 0
    norm_num at he

example : IsNonzeroCirculation triangle₁ triangle₂
    ((1 / 6 : ℝ) • (fun _ : Fin 3 => (1 : ℝ))) ∧
    circulationLength (![1, 2, 3] : Fin 3 → ℝ)
      ((1 / 6 : ℝ) • (fun _ : Fin 3 => (1 : ℝ))) = 1 ∧
    circulationRatio (![4, -1, 2] : Fin 3 → ℝ) ![1, 2, 3]
      ((1 / 6 : ℝ) • (fun _ : Fin 3 => (1 : ℝ))) = 5 / 6 := by
  have hs := (undirected_minimum_ratio_cycle triangle₁ triangle₂ ![4, -1, 2] ![1, 2, 3]
    (by intro e; fin_cases e <;> norm_num)).2.2.2.1 _ (1 / 6) triangle_flow (by norm_num)
  refine ⟨hs.1, ?_, ?_⟩
  · norm_num [circulationLength, Fin.sum_univ_succ]
  · rw [hs.2]
    norm_num [circulationRatio, circulationLength, Fin.sum_univ_succ]

example : IsCompact {Δ : Fin 3 → ℝ | orientedIncidence triangle₁ triangle₂ *ᵥ Δ = 0 ∧
    circulationLength (![1, 2, 3] : Fin 3 → ℝ) Δ = 1} :=
  (undirected_minimum_ratio_cycle triangle₁ triangle₂ ![4, -1, 2] ![1, 2, 3]
    (by intro e; fin_cases e <;> norm_num)).2.2.2.2.1

example : ∃ Δstar : Fin 3 → ℝ,
    IsMinimumRatioCycle triangle₁ triangle₂ ![4, -1, 2] ![1, 2, 3] Δstar ∧
    IsApproximateMinimumRatioCycle triangle₁ triangle₂ ![4, -1, 2] ![1, 2, 3] (1 / 2) Δstar := by
  obtain ⟨hb, -, -, -, -, -, hm⟩ := undirected_minimum_ratio_cycle
    triangle₁ triangle₂ ![4, -1, 2] ![1, 2, 3] (by intro e; fin_cases e <;> norm_num)
  obtain ⟨Δstar, hΔ, -, hr, ha⟩ := hm (hb.mp ⟨_, triangle_flow⟩)
  refine ⟨Δstar, hΔ, (ha (1 / 2) Δstar (by norm_num) (by norm_num)).mpr ⟨hΔ.1, ?_⟩⟩
  linarith

example :
    (∀ Δ : Fin 1 → ℝ, orientedIncidence (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) *ᵥ Δ = 0 →
      Δ = 0 ∧ circulationLength (fun _ => 2) Δ = 0) ∧
    ¬ ∃ Δ : Fin 1 → ℝ, IsMinimumRatioCycle (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1)
      (fun _ => 3) (fun _ => 2) Δ := by
  have hz (Δ : Fin 1 → ℝ)
      (h : orientedIncidence (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) *ᵥ Δ = 0) : Δ = 0 := by
    have he := congrFun h 0
    simp [mulVec, dotProduct, orientedIncidence_apply] at he
    ext e
    fin_cases e
    exact he
  obtain ⟨hb, -, -, -, -, hf, -⟩ := undirected_minimum_ratio_cycle
    (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) (fun _ => 3) (fun _ => 2) (by norm_num)
  apply hf
  intro hc
  obtain ⟨Δ, hΔ⟩ := hb.mpr hc
  exact hΔ.2 (hz Δ hΔ.1)

example : 0 < circulationLength (![1, 2, 3] : Fin 3 → ℝ) ![0, 2, 0] := by
  apply (undirected_minimum_ratio_cycle triangle₁ triangle₂ ![4, -1, 2] ![1, 2, 3]
    (by intro e; fin_cases e <;> norm_num)).2.1
  intro h
  have he := congrFun h 1
  norm_num at he

example : ¬ IsApproximateMinimumRatioCycle triangle₁ triangle₂ ![4, -1, 2] ![1, 2, 3]
    (1 / 2) (fun _ : Fin 3 => (1 : ℝ)) := by
  obtain ⟨hb, -, -, -, -, -, hm⟩ := undirected_minimum_ratio_cycle
    triangle₁ triangle₂ ![4, -1, 2] ![1, 2, 3] (by intro e; fin_cases e <;> norm_num)
  obtain ⟨Δstar, -, -, hr, ha⟩ := hm (hb.mp ⟨_, triangle_flow⟩)
  rw [ha (1 / 2) _ (by norm_num) (by norm_num)]
  rintro ⟨-, hbound⟩
  have hratio : circulationRatio (![4, -1, 2] : Fin 3 → ℝ) ![1, 2, 3]
      (fun _ : Fin 3 => (1 : ℝ)) = 5 / 6 := by
    norm_num [circulationRatio, circulationLength, Fin.sum_univ_succ]
  rw [hratio] at hbound
  linarith

end MathlibExtTest.ComputerScience.UndirectedMinimumRatioCycle
