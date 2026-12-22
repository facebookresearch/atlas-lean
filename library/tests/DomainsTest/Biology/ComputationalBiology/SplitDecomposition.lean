/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SplitDecomposition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for the canonical split decomposition

The three-point path has two unequal positive split weights. Its explicit coherent
decomposition tests both the cardinality bound and uniqueness up to permutation.
-/

namespace SplitDecompositionTest

open WantedExt.Biology.ComputationalBiology.SplitDecompositionWanted

private noncomputable def pathDistance : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1, 3], ![1, 0, 2], ![3, 2, 0]]

private noncomputable def pathSplits : Fin 2 → Fin 3 → Fin 3 → ℝ :=
  ![splitMetric {0}, fun x y => 2 * splitMetric {2} x y]

private lemma path_metric : IsMetric pathDistance := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    fin_cases x <;> rfl
  · intro x y
    fin_cases x <;> fin_cases y <;> rfl
  · intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [pathDistance]

private lemma path_splits (i : Fin 2) : IsSplitMetric (pathSplits i) := by
  fin_cases i
  · refine ⟨{0}, 1, ⟨0, by simp⟩, ?_, one_pos, fun x y => ?_⟩
    · intro h
      have : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := h ▸ Finset.mem_univ _
      norm_num at this
    · change splitMetric {0} x y = 1 * splitMetric {0} x y
      rw [one_mul]
  · refine ⟨{2}, 2, ⟨2, by simp⟩, ?_, by norm_num, fun _ _ => rfl⟩
    intro h
    have : (1 : Fin 3) ∈ ({2} : Finset (Fin 3)) := h ▸ Finset.mem_univ _
    norm_num at this

private lemma path_sum (x y : Fin 3) : pathDistance x y = (∑ i, pathSplits i x y) + 0 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [pathDistance, pathSplits, Fin.sum_univ_two, splitMetric]

private lemma path_pairwise (i j : Fin 2) (hij : i ≠ j) (a b : ℝ)
    (h : ∀ x y, a * pathSplits i x y + b * pathSplits j x y = 0) : a = 0 ∧ b = 0 := by
  have h₁ := h 0 1
  have h₂ := h 1 2
  fin_cases i <;> fin_cases j <;> try (exact (hij rfl).elim)
  all_goals
    norm_num [pathSplits, splitMetric] at h₁ h₂
    exact ⟨by linarith, by linarith⟩

private lemma zero_metric {X : Type*} : IsMetric (fun _ _ : X => 0) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => by simp⟩

private lemma zero_prime {X : Type*} [Fintype X] [DecidableEq X] :
    IsSplitPrime (fun _ _ : X => 0) := by
  rintro ⟨s, r, ⟨A, c, ⟨a, ha⟩, hA, hc, hs⟩, hr, _, h⟩
  have hb : ∃ b, b ∉ A := by
    by_contra! hn
    exact hA (Finset.eq_univ_of_forall hn)
  obtain ⟨b, hb⟩ := hb
  have hsab : s a b = c := by rw [hs]; simp [splitMetric, ha, hb]
  have hn := hr.2.2 a b a
  rw [hr.1, hr.2.1 b a] at hn
  have hh := h a b
  rw [hsab] at hh
  linarith

private lemma path_coherent : IsCoherent pathSplits (fun _ _ => 0) := by
  intro f hf
  have hdom (x y : Fin 3) : pathDistance x y ≤ f x + f y := by rw [path_sum]; exact hf x y
  have hnonneg (x : Fin 3) : 0 ≤ f x := by
    have h := hdom x x
    rw [path_metric.1] at h
    linarith
  have h₀₁ : 1 ≤ f 0 + f 1 := hdom 0 1
  have h₀₂ : 3 ≤ f 0 + f 2 := hdom 0 2
  have h₁₂ : 2 ≤ f 1 + f 2 := hdom 1 2
  let u := min (f 0) 1
  let v := min (f 2) 2
  have hu₀ : 0 ≤ u := le_min (hnonneg _) (by norm_num)
  have hu₁ : u ≤ 1 := min_le_right _ _
  have hv₀ : 0 ≤ v := le_min (hnonneg _) (by norm_num)
  have hv₂ : v ≤ 2 := min_le_right _ _
  let g : Fin 2 → Fin 3 → ℝ := ![![u, 1 - u, 1 - u], ![2 - v, 2 - v, v]]
  have hsum (x : Fin 3) : (∑ i, g i x) ≤ f x := by
    fin_cases x <;> rw [Fin.sum_univ_two]
    · change u + (2 - v) ≤ f 0
      dsimp [u, v]
      rw [min_def, min_def]
      split_ifs <;> linarith
    · change (1 - u) + (2 - v) ≤ f 1
      dsimp [u, v]
      rw [min_def, min_def]
      split_ifs <;> linarith [hnonneg 1]
    · change (1 - u) + v ≤ f 2
      dsimp [u, v]
      rw [min_def, min_def]
      split_ifs <;> linarith
  refine ⟨g, fun x => f x - ∑ i, g i x, fun x => by ring, ?_, ?_⟩
  · intro i x y
    fin_cases i <;> fin_cases x <;> fin_cases y <;>
      norm_num [pathSplits, splitMetric, g] <;> linarith only [hu₀, hu₁, hv₀, hv₂]
  · intro x y
    dsimp
    linarith [hsum x, hsum y]

example :
    ∃ (k : ℕ) (ds : Fin k → Fin 3 → Fin 3 → ℝ) (r : Fin 3 → Fin 3 → ℝ),
      IsCanonicalDecomp pathDistance k ds r ∧ k ≤ 3 ∧ k = 2 ∧
      r = (fun _ _ => 0) ∧ ∃ σ : Fin 2 ≃ Fin k, ∀ j, pathSplits j = ds (σ j) := by
  obtain ⟨k, ds, r, hcanonical, hk, hunique⟩ :=
    exists_unique_canonicalDecomp pathDistance path_metric
  obtain ⟨hr, σ, hσ⟩ :=
    hunique 2 pathSplits (fun _ _ => 0) path_splits zero_metric zero_prime path_sum
      path_coherent path_pairwise
  have hk' : k ≤ 3 := by simpa using hk
  have htwo : k = 2 := by simpa using (Fintype.card_congr σ).symm
  exact ⟨k, ds, r, hcanonical, hk', htwo, hr.symm, σ, hσ⟩

example {d : Fin 3 → Fin 3 → ℝ} (hd : IsMetric d) (hp : IsSplitPrime d) :
    IsCanonicalDecomp d 0 Fin.elim0 d ∧
    ∀ (k : ℕ) (ds : Fin k → Fin 3 → Fin 3 → ℝ) (r : Fin 3 → Fin 3 → ℝ),
      IsCanonicalDecomp d k ds r → k = 0 ∧ r = d := by
  have hsum (x y : Fin 3) : d x y = (∑ i : Fin 0, (Fin.elim0 i : Fin 3 → Fin 3 → ℝ) x y) + d x y := by simp
  have hc : IsCoherent (k := 0) Fin.elim0 d := by
    intro f hf
    exact ⟨Fin.elim0, f, by simp, (fun i => i.elim0), fun x y => by simpa using hf x y⟩
  refine ⟨⟨(fun i => i.elim0), hd, hp, hsum, hc, fun _ _ i => i.elim0⟩, ?_⟩
  obtain ⟨k₀, ds₀, r₀, _, _, hu⟩ := exists_unique_canonicalDecomp d hd
  obtain ⟨hr₀, σ₀, _⟩ := hu 0 Fin.elim0 d (fun i => i.elim0) hd hp hsum hc (fun i => i.elim0)
  intro k ds r h
  obtain ⟨hs, hr, hp', he, hc', hind⟩ := h
  have hpair (i j : Fin k) (hne : i ≠ j) (a b : ℝ)
      (hab : ∀ x y, a * ds i x y + b * ds j x y = 0) : a = 0 ∧ b = 0 := by
    classical
    let c (l : Fin k) : ℝ := if l = i then a else if l = j then b else 0
    have hc₀ (x y : Fin 3) : ∑ l, c l * ds l x y = 0 := by
      have he₀ (l : Fin k) : c l * ds l x y =
          (if l = i then a * ds i x y else 0) + (if l = j then b * ds j x y else 0) := by
        by_cases hi : l = i
        · subst l
          simp [c, hne]
        · by_cases hj : l = j
          · subst l
            simp [c, hne.symm]
          · simp [c, hi, hj]
      simpa only [he₀, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        using hab x y
    exact ⟨by simpa [c] using hind c hc₀ i, by simpa [c, hne.symm] using hind c hc₀ j⟩
  obtain ⟨hr', σ, _⟩ := hu k ds r hs hr hp' he hc' hpair
  exact ⟨by simpa using Fintype.card_congr (σ.trans σ₀.symm), hr'.trans hr₀.symm⟩

end SplitDecompositionTest
