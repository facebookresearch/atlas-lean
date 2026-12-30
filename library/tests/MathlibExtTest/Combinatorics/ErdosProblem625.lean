/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem625
import MathlibExt.Combinatorics.Erdos625.GoodMoment
import MathlibExt.Combinatorics.Erdos625.HistogramMoment
import Mathlib.Tactic

open Filter Topology MathlibExt.Combinatorics.ErdosProblem625Wanted

-- The frozen assertion gives quantitative eventual tests without selecting a subsequence.
example : ∃ N : ℕ, ∀ n ≥ N, 99 / 100 < probDiffGT 625 n :=
  eventually_atTop.mp ((conjecture_holds 625).eventually_const_lt (by norm_num : (99/100:ℝ) < 1))

-- For all sufficiently large orders a strict majority have nonzero gap.
example : ∀ᶠ n : ℕ in atTop,
    Fintype.card (SimpleGraph (Fin n)) < 2 * Fintype.card {G : SimpleGraph (Fin n) //
      0 < G.chromaticNumber.toNat - G.cochromaticNumber.toNat} := by
  have h := (conjecture_holds 0).eventually_const_lt (by norm_num : (1/2 : ℝ) < 1)
  filter_upwards [h] with n hn
  have hd : (0 : ℝ) < Fintype.card (SimpleGraph (Fin n)) := Nat.cast_pos.mpr Fintype.card_pos
  have hb := (lt_div_iff₀ hd).mp hn
  exact_mod_cast (show (Fintype.card (SimpleGraph (Fin n)) : ℝ) < 2 * (Fintype.card
    {G : SimpleGraph (Fin n) // 0 < G.chromaticNumber.toNat - G.cochromaticNumber.toNat} : ℝ) by
      linarith only [hb])

open SimpleGraph SimpleGraph.BoundedColoring

-- The two chosen subsets may coincide. No four distinct vertices fit in these two blocks.
example : let A : Finset (Fin 100) := {0, 1}
    let B : Finset (Fin 100) := {0, 1, 2}
    let P : Finset (Finset (Fin 100)) := {A, B}
    (A ∪ B).card < 4 ∧ badTwoBlock P 4 ⊥ ∧ ¬ passesBlockTests P 4 4 ⊥ := by
  intro A B P
  have hA : A ∈ P := Finset.mem_insert_self ..
  have hB : B ∈ P := Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
  have hbad : badTwoBlock P 4 ⊥ := by
    refine ⟨A, hA, B, hB, by decide, A, le_rfl, A, by decide, by decide, by decide, by decide, ?_⟩
    intro x hx y hy hxy hAdj
    exact hAdj
  exact ⟨by decide, hbad, fun h => h (Or.inr (Or.inl (Or.inl hbad)))⟩

-- A zero-size block is not the empty partition: the total fits, but the index type is empty.
example : residualPairWeight (∅ : Finset (Fin 0)) ({0} : Multiset ℕ) (fun _ _ => True) = 0 := by
  let s : Finset (Fin 0) := ∅
  let r : Multiset ℕ := {0}
  have empty : IsEmpty (s.profileFamilies r) := ⟨fun P => by
    have h : 0 ∈ P.val.val.map Finset.card := by
      rw [P.property.1]; exact Multiset.mem_singleton_self 0
    obtain ⟨A, hA, hz⟩ := Multiset.mem_map.mp h
    exact (Finset.card_pos.mpr (P.property.2.1 A hA).1).ne' hz⟩
  have hc : Nat.card (s.profileFamilies r) = 0 := Nat.card_eq_zero.mpr (Or.inl empty)
  change residualPairWeight s r _ = 0
  simp only [residualPairWeight, hc, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero]

-- Even nonzero cell weights contribute zero if their recorded volume exceeds the population.
example : histogramCoefficient 1 ({2} : Multiset ℕ) ({(2, 2, 2)} : Multiset (ℕ × ℕ × ℕ)) = 0 := by
  simp [histogramCoefficient, Nat.descFactorial_succ]
