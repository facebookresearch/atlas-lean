/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExponentialGreedyMatchingCost
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Six-edge order census and continuous-cost checks for greedy matching -/

open Finset MeasureTheory MathlibExt.Probability.ExponentialGreedyMatchingCost
namespace MathlibExtTest.ExponentialGreedyMatchingCost

private abbrev E := Edge 4

private def edges : List E :=
  [⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩,
   ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩]

private def insertions (e : E) : List E → List (List E)
  | [] => [[e]]
  | x :: xs => (e :: x :: xs) :: (insertions e xs).map (x :: ·)

private def orders := edges.foldr (fun e ws ↦ ws.flatMap (insertions e)) [[]]

-- Inspect the original order. Rejected edges have at least one endpoint already matched.
private def scan (used : Finset (Fin 4)) : List E → List E
  | [] => []
  | e :: es => if Disjoint used e.val then e :: scan (used ∪ e.val) es else scan used es

private def fallback : E := ⟨{0, 1}, by decide⟩
private def first (w : List E) := w.headD fallback
private def second (w : List E) := ((scan ∅ w)[1]?).getD fallback

private def check (w : List E) := decide (scan ∅ w = [first w, second w] ∧
  Disjoint (first w).val (second w).val ∧ ∀ v : E, v ≠ first w → w.idxOf (first w) < w.idxOf v)

example : orders.toFinset.card = 720 ∧ orders.length = 720 ∧
    orders.all (fun w ↦ w.length == 6 && edges.all w.contains) = true := by decide +kernel

private theorem checked : orders.all check = true := by decide +kernel

-- On four labels the first winner forces its unique complementary pair. This connects
-- the executable census to the production algorithm, not just to an abstract rank law.
private theorem same (w : List E) (hw : w ∈ orders) :
    matching 0 2 (fun e ↦ (w.idxOf e : ℝ)) = scan ∅ w := by
  obtain ⟨out, dis, low⟩ := of_decide_eq_true (List.all_eq_true.mp checked w hw)
  let cost (e : E) := (w.idxOf e : ℝ)
  obtain ⟨len, pw, best⟩ := matching_spec 0 2 cost
  generalize eq : matching 0 2 cost = l at len pw best ⊢
  rcases l with _ | ⟨a, l⟩ <;> simp only [List.length_nil, List.length_cons] at len
  · omega
  rcases l with _ | ⟨b, rest⟩ <;> simp only [List.length_nil, List.length_cons] at len
  · omega
  obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by omega)
  have ca := best 0 (by simp) (first w) (by simp)
  have ea : a = first w := by
    by_contra ne
    exact (not_lt_of_ge ca) (Nat.cast_lt.mpr (low a ne))
  subst a
  have db : Disjoint (first w).val b.val := by simpa using pw
  have mate {x : E} (hx : Disjoint (first w).val x.val) : x.val = (first w).valᶜ := by
    apply eq_of_subset_of_card_le (fun i h ↦ mem_compl.mpr (fun j ↦ disjoint_left.mp hx j h))
    rw [card_compl, (mem_powersetCard.mp x.2).2, (mem_powersetCard.mp (first w).2).2]
    decide
  rw [out, show b = second w from Subtype.ext ((mate db).trans (mate dis).symm)]

-- Each of six ordered matchings occurs 120 times. Each of the three unordered matchings
-- occurs 240 times, and the second accepted edge has each rank from two through six equally often.
example : edges.map (fun e ↦ orders.countP (fun w ↦ first w == e)) = [120, 120, 120, 120, 120, 120]
    := by decide +kernel
example : (edges.take 3).map (fun e ↦ orders.countP (fun w ↦ (scan ∅ w).contains e)) =
    [240, 240, 240] := by decide +kernel
example : (List.range 5).map (fun j ↦ orders.countP (fun w ↦ w.idxOf (second w) == j + 1)) =
    [144, 144, 144, 144, 144] := by decide +kernel

-- Exact means and transforms from the continuous edge-weight law (not from the order census).
example : (∫ w, matchingCost 0 2 w ∂edgeLaw 4) = 4 / 3 ∧
    (∫ w, Real.exp (-(2 * matchingCost 0 2 w)) ∂edgeLaw 4) = 1 / 5 := by
  convert cost_statistics 0 2 (by decide) (s := 2) (by norm_num) using 2 <;>
    norm_num [contributionRate, Fin.sum_univ_succ, Fin.prod_univ_succ]

example : (∫ w, matchingCost 1 2 w ∂edgeLaw 5) = 8 / 15 ∧
    (∫ w, Real.exp (-(2 * matchingCost 1 2 w)) ∂edgeLaw 5) = 3 / 7 := by
  convert cost_statistics 1 2 (by decide) (s := 2) (by norm_num) using 2 <;>
    norm_num [contributionRate, Fin.sum_univ_succ, Fin.prod_univ_succ]

-- With two vertices deliberately left over, the one accepted edge on K₄ is the minimum
-- of six original exponentials. Its rate is six, not the full-run formula's value five.
example (e : Edge 4) (B : Set (Fin 1 → ℝ)) (hB : MeasurableSet B) :
    edgeLaw 4 {w | matching 2 1 w = [e] ∧ waitingGaps 2 1 w ∈ B} =
      ENNReal.ofReal (6 : ℝ)⁻¹ *
        (Measure.pi (fun _ : Fin 1 ↦ ProbabilityTheory.expMeasure 6)) B := by
  have hr (i : Fin 1) : (2 + 2 * (1 - i.val)).choose 2 = 6 := by
    rw [Subsingleton.elim i 0]
    decide
  have law := ordered_law 2 1 [e] (by simp) (by simp) B hB
  simp_rw [hr] at law
  simpa [Fin.prod_univ_succ] using law

example : contributionRate 2 1 0 = 5 := by norm_num [contributionRate]

end MathlibExtTest.ExponentialGreedyMatchingCost
