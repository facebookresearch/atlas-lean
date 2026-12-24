/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GreedyIndependentSetFluctuations
import Mathlib.Tactic.NormNum

/-! # Greedy independent sets on five labels -/

open Finset MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.GreedyIndependentSetFluctuations
namespace MathlibExtTest.GreedyIndependentSetFluctuations

private abbrev Edges := Finset (Pair 5)
private def graphs := (univ : Finset (Pair 5)).powerset
private def bits (s : Edges) (e : Pair 5) := decide (e ∈ s)
private abbrev adjacency (s : Edges) : DecidableRel (pairGraph (bits s)).Adj := fun i j ↦
  if h : i = j then isFalse (h ▸ (pairGraph (bits s)).loopless.irrefl i)
  else if e : bits s ⟨{i, j}, card_pair h⟩ = true then isTrue ⟨h, e⟩
  else isFalse (fun ⟨_, w⟩ ↦ e w)

private def chosen (s : Edges) := @scan 5 (pairGraph (bits s)) (adjacency s) 5
private def cell (s : Finset (Fin 5)) := (graphs.filter (fun e ↦ chosen e = s)).card
private def size (k : ℕ) := (graphs.filter (fun e ↦ (chosen e).card = k)).card

-- Every edge table occurs exactly once, and the test runs the production scan on the actual graph.
private lemma tables : Function.Bijective bits := by
  constructor
  · intro s t h; ext e; have b := congrFun h e; simpa [bits] using b
  · intro w; refine ⟨univ.filter (fun e ↦ w e = true), ?_⟩
    funext e; cases h : w e <;> simp [bits, h]

example (s : Edges) : chosen s = accepted (bits s) 5 :=
  (@accepted_eq_scan 5 (bits s) 5 (adjacency s)).symm

example : graphs.card = 1024 := by decide +kernel
example : (List.range 6).map size = [0, 64, 520, 390, 49, 1] := by decide +kernel
example : [cell {0, 2}, cell {0, 1}, cell {0, 2, 4}] = [144, 216, 48] := by decide +kernel

-- At p = 1/2, Y = 2^K. These two sums give its mean 6 and its variance 10.
example : (∑ s ∈ graphs, 2 ^ (chosen s).card) = 6144 ∧
    (∑ s ∈ graphs, 4 ^ (chosen s).card) = 47104 := by decide +kernel

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
example : expectation half (fun w : Pair 5 → Bool ↦ (2 : ℝ) ^ (accepted w 5).card) = 6 ∧
    expectation half (fun w : Pair 5 → Bool ↦ ((2 : ℝ) ^ (accepted w 5).card - 6) ^ 2) = 10 := by
  have e := counter_moments (n := 5) half (by norm_num [half]) (show 5 ≤ 5 by decide)
  norm_num [half, odds] at e ⊢; exact e

end MathlibExtTest.GreedyIndependentSetFluctuations
