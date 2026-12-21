/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumTSpannerMemNP
import Mathlib.Tactic.FinCases

/-!
# MINIMUM t-SPANNER membership tests

A triangle admits a two-edge spanner at stretch two, even when the two retained
edges are both listed towards the middle vertex. Check also the singleton and
rejection of a zero budget and a truncated input by the bounded verifier.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumTSpannerMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner
open Cslib.Complexity.Karp (edgeGraph)

private abbrev triangle : MinimumTSpannerInstance := (3, [(0, 1), (2, 1), (0, 2)], 2)

private theorem triangle_yes : minimumTSpannerDec 2 (bitEncode triangle) = true := by
  classical
  simp only [minimumTSpannerDec, bitDecode_bitEncode, decide_eq_true_eq]
  let H := edgeGraph 3 [(0, 1), (2, 1)]
  have hle : H ≤ Graph triangle := by
    intro u v h
    simp only [H, Graph, triangle, edgeGraph, SimpleGraph.fromRel_adj, List.mem_cons,
      List.not_mem_nil, or_false] at h ⊢
    tauto
  have mid (u : Fin 3) : H.edist u 1 ≤ 1 := by
    rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
    fin_cases u <;> simp [H, edgeGraph]
  have reach (u : Fin 3) := SimpleGraph.reachable_of_edist_ne_top
    ((mid u).trans_lt (by simp : (1 : ℕ∞) < ⊤)).ne
  have hc : H.Connected := ⟨fun u v => (reach u).trans (reach v).symm⟩
  refine ⟨⟨by decide, hc.mono hle, by decide⟩, H, hle, ?_, ?_⟩
  · have he : H.edgeSet = {s(0, 1), s(2, 1)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v => fin_cases u <;> fin_cases v <;> simp [H, edgeGraph]
    rw [he]
    exact (Set.ncard_insert_le _ _).trans (by simp [triangle])
  · intro u v
    by_cases huv : u = v
    · simp [huv]
    have hlo := Order.one_le_iff_pos.mpr (SimpleGraph.edist_pos_of_ne (G := Graph triangle) huv)
    calc
      H.edist u v ≤ H.edist u 1 + H.edist 1 v := SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (mid u) (by rw [SimpleGraph.edist_comm]; exact mid v)
      _ ≤ (2 : ℕ∞) * (Graph triangle).edist u v := by rw [two_mul]; exact add_le_add hlo hlo

example (t : ℕ) : minimumTSpannerDec t
    (bitEncode ((1, [], 1) : MinimumTSpannerInstance)) = true := by
  classical
  simp only [minimumTSpannerDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, ⟨fun u v => ?_⟩, by decide⟩, ⊥, bot_le, by simp, fun u v => ?_⟩
  · rw [Subsingleton.elim u v]
  · simp [Subsingleton.elim u v]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, List.length w ≤ p.eval (bitEncode triangle).length ∧ R (bitEncode triangle, w)) ∧
    ∀ x ∈ [[true], bitEncode ((1, [], 0) : MinimumTSpannerInstance)],
      ∀ w, List.length w ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hr, h⟩ := minimumTSpanner_mem_NP 2 le_rfl
  refine ⟨p, R, hr, (h _).mp triangle_yes, fun x hx w hw => ?_⟩
  have hno : minimumTSpannerDec 2 x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hd : bitDecode (α := MinimumTSpannerInstance) [true] = none := rfl
      simp [minimumTSpannerDec, hd]
    · simp [minimumTSpannerDec, WellFormed]
  exact Bool.eq_false_iff.mpr fun hyes =>
    Bool.false_ne_true (hno.symm.trans ((h x).mpr ⟨w, hw, hyes⟩))

end CSLibExtTest.Complexity.NPComplete.MinimumTSpannerMemNP
