/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphMemNP
import Mathlib.Tactic.FinCases

/-!
# MINIMUM K-CONNECTED SUBGRAPH NP membership tests

The final example checks the existential NP specification given by
`minimumKConnectedSubgraph_mem_NP` on four canonical yes-instances, three no-instances and `[]`.
The tests check `minimumKConnectedSubgraphDec` on:

* yes-instances with `K < n` (1-connected edge, 2-connected triangle) and the boundary `K = n`
  (complete graphs on 2 and 3 vertices), including a noncanonical natural encoding;
* no-instances (path `P_3` with `K = 2` and with `K = 3`, triangle with budget `B = 2` for `K = 2`);
* degenerate and malformed instances (empty graph, single vertex, zero parameters, duplicate and
  reversed edges, self-loops, out-of-range endpoints, and undecodable bit strings).

Direct tests of the private check on decoded instances and certificates live in
`CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumKConnectedSubgraphMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraph

/-- Single edge `0 - 1` with `K = 1, B = 1` (`K < n`). -/
private abbrev edgeK1 : MinimumKConnectedSubgraphInstance := (2, [(0, 1)], 1, 1)

/-- Single edge `0 - 1` with `K = 2, B = 1` (boundary `K = n`). -/
private abbrev edgeK2 : MinimumKConnectedSubgraphInstance := (2, [(0, 1)], 2, 1)

/-- Triangle `K_3` with `K = 2, B = 3` (`K < n`). -/
private abbrev triangleK2 : MinimumKConnectedSubgraphInstance := (3, [(0, 1), (1, 2), (0, 2)], 2, 3)

/-- Triangle `K_3` with `K = 3, B = 3` (boundary `K = n`). -/
private abbrev triangleK3 : MinimumKConnectedSubgraphInstance := (3, [(0, 1), (1, 2), (0, 2)], 3, 3)

/-- Path `0 - 1 - 2` with `K = 2, B = 2` (well-formed no-instance, `K < n`). -/
private abbrev pathK2 : MinimumKConnectedSubgraphInstance := (3, [(0, 1), (1, 2)], 2, 2)

/-- Path `0 - 1 - 2` with `K = 3, B = 2` (well-formed no-instance, `K = n`). -/
private abbrev pathK3 : MinimumKConnectedSubgraphInstance := (3, [(0, 1), (1, 2)], 3, 2)

/-- Triangle `K_3` with `K = 2, B = 2` (well-formed no-instance, budget too small). -/
private abbrev triangleB2 : MinimumKConnectedSubgraphInstance := (3, [(0, 1), (1, 2), (0, 2)], 2, 2)

private theorem edgeSet_edge :
    (Graph edgeK1).edgeSet = {s(0, 1)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v => fin_cases u <;> fin_cases v <;> simp [edgeK1, Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem edgeK1_accepted : minimumKConnectedSubgraphDec (bitEncode edgeK1) = true := by
  classical
  simp only [minimumKConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold edgeK1 WellFormed; decide, Graph edgeK1, le_rfl,
    by rw [edgeSet_edge, Set.ncard_singleton], fun S hS => ?_⟩
  obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by simpa [edgeK1] using hS)
  have : Nonempty ((↑(∅ : Finset (Fin 2)) : Set (Fin 2))ᶜ : Set (Fin 2)) := ⟨⟨0, by simp⟩⟩
  refine ⟨fun u v => ?_⟩
  rcases u with ⟨u, -⟩
  rcases v with ⟨v, -⟩
  fin_cases u <;> fin_cases v
  · rfl
  · exact SimpleGraph.Adj.reachable (by simp [edgeK1, Graph, Cslib.Complexity.Karp.edgeGraph])
  · exact SimpleGraph.Adj.reachable (by simp [edgeK1, Graph, Cslib.Complexity.Karp.edgeGraph])
  · rfl

private theorem edgeK2_accepted : minimumKConnectedSubgraphDec (bitEncode edgeK2) = true := by
  classical
  simp only [minimumKConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold edgeK2 WellFormed; decide, Graph edgeK2, le_rfl, ?_, fun S hS => ?_⟩
  · have hEq : Graph edgeK2 = Graph edgeK1 := rfl
    rw [hEq, edgeSet_edge, Set.ncard_singleton]
  · have hne : (Sᶜ : Finset (Fin 2)).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; simpa [edgeK2] using hS)
    have : Nonempty ((S : Set (Fin 2))ᶜ : Set (Fin 2)) :=
      ⟨⟨hne.choose, Finset.mem_compl.mp hne.choose_spec⟩⟩
    refine ⟨fun u v => ?_⟩
    rcases u with ⟨u, -⟩
    rcases v with ⟨v, -⟩
    fin_cases u <;> fin_cases v
    · rfl
    · exact SimpleGraph.Adj.reachable (by simp [edgeK2, Graph, Cslib.Complexity.Karp.edgeGraph])
    · exact SimpleGraph.Adj.reachable (by simp [edgeK2, Graph, Cslib.Complexity.Karp.edgeGraph])
    · rfl

private theorem edgeSet_triangle :
    (Graph triangleK2).edgeSet = {s(0, 1), s(1, 2), s(0, 2)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    fin_cases u <;> fin_cases v <;> simp [triangleK2, Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem triangle_connected_of_card_lt (K : ℕ) (hK : K ≤ 3)
    (S : Finset (Fin 3)) (hS : S.card < K) :
    ((Graph triangleK2).induce (S : Set (Fin 3))ᶜ).Connected := by
  have hne : (Sᶜ : Finset (Fin 3)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
  have : Nonempty ((S : Set (Fin 3))ᶜ : Set (Fin 3)) :=
    ⟨⟨hne.choose, Finset.mem_compl.mp hne.choose_spec⟩⟩
  refine ⟨fun u v => ?_⟩
  rcases u with ⟨u, -⟩
  rcases v with ⟨v, -⟩
  fin_cases u <;> fin_cases v <;> first
    | rfl
    | exact SimpleGraph.Adj.reachable (by simp [triangleK2, Graph, Cslib.Complexity.Karp.edgeGraph])

private theorem triangle_ncard :
    ({s((0 : Fin 3), 1), s(1, 2), s(0, 2)} : Set (Sym2 (Fin 3))).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
    Set.ncard_singleton]

private theorem triangleK2_accepted :
    minimumKConnectedSubgraphDec (bitEncode triangleK2) = true := by
  classical
  simp only [minimumKConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold triangleK2 WellFormed; decide, Graph triangleK2, le_rfl, ?_,
    fun S hS => triangle_connected_of_card_lt 2 (by omega) S hS⟩
  rw [edgeSet_triangle, triangle_ncard]

private theorem triangleK3_accepted :
    minimumKConnectedSubgraphDec (bitEncode triangleK3) = true := by
  classical
  simp only [minimumKConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold triangleK3 WellFormed; decide, Graph triangleK3, le_rfl, ?_,
    fun S hS => triangle_connected_of_card_lt 3 le_rfl S hS⟩
  have hEq : Graph triangleK3 = Graph triangleK2 := rfl
  rw [hEq, edgeSet_triangle, triangle_ncard]

private theorem pathK2_rejected : minimumKConnectedSubgraphDec (bitEncode pathK2) = false := by
  classical
  simp only [minimumKConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, H, hH, -, hc⟩
  obtain ⟨p⟩ := (hc {1} (by decide)).preconnected ⟨0, by simp⟩ ⟨2, by simp⟩
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {x | x.1 = 0} rfl (by simp)
  have hadj := hH d.adj
  have hs := d.snd.2
  simp only [Set.mem_ofPred_eq] at h1 h2
  simp only [pathK2, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
  simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff] at hs
  have := d.snd.1.isLt
  rcases hadj with ⟨-, h | h⟩ <;> simp at h <;> omega

private theorem pathK3_rejected : minimumKConnectedSubgraphDec (bitEncode pathK3) = false := by
  classical
  simp only [minimumKConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, H, hH, -, hc⟩
  obtain ⟨p⟩ := (hc {1} (by decide)).preconnected ⟨0, by simp⟩ ⟨2, by simp⟩
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {x | x.1 = 0} rfl (by simp)
  have hadj := hH d.adj
  have hs := d.snd.2
  simp only [Set.mem_ofPred_eq] at h1 h2
  simp only [pathK3, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
  simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff] at hs
  have := d.snd.1.isLt
  rcases hadj with ⟨-, h | h⟩ <;> simp at h <;> omega

private theorem triangleB2_rejected :
    minimumKConnectedSubgraphDec (bitEncode triangleB2) = false := by
  classical
  simp only [minimumKConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, H, -, hcard, hc⟩
  have htop : ∀ u v : Fin 3, u ≠ v → H.Adj u v := by
    intro u v huv
    have hthird : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
      fin_cases u <;> fin_cases v
      all_goals first
        | contradiction
        | exact ⟨0, by decide⟩
        | exact ⟨1, by decide⟩
        | exact ⟨2, by decide⟩
    obtain ⟨w, hwu, hwv⟩ := hthird
    let U : Set (Fin 3) := (↑({w} : Finset (Fin 3)) : Set (Fin 3))ᶜ
    have huU : u ∈ U := by simpa [U] using hwu.symm
    have hvU : v ∈ U := by simpa [U] using hwv.symm
    obtain ⟨p⟩ := (hc {w} (by rw [Finset.card_singleton]; decide)).preconnected ⟨u, huU⟩ ⟨v, hvU⟩
    have hne : (⟨u, huU⟩ : U) ≠ ⟨v, hvU⟩ := fun h => huv (congrArg Subtype.val h)
    have hadj : H.Adj u p.snd.1 :=
      SimpleGraph.induce_adj.mp (p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne))
    have hpv : p.snd.1 = v := by
      have hw' : p.snd.1 ≠ w := by simpa [U] using p.snd.2
      have hu' : p.snd.1 ≠ u := hadj.ne.symm
      generalize p.snd.1 = x at hw' hu' ⊢
      fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases x <;> simp_all
    rwa [hpv] at hadj
  have heq : H.edgeSet = {s((0 : Fin 3), 1), s(1, 2), s(0, 2)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      by_cases huv : u = v
      · subst huv
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.irrefl, false_iff]
        fin_cases u <;> decide
      · simp only [SimpleGraph.mem_edgeSet, iff_true_intro (htop u v huv), true_iff]
        fin_cases u <;> fin_cases v <;> first | contradiction | decide
  rw [heq, triangle_ncard] at hcard
  dsimp only [triangleB2] at hcard
  omega

-- Degenerate and malformed instances are rejected.
example : minimumKConnectedSubgraphDec
    (bitEncode ((0, [], 0, 0) : MinimumKConnectedSubgraphInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((0, [], 0, 0) : MinimumKConnectedSubgraphInstance) := by
    unfold WellFormed; decide
  simp [minimumKConnectedSubgraphDec, bitDecode_bitEncode, hw]

example : minimumKConnectedSubgraphDec
    (bitEncode ((1, [], 1, 0) : MinimumKConnectedSubgraphInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((1, [], 1, 0) : MinimumKConnectedSubgraphInstance) := by
    unfold WellFormed; decide
  simp [minimumKConnectedSubgraphDec, bitDecode_bitEncode, hw]

example : minimumKConnectedSubgraphDec
    (bitEncode ((1, [], 1, 1) : MinimumKConnectedSubgraphInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((1, [], 1, 1) : MinimumKConnectedSubgraphInstance) := by
    unfold WellFormed; decide
  simp [minimumKConnectedSubgraphDec, bitDecode_bitEncode, hw]

example : minimumKConnectedSubgraphDec
    (bitEncode ((2, [(0, 1)], 0, 1) : MinimumKConnectedSubgraphInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((2, [(0, 1)], 0, 1) : MinimumKConnectedSubgraphInstance) := by
    unfold WellFormed; decide
  simp [minimumKConnectedSubgraphDec, bitDecode_bitEncode, hw]

example : minimumKConnectedSubgraphDec
    (bitEncode ((2, [(0, 1)], 1, 0) : MinimumKConnectedSubgraphInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((2, [(0, 1)], 1, 0) : MinimumKConnectedSubgraphInstance) := by
    unfold WellFormed; decide
  simp [minimumKConnectedSubgraphDec, bitDecode_bitEncode, hw]

example : minimumKConnectedSubgraphDec
    (bitEncode ((2, [(0, 1), (0, 1)], 1, 1) : MinimumKConnectedSubgraphInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((2, [(0, 1), (0, 1)], 1, 1) : MinimumKConnectedSubgraphInstance) := by
    unfold WellFormed; decide
  simp [minimumKConnectedSubgraphDec, bitDecode_bitEncode, hw]

example : minimumKConnectedSubgraphDec
    (bitEncode ((2, [(0, 1), (1, 0)], 1, 1) : MinimumKConnectedSubgraphInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1, 1) : MinimumKConnectedSubgraphInstance) := by
    unfold WellFormed; decide
  simp [minimumKConnectedSubgraphDec, bitDecode_bitEncode, hw]

example : minimumKConnectedSubgraphDec
    (bitEncode ((2, [(0, 0)], 1, 1) : MinimumKConnectedSubgraphInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((2, [(0, 0)], 1, 1) : MinimumKConnectedSubgraphInstance) := by
    unfold WellFormed; decide
  simp [minimumKConnectedSubgraphDec, bitDecode_bitEncode, hw]

example : minimumKConnectedSubgraphDec
    (bitEncode ((2, [(0, 2)], 1, 1) : MinimumKConnectedSubgraphInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((2, [(0, 2)], 1, 1) : MinimumKConnectedSubgraphInstance) := by
    unfold WellFormed; decide
  simp [minimumKConnectedSubgraphDec, bitDecode_bitEncode, hw]

example : minimumKConnectedSubgraphDec
    (bitEncode ((2, [(2, 1)], 1, 1) : MinimumKConnectedSubgraphInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((2, [(2, 1)], 1, 1) : MinimumKConnectedSubgraphInstance) := by
    unfold WellFormed; decide
  simp [minimumKConnectedSubgraphDec, bitDecode_bitEncode, hw]

example :
    let xNoncanon : List Bool := delimit [false] ++ bitEncode (([(0, 1)], 1, 1) :
      List (ℕ × ℕ) × ℕ × ℕ)
    xNoncanon ≠ bitEncode edgeK1 ∧
      bitDecode (α := MinimumKConnectedSubgraphInstance) xNoncanon = some edgeK1 ∧
      minimumKConnectedSubgraphDec xNoncanon = true := by
  refine ⟨by decide, by decide, ?_⟩
  have hdec : bitDecode (α := MinimumKConnectedSubgraphInstance)
      (delimit [false] ++ bitEncode (([(0, 1)], 1, 1) : List (ℕ × ℕ) × ℕ × ℕ)) = some edgeK1 := by
    decide
  have hacc := edgeK1_accepted
  simpa [minimumKConnectedSubgraphDec, bitDecode_bitEncode, hdec] using hacc

example : minimumKConnectedSubgraphDec [] = false := by
  have hd : bitDecode (α := MinimumKConnectedSubgraphInstance) [] = none := rfl
  simp [minimumKConnectedSubgraphDec, hd]

example : minimumKConnectedSubgraphDec [true] = false := by
  have hd : bitDecode (α := MinimumKConnectedSubgraphInstance) [true] = none := rfl
  simp [minimumKConnectedSubgraphDec, hd]

-- Extract the polynomial-time verifier from `minimumKConnectedSubgraph_mem_NP` and exercise it on
-- yes-instances (both `K < n` and `K = n`), no-instances, and undecodable input.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode edgeK1).length ∧
      R (bitEncode edgeK1, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode edgeK2).length ∧
      R (bitEncode edgeK2, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode triangleK2).length ∧
      R (bitEncode triangleK2, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode triangleK3).length ∧
      R (bitEncode triangleK3, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode pathK2).length →
      R (bitEncode pathK2, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode pathK3).length →
      R (bitEncode pathK3, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode triangleB2).length →
      R (bitEncode triangleB2, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([] : List Bool).length → R ([], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := minimumKConnectedSubgraph_mem_NP
  refine ⟨p, R, hR, (h _).mp edgeK1_accepted, (h _).mp edgeK2_accepted,
    (h _).mp triangleK2_accepted, (h _).mp triangleK3_accepted, ?_, ?_, ?_, ?_⟩
  · intro w hw
    cases hr : R (bitEncode pathK2, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [pathK2_rejected] at ha
      contradiction
  · intro w hw
    cases hr : R (bitEncode pathK3, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [pathK3_rejected] at ha
      contradiction
  · intro w hw
    cases hr : R (bitEncode triangleB2, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [triangleB2_rejected] at ha
      contradiction
  · intro w hw
    cases hr : R ([], w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      have hd : bitDecode (α := MinimumKConnectedSubgraphInstance) [] = none := rfl
      simp [minimumKConnectedSubgraphDec, hd] at ha

end CSLibExtTest.Complexity.NPComplete.MinimumKConnectedSubgraphMemNP
