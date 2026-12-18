/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetBipartiteHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to DOMINATING SET on bipartite graphs

Exercises `Internal.vcToDomBip` directly on malformed headers, wrong adjacency bit lengths, `k > n`,
small valid instances (checking exact canonical framing and subdivision vertex IDs), and the
triangle `K₃` budget boundary at `k = 1` (demonstrating the role of the pendant leaf) and `k = 2`.
Also exercises `satDec_polyManyOneRed_dominatingSetBipartite` on SAT fixtures and standalone
bipartite and non-bipartite instances of `dominatingSetBipartiteDec`.
-/

namespace CSLibExtTest.Complexity.NPComplete.DominatingSetBipartiteHardness

open MetaMathlibExt.Complexity.NPComplete.DominatingSet
  (DominatingSetInstance DominatingSetFeasible Graph)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartite
open MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin Cslib.Logic.LegacyPL
open Cslib.Complexity.Karp (encodeKG)
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

/-! ### Direct tests of `Internal.vcToDomBip` -/

-- Missing headers map to the empty bitstring.
example : Internal.vcToDomBip [] = [] := rfl
example : Internal.vcToDomBip [true, true] = [] := rfl
example : Internal.vcToDomBip [true, false, true] = [] := rfl

-- Short and overlong adjacency bitstrings for `n = 3` (which requires 3 pair bits) map to `[]`.
example : Internal.vcToDomBip (encodeKG 1 3 [true, false]) = [] := rfl
example : Internal.vcToDomBip (encodeKG 1 3 [true, false, true, false]) = [] := rfl

-- Instances with `k > n` map to `[]`.
example : Internal.vcToDomBip (encodeKG 1 0 []) = [] := rfl
example : Internal.vcToDomBip (encodeKG 3 2 [true]) = [] := rfl

-- Degenerate `n = 0, k = 0` produces the single pendant edge `(0, 1)` on 2 vertices with `K = 1`.
private theorem vcToDomBip_zero_eq :
    Internal.vcToDomBip (encodeKG 0 0 []) =
      bitEncode ((2, [(0, 1)], 1) : DominatingSetInstance) := rfl

example : Internal.vcToDomBip (encodeKG 0 0 []) =
    delimit (bitEncode (2 : ℕ)) ++
      delimit (bitEncode ([(0, 1)] : List (ℕ × ℕ))) ++ bitEncode (1 : ℕ) := rfl

example : bitDecode (α := DominatingSetInstance) (Internal.vcToDomBip (encodeKG 0 0 [])) =
    some (2, [(0, 1)], 1) := by
  rw [vcToDomBip_zero_eq]
  exact bitDecode_bitEncode _

-- Valid path `P₃` (`n = 3, k = 1`, `pairs 3 = [(0, 2), (0, 1), (1, 2)]`, bits `[false, true, true]`):
-- hub is 3, leaf is 4, subdivision vertex 5 splits `(1, 2)`, subdivision vertex 6 splits `(0, 1)`.
private def p3OutEdges : List (ℕ × ℕ) :=
  [(3, 4), (0, 3), (1, 3), (2, 3), (0, 6), (1, 6), (1, 5), (2, 5)]

private theorem vcToDomBip_p3_eq :
    Internal.vcToDomBip (encodeKG 1 3 [false, true, true]) =
      bitEncode ((7, p3OutEdges, 2) : DominatingSetInstance) := rfl

example : Internal.vcToDomBip (encodeKG 1 3 [false, true, true]) =
    delimit (bitEncode (7 : ℕ)) ++ delimit (bitEncode p3OutEdges) ++ bitEncode (2 : ℕ) := rfl

example : bitDecode (α := DominatingSetInstance)
    (Internal.vcToDomBip (encodeKG 1 3 [false, true, true])) = some (7, p3OutEdges, 2) := by
  rw [vcToDomBip_p3_eq]
  exact bitDecode_bitEncode _

example : dominatingSetBipartiteDec (Internal.vcToDomBip (encodeKG 1 3 [false, true, true])) =
    true := by
  classical
  rw [vcToDomBip_p3_eq]
  have hbip : (Graph ((7, p3OutEdges, 2) : DominatingSetInstance)).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v : Fin 7 => if v.val < 3 ∨ v.val = 4 then 0 else 1) ?_⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [Graph, Cslib.Complexity.Karp.edgeGraph, p3OutEdges] at hab ⊢
  have hwf : WellFormed ((7, p3OutEdges, 2) : DominatingSetInstance) :=
    ⟨⟨by decide, by decide⟩, hbip, by decide⟩
  have hfeas : DominatingSetFeasible ((7, p3OutEdges, 2) : DominatingSetInstance) := by
    refine ⟨{1, 3}, by decide, fun v => ?_⟩
    fin_cases v
    · right; exact ⟨3, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, p3OutEdges]⟩
    · left; simp
    · right; exact ⟨3, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, p3OutEdges]⟩
    · left; simp
    · right; exact ⟨3, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, p3OutEdges]⟩
    · right; exact ⟨1, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, p3OutEdges]⟩
    · right; exact ⟨1, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, p3OutEdges]⟩
  simp [dominatingSetBipartiteDec, hwf, hfeas]

-- Triangle `K₃` (`n = 3`, bits `[true, true, true]`) at the vertex-cover budget boundary `k = 1`
-- vs `k = 2`: hub is 3, pendant leaf is 4, subdivision vertices are 5 for `(1, 2)`, 6 for `(0, 1)`,
-- and 7 for `(0, 2)`.
private def triOutEdges : List (ℕ × ℕ) :=
  [(3, 4), (0, 3), (1, 3), (2, 3), (0, 7), (2, 7), (0, 6), (1, 6), (1, 5), (2, 5)]

private theorem vcToDomBip_tri1_eq :
    Internal.vcToDomBip (encodeKG 1 3 [true, true, true]) =
      bitEncode ((8, triOutEdges, 2) : DominatingSetInstance) := rfl

private theorem vcToDomBip_tri2_eq :
    Internal.vcToDomBip (encodeKG 2 3 [true, true, true]) =
      bitEncode ((8, triOutEdges, 3) : DominatingSetInstance) := rfl

example : bitDecode (α := DominatingSetInstance)
    (Internal.vcToDomBip (encodeKG 1 3 [true, true, true])) = some (8, triOutEdges, 2) := by
  rw [vcToDomBip_tri1_eq]
  exact bitDecode_bitEncode _

example : bitDecode (α := DominatingSetInstance)
    (Internal.vcToDomBip (encodeKG 2 3 [true, true, true])) = some (8, triOutEdges, 3) := by
  rw [vcToDomBip_tri2_eq]
  exact bitDecode_bitEncode _

-- Without the pendant leaf `4`, the size-2 set `{0, 5}` dominates every other vertex of the
-- reduced triangle graph; `4` itself is not dominated by `{0, 5}`.
example :
    (∀ v : Fin 8, v ≠ 4 →
      v ∈ ({0, 5} : Finset (Fin 8)) ∨
        ∃ u ∈ ({0, 5} : Finset (Fin 8)),
          (Graph ((8, triOutEdges, 2) : DominatingSetInstance)).Adj u v) ∧
    ¬ ((4 : Fin 8) ∈ ({0, 5} : Finset (Fin 8)) ∨
        ∃ u ∈ ({0, 5} : Finset (Fin 8)),
          (Graph ((8, triOutEdges, 2) : DominatingSetInstance)).Adj u 4) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · fin_cases v
    · left; simp
    · right; exact ⟨5, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges]⟩
    · right; exact ⟨5, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges]⟩
    · right; exact ⟨0, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges]⟩
    · exact absurd rfl hv
    · left; simp
    · right; exact ⟨0, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges]⟩
    · right; exact ⟨0, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges]⟩
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges]

-- At `k = 1` (`K = 2`), the reduced triangle graph is rejected.
example : dominatingSetBipartiteDec (Internal.vcToDomBip (encodeKG 1 3 [true, true, true])) =
    false := by
  classical
  rw [vcToDomBip_tri1_eq]
  have hinfeas : ¬ DominatingSetFeasible ((8, triOutEdges, 2) : DominatingSetInstance) := by
    rintro ⟨S, hScard, hdom⟩
    have hcard : S.card ≤ 2 := hScard
    have hleaf : (3 : Fin 8) ∈ S ∨ (4 : Fin 8) ∈ S := by
      rcases hdom 4 with h4 | ⟨u, hu, hadj⟩
      · exact Or.inr h4
      · fin_cases u
        all_goals first
          | exact Or.inl hu
          | simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges] at hadj
    have hmiss : ∀ (p : Fin 8), (p = 3 ∨ p = 4) → p ∈ S → False := by
      intro p hp hpS
      have hrem : (S.erase p).card ≤ 1 := by
        have := Finset.card_erase_of_mem hpS
        omega
      have hsub_dom : ∀ w : Fin 8, (w = 5 ∨ w = 6 ∨ w = 7) →
          w ∈ S.erase p ∨ ∃ u ∈ S.erase p,
            (Graph ((8, triOutEdges, 2) : DominatingSetInstance)).Adj u w := by
        intro w hw
        have hwp : w ≠ p := by rcases hw with rfl | rfl | rfl <;> rcases hp with rfl | rfl <;> decide
        have hnotadj : ¬ (Graph ((8, triOutEdges, 2) : DominatingSetInstance)).Adj p w := by
          rcases hw with rfl | rfl | rfl <;> rcases hp with rfl | rfl <;>
            simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges]
        rcases hdom w with hwS | ⟨u, huS, hadj⟩
        · exact Or.inl (Finset.mem_erase.mpr ⟨hwp, hwS⟩)
        · refine Or.inr ⟨u, Finset.mem_erase.mpr ⟨?_, huS⟩, hadj⟩
          rintro rfl
          exact hnotadj hadj
      rcases Finset.eq_empty_or_nonempty (S.erase p) with he | ⟨y, hy⟩
      · rcases hsub_dom 5 (Or.inl rfl) with h | ⟨u, hu, _⟩
        · simp [he] at h
        · simp [he] at hu
      · have hS' : S.erase p = {y} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hy, fun z hz => by
          by_contra hne
          have h2 : ({y, z} : Finset (Fin 8)).card ≤ (S.erase p).card :=
            Finset.card_le_card (by simp [Finset.insert_subset_iff, hy, hz])
          rw [Finset.card_pair (Ne.symm hne)] at h2
          omega⟩
        have h5 := hsub_dom 5 (Or.inl rfl)
        have h6 := hsub_dom 6 (Or.inr (Or.inl rfl))
        have h7 := hsub_dom 7 (Or.inr (Or.inr rfl))
        rw [hS'] at h5 h6 h7
        fin_cases y <;>
          simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges] at h5 h6 h7
    rcases hleaf with h3 | h4
    · exact hmiss 3 (Or.inl rfl) h3
    · exact hmiss 4 (Or.inr rfl) h4
  simp [dominatingSetBipartiteDec, hinfeas]

-- At `k = 2` (`K = 3`), the reduced triangle graph is accepted (witness `{0, 1, 3}`).
example : dominatingSetBipartiteDec (Internal.vcToDomBip (encodeKG 2 3 [true, true, true])) =
    true := by
  classical
  rw [vcToDomBip_tri2_eq]
  have hbip : (Graph ((8, triOutEdges, 3) : DominatingSetInstance)).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v : Fin 8 => if v.val < 3 ∨ v.val = 4 then 0 else 1) ?_⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges] at hab ⊢
  have hwf : WellFormed ((8, triOutEdges, 3) : DominatingSetInstance) :=
    ⟨⟨by decide, by decide⟩, hbip, by decide⟩
  have hfeas : DominatingSetFeasible ((8, triOutEdges, 3) : DominatingSetInstance) := by
    refine ⟨{0, 1, 3}, by decide, fun v => ?_⟩
    fin_cases v
    · left; simp
    · left; simp
    · right; exact ⟨3, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges]⟩
    · left; simp
    · right; exact ⟨3, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges]⟩
    · right; exact ⟨1, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges]⟩
    · right; exact ⟨0, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges]⟩
    · right; exact ⟨0, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, triOutEdges]⟩
  simp [dominatingSetBipartiteDec, hwf, hfeas]

/-! ### SAT reduction and target-decider tests -/

private def satFormula : CNF := [[(0, true), (1, false)], [(0, false), (1, true)]]

private def unsatFormula : CNF := [[(0, true)], [(0, false)]]

private theorem satFormula_satisfiable : CNFSat satFormula := by
  refine ⟨fun _ => true, ?_⟩
  intro c hc
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem unsatFormula_unsatisfiable : ¬ CNFSat unsatFormula := by
  rintro ⟨v, hv⟩
  have ht := hv [(0, true)] (by simp [unsatFormula])
  have hf := hv [(0, false)] (by simp [unsatFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
  obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
  simp_all

private theorem emptyFormula_satisfiable : CNFSat ([] : CNF) :=
  ⟨fun _ => false, fun _ hc => by cases hc⟩

private theorem emptyClause_unsatisfiable : ¬ CNFSat ([[]] : CNF) := by
  rintro ⟨v, hv⟩
  obtain ⟨_, _, hc, _⟩ := hv [] (by simp)
  cases hc

/-- The reduction distinguishes satisfiable, empty, unsatisfiable, empty-clause, and malformed SAT
inputs. -/
private theorem reduction_preserves_cases :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      dominatingSetBipartiteDec (f (encodeCNF satFormula)) = true ∧
      dominatingSetBipartiteDec (f (encodeCNF ([] : CNF))) = true ∧
      dominatingSetBipartiteDec (f (encodeCNF unsatFormula)) = false ∧
      dominatingSetBipartiteDec (f (encodeCNF ([[]] : CNF))) = false ∧
      dominatingSetBipartiteDec (f []) = false ∧
      dominatingSetBipartiteDec (f [true]) = false := by
  obtain ⟨f, hf, hcorr⟩ := satDec_polyManyOneRed_dominatingSetBipartite
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcorr]; exact (satDec_encodeCNF satFormula).mpr satFormula_satisfiable
  · rw [← hcorr]; exact (satDec_encodeCNF []).mpr emptyFormula_satisfiable
  · rw [← hcorr]
    exact Bool.eq_false_iff.mpr fun h =>
      unsatFormula_unsatisfiable ((satDec_encodeCNF unsatFormula).mp h)
  · rw [← hcorr]
    exact Bool.eq_false_iff.mpr fun h =>
      emptyClause_unsatisfiable ((satDec_encodeCNF [[]]).mp h)
  · rw [← hcorr]; exact satDec_of_decodeCNF_eq_none rfl
  · rw [← hcorr]; exact satDec_of_decodeCNF_eq_none rfl

/-- The empty graph with bound `K = 1` is well formed, bipartite, and feasible. -/
example : dominatingSetBipartiteDec
    (bitEncode ((0, [], 1) : DominatingSetInstance)) = true := by
  classical
  have hwf : WellFormed ((0, [], 1) : DominatingSetInstance) :=
    ⟨⟨by decide, fun _ h => by cases h⟩,
      ⟨SimpleGraph.Coloring.mk (fun v => Fin.elim0 v) fun {a} => Fin.elim0 a⟩, by decide⟩
  have hfeas : DominatingSetFeasible ((0, [], 1) : DominatingSetInstance) :=
    ⟨∅, by simp, fun v => Fin.elim0 v⟩
  simp [dominatingSetBipartiteDec, hwf, hfeas]

/-- A triangle `K₃` is not bipartite and is rejected even with `K = 1`. -/
example : dominatingSetBipartiteDec
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 1) : DominatingSetInstance)) = false := by
  classical
  have hnotBip : ¬ (Graph ((3, [(0, 1), (1, 2), (0, 2)], 1) :
      DominatingSetInstance)).IsBipartite := by
    rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    have h12 : c 1 ≠ c 2 := c.valid (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    have h02 : c 0 ≠ c 2 := c.valid (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    omega
  simp [dominatingSetBipartiteDec, WellFormed, hnotBip]

/-- The path `P₄` is bipartite and has domination number 2: rejected at `K = 1`, accepted at
`K = 2`. -/
private def p4Edges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3)]

private theorem p4_isBipartite (K : ℕ) :
    (Graph ((4, p4Edges, K) : DominatingSetInstance)).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v : Fin 4 => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro a b hab
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    p4Edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
  rcases hab.2 with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    intro h <;> have hv := congrArg Fin.val h <;> dsimp at hv <;> omega

example : dominatingSetBipartiteDec
    (bitEncode ((4, p4Edges, 1) : DominatingSetInstance)) = false := by
  classical
  have hinfeas : ¬ DominatingSetFeasible ((4, p4Edges, 1) : DominatingSetInstance) := by
    rintro ⟨S, hScard, hdom⟩
    have h1 : S.card ≤ 1 := hScard
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
    · rcases hdom 0 with h | ⟨u, hu, _⟩
      · simp at h
      · simp at hu
    · have hS : S = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => by
        by_contra hne
        have h2 : ({x, y} : Finset (Fin 4)).card ≤ S.card :=
          Finset.card_le_card (by simp [Finset.insert_subset_iff, hx, hy])
        rw [Finset.card_pair (Ne.symm hne)] at h2
        omega⟩
      subst hS
      have h0 := hdom 0
      have h3 := hdom 3
      fin_cases x <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph, p4Edges] at h0 h3
  simp [dominatingSetBipartiteDec, hinfeas]

example : dominatingSetBipartiteDec
    (bitEncode ((4, p4Edges, 2) : DominatingSetInstance)) = true := by
  classical
  have hwf : WellFormed ((4, p4Edges, 2) : DominatingSetInstance) :=
    ⟨⟨by decide, by decide⟩, p4_isBipartite 2, by decide⟩
  have hfeas : DominatingSetFeasible ((4, p4Edges, 2) : DominatingSetInstance) := by
    refine ⟨{1, 2}, by decide, fun v => ?_⟩
    fin_cases v
    · right; exact ⟨1, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, p4Edges]⟩
    · left; simp
    · left; simp
    · right; exact ⟨2, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, p4Edges]⟩
  simp [dominatingSetBipartiteDec, hwf, hfeas]

end CSLibExtTest.Complexity.NPComplete.DominatingSetBipartiteHardness
