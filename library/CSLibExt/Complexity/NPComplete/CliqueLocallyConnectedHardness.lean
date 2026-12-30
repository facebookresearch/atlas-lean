/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueLocallyConnectedDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# SAT reduces to CLIQUE on locally connected graphs

Karp's reduction turns a CNF formula into a graph and a clique size `k`. We add two vertices,
adjacent to each other and to every vertex of Karp's graph, and ask for a clique of size `k + 2`.

* Every neighbourhood of the new graph contains one of the two added vertices, which is adjacent
  to the rest of that neighbourhood. So the new graph is locally connected, even when Karp's graph
  is not connected; adding a single vertex would need a connected graph.
* The added vertices extend every clique of Karp's graph, and removing them from a clique loses at
  most two vertices. So the new graph has a clique of at least `k + 2` vertices exactly when Karp's
  graph has a clique of `k` vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueLocallyConnected

open CliqueClawFree (CliqueClawFreeFeasible)
open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect
open Cslib.Complexity.PolynomialEncoding StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Two universal vertices -/

private theorem locallyConnected_of_isUniversal {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (ha : G.IsUniversal a) (hb : G.IsUniversal b) (v : V) :
    (G.induce (G.neighborSet v)).Connected := by
  obtain ⟨u, hu, huv⟩ : ∃ u, G.IsUniversal u ∧ u ≠ v := by
    by_cases h : a = v
    · exact ⟨b, hb, fun e => hab (h.trans e.symm)⟩
    · exact ⟨a, ha, h⟩
  exact .of_isUniversal (v := ⟨u, (hu huv).symm⟩) fun w hw => hu fun e => hw (Subtype.ext e)

section Graph

variable {k n : ℕ} {f : ℕ × ℕ → Bool}

-- Adjacency in the new graph, from the adjacency `f` in the old one: the added vertices are `0`
-- and `1`, and the old vertex `v` becomes `v + 2`.
private def addTwo (f : ℕ × ℕ → Bool) (e : ℕ × ℕ) : Bool := decide (e.1 < 2) || f (e.1 - 2, e.2 - 2)

private abbrev newEdges (n : ℕ) (f : ℕ × ℕ → Bool) : List (ℕ × ℕ) :=
  edgesOfBits (n + 2) ((pairs (n + 2)).map (addTwo f))

private abbrev newGraph (n : ℕ) (f : ℕ × ℕ → Bool) : SimpleGraph (Fin (n + 2)) :=
  edgeGraph (n + 2) (newEdges n f)

private theorem newGraph_adj {a b : Fin (n + 2)} (h : a < b) :
    (newGraph n f).Adj a b ↔ addTwo f (a, b) = true := by
  have hr : (b.val, a.val) ∉ newEdges n f := fun hm => h.not_gt (edge_increasing hm).1
  rw [newGraph, edgeGraph, SimpleGraph.fromRel_adj, mem_edges (List.length_map _) h b.isLt,
    adjBits_map_pairs _ h b.isLt]
  simp [h.ne, hr]

private theorem isUniversal_added {a : Fin (n + 2)} (ha : a.val < 2) :
    (newGraph n f).IsUniversal a := by
  intro b hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact (newGraph_adj h).mpr (by simp [addTwo, ha])
  · exact ((newGraph_adj h).mpr (by simp [addTwo, (show b.val < a.val from h).trans ha])).symm

private theorem old_adj (i j : Fin n) :
    (newGraph n f).Adj (Fin.addNatEmb 2 i) (Fin.addNatEmb 2 j) ↔
      (toGraph n ((pairs n).map f)).Adj i j := by
  wlog h : i < j generalizing i j
  · rcases eq_or_lt_of_le (not_lt.mp h) with rfl | h
    · simp only [SimpleGraph.irrefl]
    · rw [SimpleGraph.adj_comm, this j i h, SimpleGraph.adj_comm]
  rw [newGraph_adj (by simpa using h)]
  simp [toGraph, addTwo, h.ne, adjBits_map_pairs f h j.isLt]

private theorem feasible_iff :
    CliqueClawFreeFeasible (n + 2, newEdges n f, k + 2) ↔
      ∃ s, (toGraph n ((pairs n).map f)).IsNClique k s := by
  change (∃ t : Finset (Fin (n + 2)), k + 2 ≤ t.card ∧ (newGraph n f).IsClique t) ↔ _
  constructor
  · rintro ⟨t, ht, hc⟩
    have hold : t \ {0, 1} ⊆ Finset.univ.map (Fin.addNatEmb 2) := by
      rintro ⟨_ | _ | i, hi⟩ hv
      · simp at hv
      · simp at hv
      · exact Finset.mem_map.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, rfl⟩
    obtain ⟨r, hr, hk⟩ := Finset.exists_subset_card_eq (s := t \ {0, 1}) (n := k) (by
      have h₁ := Finset.le_card_sdiff {0, 1} t
      have h₂ := Finset.card_le_two (a := (0 : Fin (n + 2))) (b := 1)
      omega)
    obtain ⟨s, -, rfl⟩ := Finset.subset_map_iff.mp (hr.trans hold)
    refine ⟨s, fun i hi j hj hij => (old_adj i j).mp ?_, by simpa using hk⟩
    have mem {i : Fin n} (hi : i ∈ s) : Fin.addNatEmb 2 i ∈ t :=
      (Finset.mem_sdiff.mp (hr (Finset.mem_map_of_mem _ hi))).1
    exact hc (mem hi) (mem hj) ((Fin.addNatEmb 2).injective.ne hij)
  · rintro ⟨s, hs⟩
    have h₀ : (newGraph n f).IsNClique k (s.map (Fin.addNatEmb 2)) :=
      hs.map.mono (SimpleGraph.map_le_iff_le_comap.mpr fun i j h => (old_adj i j).mpr h)
    have h₁ := h₀.insert (a := 1) fun b hb => isUniversal_added (by simp) (by
      rintro rfl; simp [Fin.ext_iff] at hb)
    have h₂ := h₁.insert (a := 0) fun b hb => isUniversal_added (by simp) (by
      rintro rfl; simp [Fin.ext_iff] at hb)
    exact ⟨_, h₂.card_eq.ge, h₂.isClique⟩

end Graph

/-! ### The map on bit strings -/

-- Block `i` of `1^k 0 1^n 0 bits`, counting from `0`. The state `j` is the block being read.
private def blockStep (i j : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  (if b || j == 2 then j else j + 1, if j == i && (b || j == 2) then [b] else [])

private def block (i : Fin 3) : List Bool → List Bool := scan (blockStep i) (fun _ => []) 0

private theorem block_encodeKG (i : Fin 3) (k n : ℕ) (bits : List Bool) :
    block i (encodeKG k n bits) = ![List.replicate k true, List.replicate n true, bits] i := by
  have unary (j : Fin 3) (hj : j ≠ 2) (m : ℕ) (r : List Bool) :
      scan (blockStep i) (fun _ => []) j (List.replicate m true ++ false :: r) =
        (if j = i then List.replicate m true else []) ++
          scan (blockStep i) (fun _ => []) (j + 1) r := by
    induction m with
    | zero => simp [scan, blockStep, hj]
    | succ m ih => by_cases h : j = i <;> simp_all [List.replicate_succ, scan, blockStep]
  have last : scan (blockStep i) (fun _ => []) 2 bits = if 2 = i then bits else [] := by
    induction bits with
    | nil => simp [scan]
    | cons b bits ih => by_cases h : 2 = i <;> simp_all [scan, blockStep]
  rw [block, encodeKG, unary 0 (by decide), zero_add, unary 1 (by decide),
    show (1 : Fin 3) + 1 = 2 from rfl, last]
  fin_cases i <;> simp

-- The pair bits of the new graph start with those of the added vertices, all of them ones.
private def extend (x : List Bool) : List Bool :=
  block 0 x ++ ([true, true, false] ++ (block 1 x ++ ([true, true, false, true] ++
    (block 1 x ++ (block 1 x ++ block 2 x)))))

private theorem extend_encodeKG (k n : ℕ) (f : ℕ × ℕ → Bool) :
    extend (encodeKG k n ((pairs n).map f)) =
      encodeKG (k + 2) (n + 2) ((pairs (n + 2)).map (addTwo f)) := by
  simp only [extend, block_encodeKG, KGVerify.pairs_succ]
  simp [encodeKG, List.replicate_succ', addTwo, Function.comp_def]

private theorem polyExtend : IsPolyTime extend := by
  have h (i : Fin 3) : IsPolyTime (block i) := polyScan _ _ _
  exact polyAppend (h 0) <| polyAppend (polyConst _) <| polyAppend (h 1) <|
    polyAppend (polyConst _) <| polyAppend (h 1) <| polyAppend (h 1) (h 2)

-- `cliqueToDensest` writes a vertex count, an edge list, a clique size and a number of edges, which
-- is not needed here.
private theorem polyDropLast :
    PolyRaw fun i : ℕ × List (ℕ × ℕ) × ℕ × ℕ => (i.1, i.2.1, i.2.2.1) :=
  .pair .fst (.pair (PolyRaw.snd.comp .fst) (PolyRaw.snd.comp (PolyRaw.snd.comp .fst)))

private theorem cliqueDec_eq (k n : ℕ) (f : ℕ × ℕ → Bool) :
    cliqueDec (encodeKG k n ((pairs n).map f)) =
      cliqueLocallyConnectedDec (bitEncode (n + 2, newEdges n f, k + 2)) := by
  rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true]
  simp only [List.length_map, true_and, cliqueLocallyConnectedDec, bitDecode_bitEncode,
    decide_eq_true_eq, feasible_iff]
  refine ⟨fun ⟨s, hs⟩ => ⟨⟨wellFormed_edges (n + 2) 0 _, ?_, Nat.succ_pos _, ?_⟩, s, hs⟩, And.right⟩
  · exact locallyConnected_of_isUniversal (a := 0) (b := 1) (by simp)
      (isUniversal_added (by simp)) (isUniversal_added (by simp))
  · simpa [hs.card_eq] using s.card_le_univ

/-- **SAT reduces to CLIQUE on locally connected graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: ISGCI (`gc_932`, note `ref_1506`); Garey and Johnson
(1979), [GT19] (parent problem). -/
public theorem satDec_polyManyOneRed_cliqueLocallyConnected :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cliqueLocallyConnectedDec := by
  obtain ⟨g, hg, hq⟩ := polyDropLast
  refine ⟨g ∘ cliqueToDensest ∘ extend ∘ reduceClique, isPolyTime_reduceClique.comp <|
    polyExtend.comp <| CliqueReduction.isPolyTime_cliqueToDensest.comp hg, fun x => ?_⟩
  obtain ⟨k, n, f, h⟩ : ∃ k n f, reduceClique x = encodeKG k n ((pairs n).map f) := by
    unfold reduceClique
    cases Cslib.CookLevin.decodeCNF x with
    | none => exact ⟨1, 0, fun _ => false, rfl⟩
    | some φ => exact ⟨φ.length, (occs φ).length, _, rfl⟩
  simp only [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, h, extend_encodeKG,
    cliqueToDensest, decodeKG_encodeKG, List.length_map, ite_true, hq]
  exact cliqueDec_eq k n f

end MetaMathlibExt.Complexity.NPComplete.CliqueLocallyConnected
