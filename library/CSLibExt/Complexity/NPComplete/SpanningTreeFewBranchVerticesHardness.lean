/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SpanningTreeFewBranchVerticesDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# SAT reduces to SPANNING TREE WITH AT MOST K BRANCH VERTICES

The reduction uses undirected Hamiltonian path and the bound `K = 0`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices

open SimpleGraph HamiltonianPathUndirected

private theorem exists_hamiltonian_of_degree_le_two {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hc : G.Connected) (hd : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian := by
  have := hc.nonempty
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨u, v, p, hp.isHamiltonian_of_mem fun w => ?_⟩
  by_contra hw
  -- Follow a walk to the missing vertex until it first leaves the path.
  obtain ⟨q⟩ := hc u w
  obtain ⟨⟨⟨x, y⟩, hxy⟩, -, hx, hy⟩ :=
    q.exists_boundary_dart {z | z ∈ p.support} p.start_mem_support hw
  change x ∈ p.support at hx
  change y ∉ p.support at hy
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  -- At either endpoint the extra edge would extend the path.
  by_cases h0 : i = 0
  · rw [h0, Walk.getVert_zero] at hxy
    exact (Nat.not_succ_le_self _) (hmax _ _ (.cons hxy.symm p) (hp.cons hy))
  rcases hi.eq_or_lt with rfl | hi
  · rw [Walk.getVert_length] at hxy
    have h := hmax _ _ _ (hp.concat hy hxy)
    simp at h
  -- An internal vertex already has two neighbours on the path.
  have heq : p.toSubgraph.neighborSet (p.getVert i) = G.neighborSet (p.getVert i) := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset _)
    rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two h0 hi]
    exact hd _
  have h : p.toSubgraph.Adj (p.getVert i) y := by
    change y ∈ p.toSubgraph.neighborSet (p.getVert i)
    rw [heq]
    exact hxy
  exact hy (p.mem_verts_toSubgraph.mp h.snd_mem)

private theorem feasible_zero_iff (n : ℕ) (es : List (ℕ × ℕ)) :
    SpanningTreeFewBranchVerticesFeasible (n, es, 0) ↔
      0 < n ∧ HamiltonianPathUndirectedFeasible (n, es) := by
  classical
  simp only [SpanningTreeFewBranchVerticesFeasible, Nat.le_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, forall_const, not_lt, ← ncard_neighborSet]
  constructor
  · rintro ⟨T, hT, ht, hd⟩
    obtain ⟨u, v, p, hp⟩ := exists_hamiltonian_of_degree_le_two ht.connected hd
    refine ⟨Fin.pos_iff_nonempty.mpr ht.connected.nonempty, p.support, hp.isPath.support_nodup,
      ?_, hp.mem_support, fun j hj => hT (List.isChain_iff_getElem.mp p.isChain_adj_support j hj)⟩
    rw [Walk.length_support, hp.length_add_one_eq, Fintype.card_fin]
  · rintro ⟨hn, p, hd, hl, hm, ha⟩
    -- Relabel the standard path graph by the entries of the Hamiltonian path.
    let e : Fin p.length ≃ Fin n := Equiv.ofBijective p.get
      ⟨List.nodup_iff_injective_get.mp hd, fun x => List.mem_iff_get.mp (hm x)⟩
    refine ⟨(pathGraph p.length).map e, map_le_iff_le_comap (f := e.toEmbedding) |>.mpr ?_,
      (Iso.map e _).isTree_iff.mp (isTree_pathGraph.mpr (by rw [hl]; exact hn.ne')), ?_⟩
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      change (HamiltonianPathUndirected.Graph (n, es)).Adj p[i] p[j]
      rcases pathGraph_adj.mp hij with hij | hij <;> dsimp only at hij
      · subst j; exact ha i hj
      · subst i; exact (ha j hi).symm
    · intro v
      obtain ⟨i, rfl⟩ := e.surjective v
      rw [ncard_neighborSet]
      refine ((Iso.map e (pathGraph p.length)).degree_eq i).trans_le ?_
      generalize p.length = m at i ⊢
      by_cases h : 3 ≤ m
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
        exact (degree_le_of_le pathGraph_le_cycleGraph).trans cycleGraph_degree_three_le.le
      · have hlt := (pathGraph m).degree_lt_card_verts i
        rw [Fintype.card_fin] at hlt
        omega

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyUndelimitIsSome)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

/-- **SAT reduces to SPANNING TREE WITH AT MOST K BRANCH VERTICES.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Gargano, Hammar, Hell, Stacho and Vaccaro (2004). -/
public theorem satDec_polyManyOneRed_spanningTreeFewBranchVertices :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec spanningTreeFewBranchVerticesDec := by
  classical
  -- Keep both raw fields, framing the edge list before the new bound. A truncated first
  -- frame must not become valid when the second delimiter is added.
  refine Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_hamiltonianPathUndirected
    ⟨_, polyIte polyUndelimitIsSome
      (polyPack polyFirstFrame (polyPack polyAfterFrame (polyConst (bitEncode (0 : ℕ)))))
      (polyConst []), fun x => ?_⟩
  unfold hamiltonianPathUndirectedDec spanningTreeFewBranchVerticesDec
  cases h : undelimit x with
  | none =>
    simp only [bitDecode_prod_eq, h, Option.isSome_none, Bool.false_eq_true, ite_false]
    rfl
  | some pr =>
    obtain ⟨a, b⟩ := pr
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h]
    simp only [undelimit_delimit, Option.isSome_some, ite_true, firstFrame_delimit,
      afterFrame_delimit, bitDecode_prod_eq, Option.bind_some, bitDecode_bitEncode]
    cases bitDecode (α := ℕ) a with
    | none => rfl
    | some n =>
      cases bitDecode (α := List (ℕ × ℕ)) b with
      | none => rfl
      | some es =>
        simp only [Option.bind_some, Option.map_some]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, feasible_zero_iff]
        exact ⟨fun ⟨⟨hn, hw⟩, hp⟩ => ⟨hw, hn, hp⟩, fun ⟨hw, hn, hp⟩ => ⟨⟨hn, hw⟩, hp⟩⟩

end MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices
