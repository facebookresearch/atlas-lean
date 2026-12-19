/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.HamPath
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitComparabilityDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.Karp.HamPathEmitSpec
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to HAMILTONIAN CIRCUIT on comparability graphs

This module proves that SAT has a polynomial-time many-one reduction to HAMILTONIAN CIRCUIT on
comparability graphs (`satDec_polyManyOneRed_hamiltonianCircuitComparability`).

The reduction composes the library's SAT-to-HAMPATH map (`Cslib.Complexity.Karp.reduceHam`,
following Sipser's Theorem 7.46) with a polynomial-time map `reduceComp` from directed Hamiltonian
path instances `(s, t, n, es)` to undirected bipartite Hamiltonian circuit instances on `4n + 2`
vertices (derived here):

* Each vertex `v < n` splits into a 4-vertex path `4v - (4v + 1) - (4v + 2) - (4v + 3)`.
* Two bridge vertices `4n` and `4n + 1` form the path `(4t + 3) - 4n - (4n + 1) - 4s`.
* Each directed arc `(u, v)` becomes the undirected edge `{4v, 4u + 3}`.

Every edge connects an even vertex to an odd vertex, so orienting every edge from even to odd gives
a strict partial order whose comparable pairs are precisely the edges of the graph; thus the graph
is always a comparability graph. The degree-2 vertices `4v + 1`, `4v + 2`, `4n` and `4n + 1` force
any Hamiltonian cycle to traverse every 4-vertex path and the bridge coherently: fixing the start
vertex at `4n` and the first step to `4n + 1` reads off a directed Hamiltonian path from `s` to
`t`, and conversely any such path expands to a Hamiltonian cycle. Hence the constructed graph has a
Hamiltonian cycle if and only if the input digraph has a directed Hamiltonian path from `s` to `t`.

Polynomial time: the second map extracts `s`, `t`, `n` and `es` by finite-state scans
(`Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan`), enumerates six unary copies of each
vertex `0, ..., n - 1` by a 5-stack Boolean machine (`Cslib.Complexity.Host.isPolyTime_reduction`),
converts unary sequences to framed binary natural numbers by bounded iteration of a finite-state
scan (`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`), and emits the canonical edge encodings
by a single parameterized finite-state scan.

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT, comment on bipartite
  graphs (not read; unverified).
* M. S. Krishnamoorthy, "An NP-hard problem in bipartite graphs", ACM SIGACT News 7(1) (1975), 26,
  doi:10.1145/990518.990521 (not read; unverified).
* D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6(3) (1985),
  434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (not read; unverified).
* H. Müller, "Hamiltonian circuits in chordal bipartite graphs", Discrete Mathematics 156 (1996),
  291-298, doi:10.1016/0012-365X(95)00057-4 (not read; unverified).
-/

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.Path Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyAppend polyDelimit polyField
  field field_delimit)
open Cslib.Complexity.DenseSAT.Converter (delimit_eq bitEncode_cons bitEncode_eq_flatMap
  length_bitEncode_list)
open Cslib.Complexity.ClosestBinarySucc (incBits incBits_encodeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Turing Function MetaMathlibExt.TM2Program

/-! ### Graph construction and well-formedness -/

@[expose] public def bridgeEdges (s t n : ℕ) : List (ℕ × ℕ) :=
  [(4 * n, 4 * t + 3), (4 * n, 4 * n + 1), (4 * s, 4 * n + 1)]

@[expose] public def internalEdges (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).reverse.flatMap fun v =>
    [(4 * v, 4 * v + 1), (4 * v + 2, 4 * v + 1), (4 * v + 2, 4 * v + 3)]

@[expose] public def arcEdges (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.reverse.map fun e => (4 * e.2, 4 * e.1 + 3)

@[expose] public def compEdges (s t n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  bridgeEdges s t n ++ internalEdges n ++ arcEdges es

public abbrev compInst (s t n : ℕ) (es : List (ℕ × ℕ)) :
    HamiltonianCycleUndirectedInstance :=
  (4 * n + 2, compEdges s t n es)

private theorem mem_internalEdges_iff {n : ℕ} {e : ℕ × ℕ} :
    e ∈ internalEdges n ↔ ∃ v < n,
      e = (4 * v, 4 * v + 1) ∨ e = (4 * v + 2, 4 * v + 1) ∨ e = (4 * v + 2, 4 * v + 3) := by
  simp only [internalEdges, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]

private theorem mem_arcEdges_iff {es : List (ℕ × ℕ)} {e : ℕ × ℕ} :
    e ∈ arcEdges es ↔ ∃ p ∈ es, (4 * p.2, 4 * p.1 + 3) = e := by
  simp only [arcEdges, List.mem_map, List.mem_reverse]

private theorem mem_compEdges_parity {s t n : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (he : e ∈ compEdges s t n es) : e.1 % 2 = 0 ∧ e.2 % 2 = 1 := by
  simp only [compEdges, List.mem_append, bridgeEdges, List.mem_cons, List.not_mem_nil, or_false,
    mem_internalEdges_iff, mem_arcEdges_iff] at he
  rcases he with ((rfl | rfl | rfl) | ⟨v, -, rfl | rfl | rfl⟩) | ⟨p, -, rfl⟩ <;> omega

private theorem mem_compEdges_lt {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {e : ℕ × ℕ} (he : e ∈ compEdges s t n es) :
    e.1 < 4 * n + 2 ∧ e.2 < 4 * n + 2 := by
  simp only [compEdges, List.mem_append, bridgeEdges, List.mem_cons, List.not_mem_nil, or_false,
    mem_internalEdges_iff, mem_arcEdges_iff] at he
  rcases he with ((rfl | rfl | rfl) | ⟨v, hv, rfl | rfl | rfl⟩) | ⟨p, hp, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := hes p hp; omega

private theorem nodup_compEdges {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n)
    (hnd : es.Nodup) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : (compEdges s t n es).Nodup := by
  have hB : (bridgeEdges s t n).Nodup := by
    simp only [bridgeEdges, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega, fun h => by omega⟩
  have hI : (internalEdges n).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun v _ => ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨by rintro (h | h) <;> omega, fun h => by omega⟩
    · refine List.Pairwise.imp_of_mem (fun {u v} _ _ huv => ?_)
        (List.nodup_reverse.2 List.nodup_range)
      intro e heu hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heu hev
      rcases heu with rfl | rfl | rfl <;> rcases hev with h | h | h <;>
        simp only [Prod.mk.injEq] at h <;> omega
  have hA : (arcEdges es).Nodup := by
    refine (List.nodup_reverse.2 hnd).map ?_
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hBI : ∀ e ∈ bridgeEdges s t n, e ∉ internalEdges n := by
    intro e heB heI
    simp only [bridgeEdges, List.mem_cons, List.not_mem_nil, or_false] at heB
    rw [mem_internalEdges_iff] at heI
    obtain ⟨v, hv, h⟩ := heI
    rcases heB with rfl | rfl | rfl <;> rcases h with h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> omega
  have hBA : ∀ e ∈ bridgeEdges s t n, e ∉ arcEdges es := by
    intro e heB heA
    simp only [bridgeEdges, List.mem_cons, List.not_mem_nil, or_false] at heB
    rw [mem_arcEdges_iff] at heA
    obtain ⟨p, hp, rfl⟩ := heA
    have := hes p hp
    rcases heB with h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
  have hIA : ∀ e ∈ internalEdges n, e ∉ arcEdges es := by
    intro e heI heA
    rw [mem_internalEdges_iff] at heI
    rw [mem_arcEdges_iff] at heA
    obtain ⟨v, -, h⟩ := heI
    obtain ⟨p, -, rfl⟩ := heA
    rcases h with h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hB, hI, fun a ha b hb hab =>
      hBI a ha (hab ▸ hb)⟩, hA, fun a ha b hb hab => ?_⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact hBA a ha (hab ▸ hb)
  · exact hIA a ha (hab ▸ hb)

private theorem compInst_isComparabilityGraph (s t n : ℕ) (es : List (ℕ × ℕ)) :
    ComparabilityGraphSandwich.IsComparabilityGraph (Graph (compInst s t n es)) := by
  let G := Graph (compInst s t n es)
  let r : Fin (4 * n + 2) → Fin (4 * n + 2) → Prop := fun u v =>
    u.val % 2 = 0 ∧ v.val % 2 = 1 ∧ G.Adj u v
  refine ⟨r, { irrefl := fun _ h => by omega, trans := fun _ _ _ h₁ h₂ => by omega }, fun u v => ?_⟩
  constructor
  · intro huv
    have hadj : (u.val, v.val) ∈ compEdges s t n es ∨ (v.val, u.val) ∈ compEdges s t n es :=
      (SimpleGraph.fromRel_adj _ u v).1 huv |>.2
    rcases hadj with h | h
    · obtain ⟨hu, hv⟩ := mem_compEdges_parity h
      exact Or.inl ⟨hu, hv, huv⟩
    · obtain ⟨hv, hu⟩ := mem_compEdges_parity h
      exact Or.inr ⟨hv, hu, huv.symm⟩
  · rintro (⟨-, -, huv⟩ | ⟨-, -, hvu⟩)
    · exact huv
    · exact hvu.symm

private theorem compInst_wellFormed {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n)
    (hnd : es.Nodup) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (compInst s t n es) := by
  refine ⟨⟨by change 0 < 4 * n + 2; omega, nodup_compEdges hs hnd hes, fun e he => ?_⟩,
    compInst_isComparabilityGraph s t n es⟩
  obtain ⟨h1, h2⟩ := mem_compEdges_lt hs ht hes he
  obtain ⟨hp1, hp2⟩ := mem_compEdges_parity he
  refine ⟨h1, h2, by omega, fun hrev => ?_⟩
  obtain ⟨hr1, -⟩ := mem_compEdges_parity hrev
  omega

/-! ### Adjacency characterization in the constructed graph -/

private theorem graph_adj_iff {s t n : ℕ} {es : List (ℕ × ℕ)} {x y : Fin (4 * n + 2)} :
    (Graph (compInst s t n es)).Adj x y ↔
      (x.val, y.val) ∈ compEdges s t n es ∨ (y.val, x.val) ∈ compEdges s t n es := by
  change (SimpleGraph.fromRel fun i j : Fin (4 * n + 2) =>
    ((i : ℕ), (j : ℕ)) ∈ compEdges s t n es).Adj x y ↔ _
  rw [SimpleGraph.fromRel_adj]
  constructor
  · exact And.right
  · intro h
    refine ⟨fun hxy => ?_, h⟩
    rcases h with h | h <;> obtain ⟨h1, h2⟩ := mem_compEdges_parity h <;>
      rw [hxy] at h1 <;> omega

private theorem adj_internal_1 {s t n : ℕ} {es : List (ℕ × ℕ)} {v : ℕ} (hv : v < n)
    (y : Fin (4 * n + 2)) :
    (Graph (compInst s t n es)).Adj (⟨4 * v + 1, by omega⟩ : Fin (4 * n + 2)) y ↔
      y.val = 4 * v ∨ y.val = 4 * v + 2 := by
  rw [graph_adj_iff]
  simp only [compEdges, List.mem_append, bridgeEdges, List.mem_cons, List.not_mem_nil, or_false,
    mem_internalEdges_iff, mem_arcEdges_iff, Prod.mk.injEq]
  constructor
  · rintro ((((h | h | h) | ⟨w, -, h | h | h⟩) | ⟨p, -, h⟩) |
      (((h | h | h) | ⟨w, -, h | h | h⟩) | ⟨p, -, h⟩))
    all_goals omega
  · rintro (hy | hy)
    · exact Or.inr (Or.inl (Or.inr ⟨v, hv, Or.inl ⟨hy, rfl⟩⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨v, hv, Or.inr (Or.inl ⟨hy, rfl⟩)⟩))

private theorem adj_internal_2 {s t n : ℕ} {es : List (ℕ × ℕ)} {v : ℕ} (hv : v < n)
    (y : Fin (4 * n + 2)) :
    (Graph (compInst s t n es)).Adj (⟨4 * v + 2, by omega⟩ : Fin (4 * n + 2)) y ↔
      y.val = 4 * v + 1 ∨ y.val = 4 * v + 3 := by
  rw [graph_adj_iff]
  simp only [compEdges, List.mem_append, bridgeEdges, List.mem_cons, List.not_mem_nil, or_false,
    mem_internalEdges_iff, mem_arcEdges_iff, Prod.mk.injEq]
  constructor
  · rintro ((((h | h | h) | ⟨w, -, h | h | h⟩) | ⟨p, -, h⟩) |
      (((h | h | h) | ⟨w, -, h | h | h⟩) | ⟨p, -, h⟩))
    all_goals omega
  · rintro (hy | hy)
    · exact Or.inl (Or.inl (Or.inr ⟨v, hv, Or.inr (Or.inl ⟨rfl, hy⟩)⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨v, hv, Or.inr (Or.inr ⟨rfl, hy⟩)⟩))

private theorem adj_b0 {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (y : Fin (4 * n + 2)) :
    (Graph (compInst s t n es)).Adj (⟨4 * n, by omega⟩ : Fin (4 * n + 2)) y ↔
      y.val = 4 * t + 3 ∨ y.val = 4 * n + 1 := by
  rw [graph_adj_iff]
  simp only [compEdges, List.mem_append, bridgeEdges, List.mem_cons, List.not_mem_nil, or_false,
    mem_internalEdges_iff, mem_arcEdges_iff, Prod.mk.injEq]
  constructor
  · rintro ((((h | h | h) | ⟨w, hw, h | h | h⟩) | ⟨p, hp, h⟩) |
      (((h | h | h) | ⟨w, hw, h | h | h⟩) | ⟨p, hp, h⟩))
    · exact Or.inl h.2
    · exact Or.inr h.2
    · omega
    · omega
    · omega
    · omega
    · have := hes p hp; omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro (hy | hy)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨trivial, hy⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨trivial, hy⟩))))

private theorem adj_b1 {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (y : Fin (4 * n + 2)) :
    (Graph (compInst s t n es)).Adj (⟨4 * n + 1, by omega⟩ : Fin (4 * n + 2)) y ↔
      y.val = 4 * n ∨ y.val = 4 * s := by
  rw [graph_adj_iff]
  simp only [compEdges, List.mem_append, bridgeEdges, List.mem_cons, List.not_mem_nil, or_false,
    mem_internalEdges_iff, mem_arcEdges_iff, Prod.mk.injEq]
  constructor
  · rintro ((((h | h | h) | ⟨w, hw, h | h | h⟩) | ⟨p, hp, h⟩) |
      (((h | h | h) | ⟨w, hw, h | h | h⟩) | ⟨p, hp, h⟩))
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact Or.inl h.1
    · exact Or.inr h.1
    · omega
    · omega
    · omega
    · have := hes p hp; omega
  · rintro (hy | hy)
    · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl ⟨hy, trivial⟩))))
    · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr ⟨hy, trivial⟩))))

private theorem adj_out {s t n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {u : ℕ} (hu : u < n) (y : Fin (4 * n + 2))
    (hadj : (Graph (compInst s t n es)).Adj (⟨4 * u + 3, by omega⟩ : Fin (4 * n + 2)) y)
    (h2 : y.val ≠ 4 * u + 2) (hb : y.val ≠ 4 * n) :
    ∃ v < n, y.val = 4 * v ∧ (u, v) ∈ es := by
  rw [graph_adj_iff] at hadj
  simp only [compEdges, List.mem_append, bridgeEdges, List.mem_cons, List.not_mem_nil, or_false,
    mem_internalEdges_iff, mem_arcEdges_iff, Prod.mk.injEq] at hadj
  rcases hadj with ((((h | h | h) | ⟨w, -, h | h | h⟩) | ⟨p, -, h⟩) |
      (((h | h | h) | ⟨w, -, h | h | h⟩) | ⟨⟨a, b⟩, hp, h1, h2'⟩))
  all_goals try omega
  have hlt := hes (a, b) hp
  exact ⟨b, hlt.2, h1.symm, by rwa [show u = a by omega]⟩

/-! ### Forward direction: Hamiltonian path gives Hamiltonian cycle -/

private def toFin (n k : ℕ) : Fin (4 * n + 2) :=
  ⟨k % (4 * n + 2), Nat.mod_lt _ (by omega)⟩

private theorem toFin_val {n k : ℕ} (hk : k < 4 * n + 2) : (toFin n k).val = k :=
  Nat.mod_eq_of_lt hk

private def vBlock (n v : ℕ) : List (Fin (4 * n + 2)) :=
  [toFin n (4 * v), toFin n (4 * v + 1), toFin n (4 * v + 2), toFin n (4 * v + 3)]

private theorem isChain_vBlock {s t n : ℕ} {es : List (ℕ × ℕ)} {v : ℕ} (hv : v < n) :
    (vBlock n v).IsChain (Graph (compInst s t n es)).Adj := by
  have h01 : (Graph (compInst s t n es)).Adj (toFin n (4 * v)) (toFin n (4 * v + 1)) := by
    rw [graph_adj_iff, toFin_val (by omega), toFin_val (by omega)]
    exact Or.inl (List.mem_append_left _ (List.mem_append_right _
      (mem_internalEdges_iff.2 ⟨v, hv, Or.inl rfl⟩)))
  have h12 : (Graph (compInst s t n es)).Adj (toFin n (4 * v + 1)) (toFin n (4 * v + 2)) := by
    rw [graph_adj_iff, toFin_val (by omega), toFin_val (by omega)]
    exact Or.inr (List.mem_append_left _ (List.mem_append_right _
      (mem_internalEdges_iff.2 ⟨v, hv, Or.inr (Or.inl rfl)⟩)))
  have h23 : (Graph (compInst s t n es)).Adj (toFin n (4 * v + 2)) (toFin n (4 * v + 3)) := by
    rw [graph_adj_iff, toFin_val (by omega), toFin_val (by omega)]
    exact Or.inl (List.mem_append_left _ (List.mem_append_right _
      (mem_internalEdges_iff.2 ⟨v, hv, Or.inr (Or.inr rfl)⟩)))
  exact .cons_cons h01 (.cons_cons h12 (.cons_cons h23 (.singleton _)))

private theorem isChain_flatMap_vBlock {s t n : ℕ} {es : List (ℕ × ℕ)} :
    ∀ (p : List ℕ), (∀ v ∈ p, v < n) → p.IsChain (arc n es) →
      (p.flatMap (vBlock n)).IsChain (Graph (compInst s t n es)).Adj
  | [], _, _ => .nil
  | [v], hlt, _ => by
      simpa using isChain_vBlock (s := s) (t := t) (es := es) (hlt v (by simp))
  | u :: v :: rest, hlt, hch => by
      have hu : u < n := hlt u (by simp)
      have hv : v < n := hlt v (by simp)
      have huv : arc n es u v := (List.isChain_cons_cons.1 hch).1
      have htail := isChain_flatMap_vBlock (s := s) (t := t) (es := es) (v :: rest)
        (fun w hw => hlt w (List.mem_cons_of_mem _ hw)) (List.isChain_cons_cons.1 hch).2
      rw [List.flatMap_cons]
      refine List.isChain_append.2 ⟨isChain_vBlock hu, htail, fun x hx y hy => ?_⟩
      simp only [Option.mem_def, vBlock, List.flatMap_cons, List.cons_append,
        List.getLast?_cons_cons, List.getLast?_singleton, List.head?_cons,
        Option.some.injEq] at hx hy
      rw [← hx, ← hy, graph_adj_iff, toFin_val (by omega), toFin_val (by omega)]
      exact Or.inr (List.mem_append_right _ (mem_arcEdges_iff.2 ⟨(u, v), huv.1, rfl⟩))

private theorem feasible_of_isHamPath {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n)
    {p : List ℕ} (hp : IsHamPath n es s t p) :
    HamiltonianCycleUndirectedFeasible (compInst s t n es) := by
  obtain ⟨hnd, hlen, hlt, hhd, hlast, hch⟩ := hp
  have hn : 0 < n := by omega
  let G := Graph (compInst s t n es)
  let b0 : Fin (4 * n + 2) := ⟨4 * n, by omega⟩
  let b1 : Fin (4 * n + 2) := ⟨4 * n + 1, by omega⟩
  let body := p.flatMap (vBlock n)
  let cyc : List (Fin (4 * n + 2)) := b0 :: b1 :: (body ++ [b0])
  have hbody_ne : body ≠ [] := by
    cases p with
    | nil => simp at hhd
    | cons v vs => simp [body, vBlock]
  have hbody_hd : body.head? = some (toFin n (4 * s)) := by
    cases p with
    | nil => simp at hhd
    | cons v vs =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      simp [body, vBlock]
  have hbody_last : body.getLast? = some (toFin n (4 * t + 3)) := by
    have hpne : p ≠ [] := by intro h; simp [h] at hlast
    have hlast_eq : p.getLast hpne = t := by
      rw [List.getLast?_eq_some_getLast hpne] at hlast
      exact Option.some.inj hlast
    have hsplit : body = (p.dropLast.flatMap (vBlock n)) ++ vBlock n t := by
      conv_lhs =>
        rw [show body = p.flatMap (vBlock n) from rfl, ← List.dropLast_append_getLast hpne]
      rw [List.flatMap_append, List.flatMap_singleton, hlast_eq]
    rw [hsplit, List.getLast?_append_of_ne_nil _ (by simp [vBlock])]
    rfl
  have hAdj_b0_b1 : G.Adj b0 b1 := by
    rw [graph_adj_iff]
    exact Or.inl (List.mem_append_left _ (List.mem_append_left _ (by simp [bridgeEdges, b0, b1])))
  have hAdj_b1_s : G.Adj b1 (toFin n (4 * s)) := by
    rw [graph_adj_iff, toFin_val (by omega)]
    exact Or.inr (List.mem_append_left _ (List.mem_append_left _ (by simp [bridgeEdges, b1])))
  have hAdj_t_b0 : G.Adj (toFin n (4 * t + 3)) b0 := by
    rw [graph_adj_iff, toFin_val (by omega)]
    exact Or.inr (List.mem_append_left _ (List.mem_append_left _ (by simp [bridgeEdges, b0])))
  have hbody_chain : (body ++ [b0]).IsChain G.Adj := by
    refine List.isChain_append.2
      ⟨isChain_flatMap_vBlock p hlt hch, .singleton _, fun x hx y hy => ?_⟩
    rw [Option.mem_def, hbody_last] at hx
    rw [Option.mem_def] at hy
    simp only [List.head?_singleton, Option.some.injEq] at hx hy
    rw [← hx, ← hy]
    exact hAdj_t_b0
  have hcyc_chain : cyc.IsChain G.Adj := by
    refine List.isChain_cons_cons.2 ⟨hAdj_b0_b1, List.isChain_cons.2 ⟨fun y hy => ?_, hbody_chain⟩⟩
    rw [Option.mem_def, List.head?_append_of_ne_nil _ hbody_ne, hbody_hd] at hy
    simp only [Option.some.injEq] at hy
    rw [← hy]
    exact hAdj_b1_s
  have hbody_lt : ∀ x ∈ body, x.val < 4 * n := by
    intro x hx
    simp only [body, List.mem_flatMap, vBlock, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨v, hv, rfl | rfl | rfl | rfl⟩ := hx
    all_goals have := hlt v hv; rw [toFin_val (by omega)]; omega
  have hbody_nodup : body.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun v hv => ?_,
      List.Pairwise.imp_of_mem (fun {u v} hu hv huv => ?_) hnd⟩
    · have hv' := hlt v hv
      simp only [vBlock, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, Fin.ext_iff, toFin_val (by omega : 4 * v < 4 * n + 2),
        toFin_val (by omega : 4 * v + 1 < 4 * n + 2),
        toFin_val (by omega : 4 * v + 2 < 4 * n + 2),
        toFin_val (by omega : 4 * v + 3 < 4 * n + 2)]
      exact ⟨by rintro (h | h | h) <;> omega, by rintro (h | h) <;> omega, by omega⟩
    · have h1 := hlt u hu
      have h2 := hlt v hv
      intro x hxu hxv
      simp only [vBlock, List.mem_cons, List.not_mem_nil, or_false] at hxu hxv
      rcases hxu with rfl | rfl | rfl | rfl <;> rcases hxv with h | h | h | h <;>
        have h' := congrArg Fin.val h <;>
        simp only [toFin, Nat.mod_eq_of_lt (by omega : 4 * u < 4 * n + 2),
          Nat.mod_eq_of_lt (by omega : 4 * u + 1 < 4 * n + 2),
          Nat.mod_eq_of_lt (by omega : 4 * u + 2 < 4 * n + 2),
          Nat.mod_eq_of_lt (by omega : 4 * u + 3 < 4 * n + 2),
          Nat.mod_eq_of_lt (by omega : 4 * v < 4 * n + 2),
          Nat.mod_eq_of_lt (by omega : 4 * v + 1 < 4 * n + 2),
          Nat.mod_eq_of_lt (by omega : 4 * v + 2 < 4 * n + 2),
          Nat.mod_eq_of_lt (by omega : 4 * v + 3 < 4 * n + 2)] at h' <;> omega
  have htail_nodup : cyc.tail.Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨hbody_nodup, List.nodup_singleton _, ?_⟩⟩
    · intro hb1
      rcases List.mem_append.1 hb1 with h | h
      · have := hbody_lt b1 h; simp [b1] at this
      · simp [b0, b1, Fin.ext_iff] at h
    · intro x hx y hy hxy
      rw [List.mem_singleton] at hy
      subst hy hxy
      have := hbody_lt b0 hx
      simp [b0] at this
  have hmem_p : ∀ v < n, v ∈ p := by
    have hsub : p.toFinset ⊆ Finset.range n := fun v hv =>
      Finset.mem_range.2 (hlt v (List.mem_toFinset.1 hv))
    have hcard : p.toFinset.card = (Finset.range n).card := by
      rw [List.toFinset_card_of_nodup hnd, hlen, Finset.card_range]
    have heq : p.toFinset = Finset.range n := Finset.eq_of_subset_of_card_le hsub hcard.ge
    intro v hv
    exact List.mem_toFinset.1 (heq ▸ Finset.mem_range.2 hv)
  have htail_mem : ∀ x : Fin (4 * n + 2), x ∈ cyc.tail := by
    intro x
    change x ∈ b1 :: (body ++ [b0])
    by_cases h1 : x.val = 4 * n + 1
    · rw [show x = b1 from Fin.ext h1]; exact List.mem_cons_self
    by_cases h0 : x.val = 4 * n
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.2 (Fin.ext h0)))
    have hxlt : x.val < 4 * n := by omega
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2
      ⟨x.val / 4, hmem_p (x.val / 4) (by omega), ?_⟩))
    simp only [vBlock, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, toFin,
      Nat.mod_eq_of_lt (by omega : 4 * (x.val / 4) < 4 * n + 2),
      Nat.mod_eq_of_lt (by omega : 4 * (x.val / 4) + 1 < 4 * n + 2),
      Nat.mod_eq_of_lt (by omega : 4 * (x.val / 4) + 2 < 4 * n + 2),
      Nat.mod_eq_of_lt (by omega : 4 * (x.val / 4) + 3 < 4 * n + 2)]
    omega
  have hbody_len : body.length = 4 * n := by
    simp only [body, List.length_flatMap, vBlock, List.length_cons, List.length_nil]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, hlen]
    omega
  refine ⟨by change 3 ≤ 4 * n + 2; omega, SimpleGraph.IsHamiltonian.of_cyclic_list G cyc
    (List.cons_ne_nil _ _) ?_ hcyc_chain htail_nodup htail_mem ?_⟩
  · change (b0 :: b1 :: (body ++ [b0])).head _ = (b0 :: b1 :: (body ++ [b0])).getLast _
    simp
  · change 3 ≤ (b0 :: b1 :: (body ++ [b0])).length - 1
    simp [hbody_len]; omega

/-! ### Backward direction: Hamiltonian cycle gives Hamiltonian path -/

private theorem isHamPath_of_feasible {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hF : HamiltonianCycleUndirectedFeasible (compInst s t n es)) :
    ∃ p, IsHamPath n es s t p := by
  have hn : 0 < n := by omega
  let G := Graph (compInst s t n es)
  let b0 : Fin (4 * n + 2) := ⟨4 * n, by omega⟩
  let b1 : Fin (4 * n + 2) := ⟨4 * n + 1, by omega⟩
  have : Nontrivial (Fin (compInst s t n es).1) :=
    ⟨⟨⟨0, by change 0 < 4 * n + 2; omega⟩, ⟨1, by change 1 < 4 * n + 2; omega⟩, by simp⟩⟩
  obtain ⟨c₀, hc₀⟩ := hF.2.exists_isHamiltonianCycle b0
  have hlen₀ : c₀.support.length = 4 * n + 3 := by
    rw [SimpleGraph.Walk.length_support, hc₀.length_eq, Fintype.card_fin]
  have h0₀ : c₀.support[0]'(by omega) = b0 := by
    have := c₀.head_support
    rwa [List.head_eq_getElem_zero] at this
  have hlast₀ : c₀.support[4 * n + 2]'(by omega) = b0 := by
    have := c₀.getLast_support
    rw [List.getLast_eq_getElem] at this
    convert this using 2
    omega
  have h1₀_adj : G.Adj b0 (c₀.support[1]'(by omega)) := by
    have hstep := List.isChain_iff_getElem.1 c₀.isChain_adj_support 0 (by omega)
    rwa [h0₀] at hstep
  have hpen₀_adj : G.Adj b0 (c₀.support[4 * n + 1]'(by omega)) := by
    have hstep := List.isChain_iff_getElem.1 c₀.isChain_adj_support (4 * n + 1) (by omega)
    rw [hlast₀] at hstep
    exact hstep.symm
  have htail_get : ∀ (c : G.Walk b0 b0) (hc : c.IsHamiltonianCycle) (i : ℕ) (hi1 : 1 ≤ i)
      (hi2 : i ≤ 4 * n + 2),
      c.support.tail[i - 1]'(by
        rw [List.length_tail, SimpleGraph.Walk.length_support, hc.length_eq, Fintype.card_fin]
        change i - 1 < 4 * n + 2 + 1 - 1; omega) =
        c.support[i]'(by
          rw [SimpleGraph.Walk.length_support, hc.length_eq, Fintype.card_fin]
          change i < 4 * n + 2 + 1; omega) := by
    intro c hc i hi1 hi2
    rw [List.getElem_tail]
    congr 1
    omega
  obtain ⟨c, hc, hL1_val⟩ : ∃ c : G.Walk b0 b0, ∃ hc : c.IsHamiltonianCycle,
      (c.support[1]'(by
        rw [SimpleGraph.Walk.length_support, hc.length_eq, Fintype.card_fin]
        omega)).val = 4 * n + 1 := by
    rcases (adj_b0 hs hes _).1 h1₀_adj with h1t | h1b
    · refine ⟨c₀.reverse, hc₀.reverse, ?_⟩
      have hrev : c₀.reverse.support[1]'(by
          rw [SimpleGraph.Walk.length_support, hc₀.reverse.length_eq, Fintype.card_fin]
          omega) =
          c₀.support[4 * n + 1]'(by omega) := by
        simp only [SimpleGraph.Walk.support_reverse, List.getElem_reverse]
        congr 1
        omega
      rw [hrev]
      rcases (adj_b0 hs hes _).1 hpen₀_adj with hpt | hpb
      · exfalso
        have heq : c₀.support[1]'(by omega) = c₀.support[4 * n + 1]'(by omega) :=
          Fin.ext (h1t.trans hpt.symm)
        have hnd := hc₀.isCycle.support_nodup
        rw [← htail_get c₀ hc₀ 1 (by omega) (by omega),
          ← htail_get c₀ hc₀ (4 * n + 1) (by omega) (by omega),
          List.Nodup.getElem_inj_iff hnd] at heq
        omega
      · exact hpb
    · exact ⟨c₀, hc₀, h1b⟩
  let L := c.support
  have hLlen : L.length = 4 * n + 3 := by
    rw [SimpleGraph.Walk.length_support, hc.length_eq, Fintype.card_fin]
  have hL0 : L[0]'(by omega) = b0 := by
    have := c.head_support
    rwa [List.head_eq_getElem_zero] at this
  have hL1 : L[1]'(by omega) = b1 := Fin.ext hL1_val
  have hLlast : L[4 * n + 2]'(by omega) = b0 := by
    have := c.getLast_support
    rw [List.getLast_eq_getElem] at this
    convert this using 2
    rw [show c.support.length = 4 * n + 3 from hLlen]
    omega
  have hLadj : ∀ i (hi : i < 4 * n + 2), G.Adj (L[i]'(by omega)) (L[i + 1]'(by omega)) :=
    fun i hi => List.isChain_iff_getElem.1 c.isChain_adj_support i
      (by rw [show c.support.length = 4 * n + 3 from hLlen]; omega)
  have hLinj : ∀ i j (hi1 : 1 ≤ i) (hi2 : i ≤ 4 * n + 2) (hj1 : 1 ≤ j) (hj2 : j ≤ 4 * n + 2),
      L[i]'(by omega) = L[j]'(by omega) → i = j := by
    intro i j hi1 hi2 hj1 hj2 hij
    have hnd := hc.isCycle.support_nodup
    rw [← htail_get c hc i hi1 hi2, ← htail_get c hc j hj1 hj2,
      List.Nodup.getElem_inj_iff hnd] at hij
    omega
  have hLmem : ∀ x : Fin (4 * n + 2),
      ∃ j, ∃ _ : 1 ≤ j, ∃ _ : j ≤ 4 * n + 2, L[j]'(by omega) = x := by
    intro x
    have hx : x ∈ L.tail := by
      rw [← SimpleGraph.Walk.support_tail_of_not_nil c hc.isCycle.not_nil]
      exact hc.isHamiltonian_tail.mem_support x
    obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.1 hx
    have hjlt : j < 4 * n + 2 := by rw [List.length_tail, hLlen] at hj; omega
    refine ⟨j + 1, by omega, by omega, ?_⟩
    rw [← htail_get c hc (j + 1) (by omega) (by omega)]
    simpa using hxj
  have next_is_1 : ∀ (idx u : ℕ) (hi1 : 2 ≤ idx) (hi2 : idx + 1 ≤ 4 * n + 1) (hu : u < n),
      (L[idx]'(by omega)).val = 4 * u → (L[idx - 1]'(by omega)).val ≠ 4 * u + 1 →
      (L[idx + 1]'(by omega)).val = 4 * u + 1 := by
    intro idx u hi1 hi2 hu hidx hprev
    obtain ⟨j, hj1, hj2, hjx⟩ := hLmem ⟨4 * u + 1, by omega⟩
    have hj_ne1 : j ≠ 1 := by
      intro h; subst h; rw [hL1] at hjx; have := congrArg Fin.val hjx; simp [b1] at this; omega
    have hj_nelast : j ≠ 4 * n + 2 := by
      intro h; subst h; rw [hLlast] at hjx; have := congrArg Fin.val hjx; simp [b0] at this; omega
    have hadjL : G.Adj ⟨4 * u + 1, by omega⟩ (L[j - 1]'(by omega)) := by
      rw [← hjx]
      have := hLadj (j - 1) (by omega)
      convert this.symm using 2
      omega
    have hadjR : G.Adj ⟨4 * u + 1, by omega⟩ (L[j + 1]'(by omega)) := by
      rw [← hjx]
      exact hLadj j (by omega)
    have hne : L[j - 1]'(by omega) ≠ L[j + 1]'(by omega) := fun h => by
      have := hLinj (j - 1) (j + 1) (by omega) (by omega) (by omega) (by omega) h
      omega
    rcases (adj_internal_1 hu _).1 hadjL with hL4u | hL4u2 <;>
      rcases (adj_internal_1 hu _).1 hadjR with hR4u | hR4u2
    · exact absurd (Fin.ext (hL4u.trans hR4u.symm)) hne
    · have heq := hLinj (j - 1) idx (by omega) (by omega) (by omega) (by omega)
        (Fin.ext (hL4u.trans hidx.symm))
      have hj_eq : j = idx + 1 := by omega
      subst hj_eq
      exact congrArg Fin.val hjx
    · have heq := hLinj (j + 1) idx (by omega) (by omega) (by omega) (by omega)
        (Fin.ext (hR4u.trans hidx.symm))
      have hj_eq : j = idx - 1 := by omega
      subst hj_eq
      exact absurd (congrArg Fin.val hjx) hprev
    · exact absurd (Fin.ext (hL4u2.trans hR4u2.symm)) hne
  have block_inv : ∀ k (hk : k < n), ∃ v < n,
      (L[4 * k + 2]'(by omega)).val = 4 * v ∧
      (L[4 * k + 3]'(by omega)).val = 4 * v + 1 ∧
      (L[4 * k + 4]'(by omega)).val = 4 * v + 2 ∧
      (L[4 * k + 5]'(by omega)).val = 4 * v + 3 ∧
      (k = 0 → v = s) ∧
      (∀ k' (_ : k = k' + 1), ((L[4 * k' + 2]'(by omega)).val / 4, v) ∈ es) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h2_adj : G.Adj b1 (L[2]'(by omega)) := by rw [← hL1]; exact hLadj 1 (by omega)
      have h2_val : (L[2]'(by omega)).val = 4 * s := by
        rcases (adj_b1 hs hes _).1 h2_adj with h4n | h4s
        · exfalso
          have := hLinj 2 (4 * n + 2) (by omega) (by omega) (by omega) (by omega)
            (Fin.ext (h4n.trans (congrArg Fin.val hLlast).symm))
          omega
        · exact h4s
      have h3_val : (L[3]'(by omega)).val = 4 * s + 1 :=
        next_is_1 2 s (by omega) (by omega) hs h2_val (by rw [hL1]; simp [b1]; omega)
      have h4_adj : G.Adj ⟨4 * s + 1, by omega⟩ (L[4]'(by omega)) := by
        have hstep := hLadj 3 (by omega)
        rwa [show L[3]'(by omega) = ⟨4 * s + 1, by omega⟩ from Fin.ext h3_val] at hstep
      have h4_val : (L[4]'(by omega)).val = 4 * s + 2 := by
        rcases (adj_internal_1 hs _).1 h4_adj with h4s | h4s2
        · exfalso
          have := hLinj 4 2 (by omega) (by omega) (by omega) (by omega)
            (Fin.ext (h4s.trans h2_val.symm))
          omega
        · exact h4s2
      have h5_adj : G.Adj ⟨4 * s + 2, by omega⟩ (L[5]'(by omega)) := by
        have hstep := hLadj 4 (by omega)
        rwa [show L[4]'(by omega) = ⟨4 * s + 2, by omega⟩ from Fin.ext h4_val] at hstep
      have h5_val : (L[5]'(by omega)).val = 4 * s + 3 := by
        rcases (adj_internal_2 hs _).1 h5_adj with h4s1 | h4s3
        · exfalso
          have := hLinj 5 3 (by omega) (by omega) (by omega) (by omega)
            (Fin.ext (h4s1.trans h3_val.symm))
          omega
        · exact h4s3
      exact ⟨s, hs, h2_val, h3_val, h4_val, h5_val, fun _ => rfl, fun _ h => by omega⟩
    | succ k' ih =>
      intro hk
      obtain ⟨u, hu, hu2, -, hu4, hu5, -, -⟩ := ih (by omega)
      have h6_adj : G.Adj ⟨4 * u + 3, by omega⟩ (L[4 * (k' + 1) + 2]'(by omega)) := by
        have hstep := hLadj (4 * k' + 5) (by omega)
        have h5eq : L[4 * k' + 5]'(by omega) = ⟨4 * u + 3, by omega⟩ := Fin.ext hu5
        rw [h5eq] at hstep
        convert hstep using 2
      have h6_ne4 : (L[4 * (k' + 1) + 2]'(by omega)).val ≠ 4 * u + 2 := fun h => by
        have := hLinj (4 * (k' + 1) + 2) (4 * k' + 4) (by omega) (by omega) (by omega) (by omega)
          (Fin.ext (h.trans hu4.symm))
        omega
      have h6_neb0 : (L[4 * (k' + 1) + 2]'(by omega)).val ≠ 4 * n := fun h => by
        have := hLinj (4 * (k' + 1) + 2) (4 * n + 2) (by omega) (by omega) (by omega) (by omega)
          (Fin.ext (h.trans (congrArg Fin.val hLlast).symm))
        omega
      obtain ⟨v, hv, hv2, huv⟩ := adj_out hes hu _ h6_adj h6_ne4 h6_neb0
      have hv3 : (L[4 * (k' + 1) + 3]'(by omega)).val = 4 * v + 1 :=
        next_is_1 (4 * (k' + 1) + 2) v (by omega) (by omega) hv hv2 (by
          have : L[4 * (k' + 1) + 2 - 1]'(by omega) = L[4 * k' + 5]'(by omega) := by
            congr 1
          rw [this, hu5]; omega)
      have hv4_adj : G.Adj ⟨4 * v + 1, by omega⟩ (L[4 * (k' + 1) + 4]'(by omega)) := by
        have hstep := hLadj (4 * (k' + 1) + 3) (by omega)
        rwa [show L[4 * (k' + 1) + 3]'(by omega) = ⟨4 * v + 1, by omega⟩ from Fin.ext hv3] at hstep
      have hv4 : (L[4 * (k' + 1) + 4]'(by omega)).val = 4 * v + 2 := by
        rcases (adj_internal_1 hv _).1 hv4_adj with h4v | h4v2
        · exfalso
          have := hLinj (4 * (k' + 1) + 4) (4 * (k' + 1) + 2) (by omega) (by omega)
            (by omega) (by omega) (Fin.ext (h4v.trans hv2.symm))
          omega
        · exact h4v2
      have hv5_adj : G.Adj ⟨4 * v + 2, by omega⟩ (L[4 * (k' + 1) + 5]'(by omega)) := by
        have hstep := hLadj (4 * (k' + 1) + 4) (by omega)
        rwa [show L[4 * (k' + 1) + 4]'(by omega) = ⟨4 * v + 2, by omega⟩ from Fin.ext hv4] at hstep
      have hv5 : (L[4 * (k' + 1) + 5]'(by omega)).val = 4 * v + 3 := by
        rcases (adj_internal_2 hv _).1 hv5_adj with h4v1 | h4v3
        · exfalso
          have := hLinj (4 * (k' + 1) + 5) (4 * (k' + 1) + 3) (by omega) (by omega)
            (by omega) (by omega) (Fin.ext (h4v1.trans hv3.symm))
          omega
        · exact h4v3
      refine ⟨v, hv, hv2, hv3, hv4, hv5, fun h => by omega, fun j hj => ?_⟩
      have hjeq : j = k' := by omega
      subst hjeq
      rw [hu2]
      simpa [Nat.mul_div_right _ (by decide : 0 < 4)] using huv
  let p : List ℕ := (List.range n).map fun k => (L.getD (4 * k + 2) b0).val / 4
  have hp_len : p.length = n := by simp [p]
  have hp_get : ∀ k (hk : k < n), p[k]'(by omega) = (L[4 * k + 2]'(by omega)).val / 4 := by
    intro k hk
    simp only [p, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by omega : 4 * k + 2 < L.length)]
  have hp_val : ∀ k (hk : k < n), 4 * p[k]'(by omega) = (L[4 * k + 2]'(by omega)).val := by
    intro k hk
    obtain ⟨v, -, hv2, -⟩ := block_inv k hk
    rw [hp_get k hk, hv2]
    omega
  refine ⟨p, ?_, hp_len, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_iff_injective_getElem.2 fun ⟨i, hi⟩ ⟨j, hj⟩ hij => ?_
    simp only [hp_len] at hi hj
    have h4 : (L[4 * i + 2]'(by omega)).val = (L[4 * j + 2]'(by omega)).val := by
      rw [← hp_val i hi, ← hp_val j hj]
      exact congrArg (4 * ·) hij
    have heq := hLinj (4 * i + 2) (4 * j + 2)
      (by omega) (by omega) (by omega) (by omega) (Fin.ext h4)
    exact Fin.ext (by dsimp only; omega)
  · intro w hw
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hw
    rw [hp_len] at hk
    obtain ⟨v, hv, hv2, -⟩ := block_inv k hk
    rw [hp_get k hk, hv2]
    omega
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < p.length)]
    congr 1
    obtain ⟨v, -, hv2, -, -, -, hvs, -⟩ := block_inv 0 hn
    rw [hp_get 0 hn, hv2, hvs rfl]
    omega
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : p.length - 1 < p.length)]
    congr 1
    obtain ⟨v, -, hv2, -, -, hv5, -, -⟩ := block_inv (n - 1) (by omega)
    have hlast_adj : G.Adj b0 ⟨4 * v + 3, by omega⟩ := by
      have hstep := hLadj (4 * n + 1) (by omega)
      rw [hLlast] at hstep
      have h5 : L[4 * n + 1]'(by omega) = ⟨4 * v + 3, by omega⟩ := by
        apply Fin.ext
        have hidx : 4 * n + 1 = 4 * (n - 1) + 5 := by omega
        simp only [hidx, hv5]
      rw [h5] at hstep
      exact hstep.symm
    have hvt : v = t := by
      rcases (adj_b0 hs hes _).1 hlast_adj with h1 | h2
      · simp at h1; omega
      · simp at h2; omega
    have : p[p.length - 1]'(by omega) = p[n - 1]'(by omega) := by congr 1; omega
    rw [this, hp_get (n - 1) (by omega), hv2, hvt]
    omega
  · refine List.isChain_iff_getElem.2 fun k hk => ?_
    rw [hp_len] at hk
    obtain ⟨v, hv, hv2, -, -, -, -, harc⟩ := block_inv (k + 1) (by omega)
    obtain ⟨u, hu, hu2, -⟩ := block_inv k (by omega)
    have hpk : p[k]'(by omega) = u := by rw [hp_get k (by omega), hu2]; omega
    have hpk1 : p[k + 1]'(by omega) = v := by rw [hp_get (k + 1) (by omega), hv2]; omega
    rw [hpk, hpk1]
    refine ⟨?_, hu, hv⟩
    have := harc k rfl
    rw [hu2] at this
    simpa [Nat.mul_div_right _ (by decide : 0 < 4)] using this

private theorem compInst_feasible_iff {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    HamiltonianCycleUndirectedFeasible (compInst s t n es) ↔ ∃ p, IsHamPath n es s t p :=
  ⟨isHamPath_of_feasible hs ht hes, fun ⟨_, hp⟩ => feasible_of_isHamPath hs ht hp⟩

/-! ### Properties of Sipser's HAMPATH edge list -/

private theorem mem_diamondEdges_bounds {φ : CNF} {i x : ℕ} {e : ℕ × ℕ}
    (he : e ∈ diamondEdges φ i x) :
    (hpT φ.length i < e.1 ∧ e.1 < hpT φ.length (i + 1)) ∨
      (hpT φ.length i < e.2 ∧ e.2 < hpT φ.length (i + 1)) := by
  simp only [diamondEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at he
  have hR : ∀ l ≤ 3 * φ.length, hpT φ.length i < hpR φ.length i l ∧
      hpR φ.length i l < hpT φ.length (i + 1) := fun l hl => by
    have := hpR_lt_hpT_succ (m := φ.length) (i := i) hl
    unfold hpR at *
    omega
  rcases he with ((rfl | rfl | rfl | rfl) | ⟨l, hl, rfl | rfl⟩) | ⟨j, hj, hcj⟩
  · exact Or.inr (hR 0 (Nat.zero_le _))
  · exact Or.inr (hR _ le_rfl)
  · exact Or.inl (hR 0 (Nat.zero_le _))
  · exact Or.inl (hR _ le_rfl)
  · exact Or.inl (hR l (by omega))
  · exact Or.inl (hR (l + 1) (by omega))
  · rcases hcj with h1 | h2
    · split at h1
      · rcases (by simpa using h1 : e = _ ∨ e = _) with rfl | rfl
        · exact Or.inl (hR _ (by omega))
        · exact Or.inr (hR _ (by omega))
      · simp at h1
    · split at h2
      · rcases (by simpa using h2 : e = _ ∨ e = _) with rfl | rfl
        · exact Or.inl (hR _ (by omega))
        · exact Or.inr (hR _ (by omega))
      · simp at h2

private theorem mem_diamondEdges_range {φ : CNF} {i x : ℕ} {e : ℕ × ℕ}
    (he : e ∈ diamondEdges φ i x) :
    (e.1 < φ.length ∨ (hpT φ.length i ≤ e.1 ∧ e.1 ≤ hpT φ.length (i + 1))) ∧
      (e.2 < φ.length ∨ (hpT φ.length i ≤ e.2 ∧ e.2 ≤ hpT φ.length (i + 1))) := by
  simp only [diamondEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at he
  have hR : ∀ l ≤ 3 * φ.length, hpT φ.length i ≤ hpR φ.length i l ∧
      hpR φ.length i l ≤ hpT φ.length (i + 1) := fun l hl => by
    have := hpR_lt_hpT_succ (m := φ.length) (i := i) hl
    unfold hpR at *
    omega
  have hTi : hpT φ.length i ≤ hpT φ.length (i + 1) := hpT_mono (Nat.le_succ i)
  rcases he with ((rfl | rfl | rfl | rfl) | ⟨l, hl, rfl | rfl⟩) | ⟨j, hj, hcj⟩
  · exact ⟨Or.inr ⟨le_rfl, hTi⟩, Or.inr (hR 0 (Nat.zero_le _))⟩
  · exact ⟨Or.inr ⟨le_rfl, hTi⟩, Or.inr (hR _ le_rfl)⟩
  · exact ⟨Or.inr (hR 0 (Nat.zero_le _)), Or.inr ⟨hTi, le_rfl⟩⟩
  · exact ⟨Or.inr (hR _ le_rfl), Or.inr ⟨hTi, le_rfl⟩⟩
  · exact ⟨Or.inr (hR l (by omega)), Or.inr (hR (l + 1) (by omega))⟩
  · exact ⟨Or.inr (hR (l + 1) (by omega)), Or.inr (hR l (by omega))⟩
  · rcases hcj with h1 | h2
    · split at h1
      · rcases (by simpa using h1 : e = _ ∨ e = _) with rfl | rfl
        · exact ⟨Or.inr (hR _ (by omega)), Or.inl hj⟩
        · exact ⟨Or.inl hj, Or.inr (hR _ (by omega))⟩
      · simp at h1
    · split at h2
      · rcases (by simpa using h2 : e = _ ∨ e = _) with rfl | rfl
        · exact ⟨Or.inr (hR _ (by omega)), Or.inl hj⟩
        · exact ⟨Or.inl hj, Or.inr (hR _ (by omega))⟩
      · simp at h2

private theorem nodup_diamondEdges {φ : CNF} (hm : 0 < φ.length) (i x : ℕ) :
    (diamondEdges φ i x).Nodup := by
  let m := φ.length
  let F := [(hpT m i, hpR m i 0), (hpT m i, hpR m i (3 * m)), (hpR m i 0, hpT m (i + 1)),
    (hpR m i (3 * m), hpT m (i + 1))]
  let R := (List.range (3 * m)).flatMap fun l =>
    [(hpR m i l, hpR m i (l + 1)), (hpR m i (l + 1), hpR m i l)]
  let C := (List.range m).flatMap fun j =>
    (if (x, true) ∈ φ.getD j [] then
      [(hpR m i (3 * j + 1), j), (j, hpR m i (3 * j + 2))] else []) ++
    (if (x, false) ∈ φ.getD j [] then
      [(hpR m i (3 * j + 2), j), (j, hpR m i (3 * j + 1))] else [])
  change (F ++ R ++ C).Nodup
  have hF : F.Nodup := by
    simp only [F, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      List.nodup_nil, not_false_eq_true, and_true, hpR, hpT, Nat.add_one_mul]
    refine ⟨?_, ?_, ?_⟩
    · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega
    · rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega
    · intro h; omega
  have hR : R.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun l _ => ?_,
      List.pairwise_lt_range.imp fun {l₁ l₂} hlt => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        List.nodup_nil, not_false_eq_true, and_true, hpR]
      rintro ⟨_, _⟩; omega
    · intro e h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        simp only [Prod.mk.injEq, hpR] at h <;> omega
  have hC : C.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun j hj => ?_,
      List.Pairwise.imp_of_mem (fun {j₁ j₂} hj₁ hj₂ hlt => ?_) List.pairwise_lt_range⟩
    · rw [List.mem_range] at hj
      have h1 : (if (x, true) ∈ φ.getD j [] then
          [(hpR m i (3 * j + 1), j), (j, hpR m i (3 * j + 2))] else []).Nodup := by
        split_ifs
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            List.nodup_nil, not_false_eq_true, and_true, hpR, hpT]
          rintro ⟨_, _⟩; omega
        · exact List.nodup_nil
      have h2 : (if (x, false) ∈ φ.getD j [] then
          [(hpR m i (3 * j + 2), j), (j, hpR m i (3 * j + 1))] else []).Nodup := by
        split_ifs
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            List.nodup_nil, not_false_eq_true, and_true, hpR, hpT]
          rintro ⟨_, _⟩; omega
        · exact List.nodup_nil
      refine List.nodup_append.2 ⟨h1, h2, fun e₁ he1 e₂ he2 heq => ?_⟩
      subst heq
      split_ifs at he1 he2 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with h | h <;>
        simp only [Prod.mk.injEq, hpR, hpT] at h <;> omega
    · rw [List.mem_range] at hj₁ hj₂
      intro e he1 he2
      have hmemC : ∀ j, e ∈ (if (x, true) ∈ φ.getD j [] then
            [(hpR m i (3 * j + 1), j), (j, hpR m i (3 * j + 2))] else []) ++
          (if (x, false) ∈ φ.getD j [] then
            [(hpR m i (3 * j + 2), j), (j, hpR m i (3 * j + 1))] else []) →
          e.1 = j ∨ e.2 = j := by
        intro j hj
        rcases List.mem_append.1 hj with h | h <;> split_ifs at h <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        · rcases h with rfl | rfl <;> simp
        · rcases h with rfl | rfl <;> simp
      have hge : ∀ j, e ∈ (if (x, true) ∈ φ.getD j [] then
            [(hpR m i (3 * j + 1), j), (j, hpR m i (3 * j + 2))] else []) ++
          (if (x, false) ∈ φ.getD j [] then
            [(hpR m i (3 * j + 2), j), (j, hpR m i (3 * j + 1))] else []) →
          (e.1 = j ∧ m ≤ e.2) ∨ (e.2 = j ∧ m ≤ e.1) := by
        intro j hj
        rcases List.mem_append.1 hj with h | h <;> split_ifs at h <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        · rcases h with rfl | rfl
          · right; refine ⟨rfl, ?_⟩; unfold hpR hpT; omega
          · left; refine ⟨rfl, ?_⟩; unfold hpR hpT; omega
        · rcases h with rfl | rfl
          · right; refine ⟨rfl, ?_⟩; unfold hpR hpT; omega
          · left; refine ⟨rfl, ?_⟩; unfold hpR hpT; omega
      rcases hge j₁ he1 with ⟨rfl, hge2⟩ | ⟨rfl, hge1⟩ <;>
        rcases hmemC j₂ he2 with h | h <;> omega
  have hFR : ∀ e ∈ F, e ∉ R := by
    intro e heF heR
    simp only [F, List.mem_cons, List.not_mem_nil, or_false] at heF
    simp only [R, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at heR
    obtain ⟨l, hl, heR⟩ := heR
    rcases heF with rfl | rfl | rfl | rfl <;> rcases heR with h | h <;>
      simp only [Prod.mk.injEq, hpR, hpT, Nat.add_one_mul] at h <;> omega
  have hC_lt : ∀ e ∈ C, e.1 < m ∨ e.2 < m := by
    intro e heC
    simp only [C, List.mem_flatMap, List.mem_range] at heC
    obtain ⟨j, hj, he⟩ := heC
    rcases List.mem_append.1 he with h | h <;> split_ifs at h <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    · rcases h with rfl | rfl
      · exact Or.inr hj
      · exact Or.inl hj
    · rcases h with rfl | rfl
      · exact Or.inr hj
      · exact Or.inl hj
  have hFR_ge : ∀ e ∈ F ++ R, m ≤ e.1 ∧ m ≤ e.2 := by
    intro e he
    rcases List.mem_append.1 he with heF | heR
    · simp only [F, List.mem_cons, List.not_mem_nil, or_false] at heF
      rcases heF with rfl | rfl | rfl | rfl <;> unfold hpR hpT <;> omega
    · simp only [R, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at heR
      obtain ⟨l, -, rfl | rfl⟩ := heR <;> unfold hpR hpT <;> omega
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hF, hR, fun a ha b hb hab =>
      hFR a ha (hab ▸ hb)⟩, hC, fun a ha b hb hab => ?_⟩
  subst hab
  have h1 := hFR_ge a ha
  have h2 := hC_lt a hb
  omega

private theorem hamEdges_nodup (φ : CNF) : (hamEdges φ).Nodup := by
  cases φ with
  | nil => simp [hamEdges, hamVars, Cslib.CookLevin.varsOf]
  | cons cl cls =>
    have hm : 0 < (cl :: cls).length := by simp
    refine List.nodup_flatMap.2 ⟨fun i _ => nodup_diamondEdges hm i _,
      List.pairwise_lt_range.imp fun {i₁ i₂} hlt => ?_⟩
    intro e he1 he2
    have hb1 := mem_diamondEdges_bounds he1
    have hr2 := mem_diamondEdges_range he2
    have hmono : hpT (cl :: cls).length (i₁ + 1) ≤ hpT (cl :: cls).length i₂ :=
      hpT_mono hlt
    have hmT : (cl :: cls).length ≤ hpT (cl :: cls).length i₁ := by unfold hpT; omega
    rcases hb1 with ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩
    · rcases hr2.1 with hltm | ⟨hge, -⟩ <;> omega
    · rcases hr2.2 with hltm | ⟨hge, -⟩ <;> omega

/-! ### Polynomial-time building blocks: `mul4Add` and `roleScan` -/

private def twoBits : Fin 4 → List Bool
  | 0 => [false, false]
  | 1 => [true, false]
  | 2 => [false, true]
  | 3 => [true, true]

private def mul4Add (r : Fin 4) (p : List Bool) : List Bool :=
  if p.isEmpty then Computability.encodeNat r.val else twoBits r ++ p

private theorem mul4Add_encodeNat (r : Fin 4) (k : ℕ) :
    mul4Add r (Computability.encodeNat k) = Computability.encodeNat (4 * k + r.val) := by
  cases k with
  | zero => simp [mul4Add, Computability.encodeNat, Computability.encodeNum]
  | succ k =>
    cases hpos : ((k + 1 : ℕ) : Num) with
    | zero =>
      have h0 := congrArg (fun x : Num => (x : ℕ)) hpos
      simp at h0
    | pos p =>
      have henc : Computability.encodeNat (k + 1) = Computability.encodePosNum p := by
        simp [Computability.encodeNat, hpos, Computability.encodeNum]
      have hne : (Computability.encodePosNum p).isEmpty = false := by
        cases p <;> rfl
      rw [henc, mul4Add, hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnat : (p : ℕ) = k + 1 := by
        have := congrArg (fun x : Num => (x : ℕ)) hpos
        simpa using this.symm
      fin_cases r
      · have hnum : ((4 * (k + 1) + 0 : ℕ) : Num) = Num.pos (PosNum.bit0 (PosNum.bit0 p)) := by
          apply Num.to_nat_inj.1
          simp only [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit0, hnat]; omega
        dsimp only
        rw [Computability.encodeNat, hnum]
        rfl
      · have hnum : ((4 * (k + 1) + 1 : ℕ) : Num) = Num.pos (PosNum.bit1 (PosNum.bit0 p)) := by
          apply Num.to_nat_inj.1
          simp only [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit1, PosNum.cast_bit0, hnat]; omega
        dsimp only
        rw [Computability.encodeNat, hnum]
        rfl
      · have hnum : ((4 * (k + 1) + 2 : ℕ) : Num) = Num.pos (PosNum.bit0 (PosNum.bit1 p)) := by
          apply Num.to_nat_inj.1
          simp only [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit0, PosNum.cast_bit1, hnat]; omega
        dsimp only
        rw [Computability.encodeNat, hnum]
        rfl
      · have hnum : ((4 * (k + 1) + 3 : ℕ) : Num) = Num.pos (PosNum.bit1 (PosNum.bit1 p)) := by
          apply Num.to_nat_inj.1
          simp only [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit1, hnat]; omega
        dsimp only
        rw [Computability.encodeNat, hnum]
        rfl

private theorem polyMul4Add (r : Fin 4) : IsPolyTime (mul4Add r) := by
  let st : Bool → Bool → Bool × List Bool
    | false, b => (true, twoBits r ++ [b])
    | true, b => (true, [b])
  let fi : Bool → List Bool
    | false => Computability.encodeNat r.val
    | true => []
  have hcopy : ∀ l : List Bool, scan st fi true l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [scan, st, ih]
  have heq : scan st fi false = mul4Add r := by
    funext l
    cases l with
    | nil => rfl
    | cons b l => simp [scan, st, mul4Add, hcopy]
  exact heq ▸ polyScan st fi false

private theorem delimit_bitEncode_pair (a b : ℕ) :
    delimit (bitEncode (a, b)) =
      (Computability.encodeNat a).flatMap (fun c => [true, true, true, c]) ++ [true, false] ++
        delimit (Computability.encodeNat b) := by
  change delimit (delimit (Computability.encodeNat a) ++ Computability.encodeNat b) = _
  rw [delimit_eq, List.flatMap_append, delimit_eq, List.flatMap_append, List.flatMap_assoc]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, delimit_eq]
  rfl

private inductive RPhase | start | firstBit | marker | bit
  deriving DecidableEq

private instance : Fintype RPhase where
  elems := ⟨↑[RPhase.start, .firstBit, .marker, .bit], by decide⟩
  complete x := by cases x <;> decide

private def roleStep {K : ℕ} [NeZero K] (role : Fin K → Bool × Fin 4)
    (q : Fin K × RPhase) (b : Bool) : (Fin K × RPhase) × List Bool :=
  let (i, ph) := q
  let (isFst, r) := role i
  let nextI : Fin K := ⟨(i.val + 1) % K, Nat.mod_lt _ (NeZero.pos K)⟩
  match ph with
  | .start =>
    if b then
      ((i, .firstBit),
        if isFst then (twoBits r).flatMap fun c => [true, true, true, c]
        else (twoBits r).flatMap fun c => [true, c])
    else
      ((nextI, .start),
        if isFst then
          (Computability.encodeNat r.val).flatMap (fun c => [true, true, true, c]) ++ [true, false]
        else delimit (Computability.encodeNat r.val))
  | .firstBit =>
    ((i, .marker), if isFst then [true, true, true, b] else [true, b])
  | .marker =>
    if b then ((i, .bit), [])
    else ((nextI, .start), if isFst then [true, false] else [false])
  | .bit =>
    ((i, .marker), if isFst then [true, true, true, b] else [true, b])

private def roleScan {K : ℕ} [NeZero K] (role : Fin K → Bool × Fin 4) : List Bool → List Bool :=
  scan (roleStep role) (fun _ => []) ((0 : Fin K), .start)

private theorem polyRoleScan {K : ℕ} [NeZero K] (role : Fin K → Bool × Fin 4) :
    IsPolyTime (roleScan role) :=
  polyScan _ _ _

private theorem roleScan_marker {K : ℕ} [NeZero K] (role : Fin K → Bool × Fin 4) (i : Fin K)
    (p rest : List Bool) :
    scan (roleStep role) (fun _ => []) (i, .marker) (delimit p ++ rest) =
      (if (role i).1 then p.flatMap (fun c => [true, true, true, c]) ++ [true, false]
        else p.flatMap (fun c => [true, c]) ++ [false]) ++
        scan (roleStep role) (fun _ => []) (⟨(i.val + 1) % K, Nat.mod_lt _ (NeZero.pos K)⟩, .start)
          rest := by
  induction p with
  | nil =>
    cases h : (role i).1 <;> simp [delimit, scan, roleStep, h]
  | cons b p ih =>
    cases h : (role i).1 <;> simp [delimit, scan, roleStep, h, ih, List.append_assoc]

private theorem roleScan_frame {K : ℕ} [NeZero K] (role : Fin K → Bool × Fin 4) (i : Fin K)
    (p rest : List Bool) :
    scan (roleStep role) (fun _ => []) (i, .start) (delimit p ++ rest) =
      (if (role i).1 then
          (mul4Add (role i).2 p).flatMap (fun c => [true, true, true, c]) ++ [true, false]
        else delimit (mul4Add (role i).2 p)) ++
        scan (roleStep role) (fun _ => []) (⟨(i.val + 1) % K, Nat.mod_lt _ (NeZero.pos K)⟩, .start)
          rest := by
  cases p with
  | nil =>
    cases h : (role i).1 <;> simp [delimit, scan, roleStep, h, mul4Add]
  | cons b p =>
    simp only [delimit, List.cons_append, scan, roleStep, ↓reduceIte, roleScan_marker, mul4Add,
      List.isEmpty_cons, Bool.false_eq_true]
    cases h : (role i).1
    · simp only [Bool.false_eq_true, ↓reduceIte, delimit_eq, List.flatMap_append,
        List.flatMap_cons, List.append_assoc]
    · simp only [↓reduceIte, List.flatMap_append, List.flatMap_cons, List.append_assoc]

private def arcRole : Fin 2 → Bool × Fin 4
  | 0 => (true, 0)
  | 1 => (false, 3)

private def internalRole : Fin 6 → Bool × Fin 4
  | 0 => (true, 0)
  | 1 => (false, 1)
  | 2 => (true, 2)
  | 3 => (false, 1)
  | 4 => (true, 2)
  | 5 => (false, 3)

private theorem arcScan_eq (es : List (ℕ × ℕ)) :
    roleScan arcRole
      (es.reverse.flatMap fun e =>
        delimit (Computability.encodeNat e.2) ++ delimit (Computability.encodeNat e.1)) =
      bitEncode (arcEdges es) := by
  rw [bitEncode_eq_flatMap, arcEdges]
  induction es.reverse with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.append_assoc]
    change scan (roleStep arcRole) (fun _ => []) ((0 : Fin 2), .start) _ = _
    rw [roleScan_frame, roleScan_frame]
    change ((mul4Add 0 (Computability.encodeNat e.2)).flatMap (fun c => [true, true, true, c]) ++
        [true, false]) ++
      (delimit (mul4Add 3 (Computability.encodeNat e.1)) ++ roleScan arcRole _) = _
    rw [mul4Add_encodeNat, mul4Add_encodeNat, ih, ← List.append_assoc, ← delimit_bitEncode_pair]
    rfl

private theorem internalScan_eq (vs : List ℕ) :
    roleScan internalRole
      (vs.flatMap fun v => (List.replicate 6 (delimit (Computability.encodeNat v))).flatten) =
      bitEncode (vs.flatMap fun v =>
        [(4 * v, 4 * v + 1), (4 * v + 2, 4 * v + 1), (4 * v + 2, 4 * v + 3)]) := by
  rw [bitEncode_eq_flatMap]
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
    change scan (roleStep internalRole) (fun _ => []) ((0 : Fin 6), .start) _ = _
    rw [roleScan_frame, roleScan_frame, roleScan_frame, roleScan_frame, roleScan_frame,
      roleScan_frame]
    change ((mul4Add 0 (Computability.encodeNat v)).flatMap (fun c => [true, true, true, c]) ++
        [true, false]) ++
      (delimit (mul4Add 1 (Computability.encodeNat v)) ++
        (((mul4Add 2 (Computability.encodeNat v)).flatMap (fun c => [true, true, true, c]) ++
            [true, false]) ++
          (delimit (mul4Add 1 (Computability.encodeNat v)) ++
            (((mul4Add 2 (Computability.encodeNat v)).flatMap (fun c => [true, true, true, c]) ++
                [true, false]) ++
              (delimit (mul4Add 3 (Computability.encodeNat v)) ++ roleScan internalRole _))))) = _
    simp only [mul4Add_encodeNat, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Nat.add_zero]
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, delimit_bitEncode_pair, delimit_bitEncode_pair,
      delimit_bitEncode_pair, ← ih]
    simp only [List.append_assoc, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil]

/-! ### Converting a sequence of unary natural numbers to reversed framed binary -/

private inductive UQ
  | s0 | s1 | skipRest (inc : Bool) | skipRestBit (inc : Bool)
  | incM (carry : Bool) | incB (carry : Bool) | copy
  deriving DecidableEq

private instance : Fintype UQ where
  elems := ⟨↑[UQ.s0, .s1, .skipRest false, .skipRest true, .skipRestBit false, .skipRestBit true,
    .incM false, .incM true, .incB false, .incB true, .copy], by decide⟩
  complete q := by
    cases q with
    | s0 | s1 | copy => decide
    | skipRest b | skipRestBit b | incM b | incB b => cases b <;> decide

private def uStep : UQ → Bool → UQ × List Bool
  | .s0, false => (.copy, [false])
  | .s0, true => (.s1, [])
  | .s1, true => (.skipRest true, [])
  | .s1, false => (.skipRest false, [])
  | .skipRest inc, true => (.skipRestBit inc, [true])
  | .skipRest true, false => (.incM true, [false])
  | .skipRest false, false => (.copy, [false, false])
  | .skipRestBit inc, b => (.skipRest inc, [b])
  | .incM carry, true => (.incB carry, [true])
  | .incM true, false => (.copy, [true, true, false])
  | .incM false, false => (.copy, [false])
  | .incB true, true => (.incM true, [false])
  | .incB true, false => (.incM false, [true])
  | .incB false, b => (.incM false, [b])
  | .copy, b => (.copy, [b])

private def uScan : List Bool → List Bool := scan uStep (fun _ => []) .s0

private def uPot : UQ → ℕ
  | .s0 => 3
  | .s1 => 4
  | .skipRest _ => 3
  | .skipRestBit _ => 3
  | .incM true => 2
  | .incM false => 0
  | .incB true => 2
  | .incB false => 0
  | .copy => 0

private theorem uScan_length_le (l : List Bool) : (uScan l).length ≤ l.length + 3 := by
  have h : ∀ (q : UQ) (l : List Bool),
      (scan uStep (fun _ => []) q l).length ≤ l.length + uPot q := by
    intro q l
    induction l generalizing q with
    | nil => simp [scan]
    | cons b l ih =>
      have h1 := ih (uStep q b).1
      have hstep : (uStep q b).2.length + uPot (uStep q b).1 ≤ uPot q + 1 := by
        cases q <;> cases b <;> first | decide | (rename_i c; cases c <;> decide)
      simp only [scan, List.length_append, List.length_cons]
      omega
  exact h .s0 l

private theorem uScan_copy (l : List Bool) : scan uStep (fun _ => []) .copy l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, uStep, ih]

private theorem uScan_incM_false (cur acc : List Bool) :
    scan uStep (fun _ => []) (.incM false) (delimit cur ++ acc) = delimit cur ++ acc := by
  induction cur with
  | nil => simp [delimit, scan, uStep, uScan_copy]
  | cons b cur ih => simp [delimit, scan, uStep, ih]

private theorem uScan_incM_true (cur acc : List Bool) :
    scan uStep (fun _ => []) (.incM true) (delimit cur ++ acc) =
      delimit (incBits cur) ++ acc := by
  induction cur with
  | nil => simp [delimit, scan, uStep, uScan_copy]; rfl
  | cons b cur ih =>
    cases b
    · change [true, true] ++ scan uStep (fun _ => []) (.incM false) (delimit cur ++ acc) =
        delimit (true :: cur) ++ acc
      rw [uScan_incM_false]; rfl
    · change [true, false] ++ scan uStep (fun _ => []) (.incM true) (delimit cur ++ acc) =
        delimit (false :: incBits cur) ++ acc
      rw [ih]; rfl

private theorem uScan_skipRest_true (rest cur acc : List Bool) :
    scan uStep (fun _ => []) (.skipRest true) (delimit rest ++ (delimit cur ++ acc)) =
      delimit rest ++ (delimit (incBits cur) ++ acc) := by
  induction rest with
  | nil => simp [delimit, scan, uStep, uScan_incM_true]
  | cons b rest ih => simp [delimit, scan, uStep, ih]

private theorem uScan_skipRest_false (rest tail : List Bool) :
    scan uStep (fun _ => []) (.skipRest false) (delimit rest ++ tail) =
      delimit rest ++ (delimit [] ++ tail) := by
  induction rest with
  | nil => simp [delimit, scan, uStep, uScan_copy]
  | cons b rest ih => simp [delimit, scan, uStep, ih]

private theorem uScan_nil (tail : List Bool) :
    uScan (delimit [] ++ tail) = delimit [] ++ tail := by
  simp [uScan, delimit, scan, uStep, uScan_copy]

private theorem uScan_true (rest cur acc : List Bool) :
    uScan (delimit (true :: rest) ++ (delimit cur ++ acc)) =
      delimit rest ++ (delimit (incBits cur) ++ acc) := by
  simp [uScan, delimit, scan, uStep, uScan_skipRest_true]

private theorem uScan_false (rest cur acc : List Bool) :
    uScan (delimit (false :: rest) ++ (delimit cur ++ acc)) =
      delimit rest ++ (delimit [] ++ (delimit cur ++ acc)) := by
  simp [uScan, delimit, scan, uStep, uScan_skipRest_false]

private theorem uScan_ones (a m : ℕ) (rest acc : List Bool) :
    uScan^[a] (delimit (List.replicate a true ++ rest) ++
        (delimit (Computability.encodeNat m) ++ acc)) =
      delimit rest ++ (delimit (Computability.encodeNat (m + a)) ++ acc) := by
  induction a generalizing m with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply, List.replicate_succ, List.cons_append, uScan_true,
      incBits_encodeNat, ih (m + 1), show m + 1 + a = m + (a + 1) by omega]

private def unarySeq (as : List ℕ) : List Bool :=
  as.flatMap fun a => List.replicate a true ++ [false]

private theorem uScan_unarySeq (as : List ℕ) (acc : List Bool) (t : ℕ)
    (ht : (unarySeq as).length ≤ t) :
    uScan^[t] (delimit (unarySeq as) ++ (delimit [] ++ acc)) =
      delimit [] ++ (delimit [] ++
        ((as.reverse.map fun a => delimit (Computability.encodeNat a)).flatten ++ acc)) := by
  induction as generalizing acc t with
  | nil =>
    simp only [unarySeq, List.flatMap_nil, List.reverse_nil, List.map_nil, List.flatten_nil,
      List.nil_append]
    exact Function.iterate_fixed (uScan_nil _) t
  | cons a as ih =>
    have hlen : (unarySeq (a :: as)).length = a + 1 + (unarySeq as).length := by
      simp [unarySeq]; omega
    have hsplit : t = (t - (a + 1)) + (1 + a) := by omega
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    have hseq : unarySeq (a :: as) = List.replicate a true ++ (false :: unarySeq as) := by
      simp [unarySeq, List.append_assoc]
    rw [hseq]
    have h1 := uScan_ones a 0 (false :: unarySeq as) acc
    simp only [Nat.zero_add] at h1
    change uScan^[t - (a + 1)] (uScan (uScan^[a] (delimit (List.replicate a true ++
      (false :: unarySeq as)) ++ (delimit (Computability.encodeNat 0) ++ acc)))) = _
    rw [h1, uScan_false, ih (delimit (Computability.encodeNat a) ++ acc) (t - (a + 1)) (by omega)]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private def drop2 : List Bool → List Bool :=
  scan (fun (q : Fin 3) (b : Bool) =>
    match q with
    | 0 => (1, [])
    | 1 => (2, [])
    | 2 => (2, [b])) (fun _ => []) 0

private theorem drop2_eq (b₁ b₂ : Bool) (rest : List Bool) :
    drop2 (b₁ :: b₂ :: rest) = rest := by
  have h2 : ∀ l : List Bool, scan (fun (q : Fin 3) (b : Bool) =>
      match q with | 0 => (1, []) | 1 => (2, []) | 2 => (2, [b])) (fun _ => []) 2 l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [scan, ih]
  simp [drop2, scan, h2]

private def unarySeqToBinRev (x : List Bool) : List Bool :=
  let init := delimit x ++ [false]
  drop2 (uScan^[(bitEncode init).length + 1] init)

private theorem polyUnarySeqToBinRev : IsPolyTime unarySeqToBinRev := by
  have hinit : IsPolyTime fun x : List Bool => delimit x ++ [false] :=
    polyAppend polyDelimit (polyConst [false])
  have hu : IsPolyTime uScan := polyScan uStep (fun _ => []) .s0
  have hiter : IsPolyTime fun s : List Bool => uScan^[(bitEncode s).length + 1] s :=
    hu.iterate 9 (fun l => by
      rw [length_bitEncode_list, length_bitEncode_list]
      have := uScan_length_le l
      omega)
  exact (hinit.comp hiter).comp (polyScan _ _ _)

private theorem unarySeqToBinRev_eq (as : List ℕ) :
    unarySeqToBinRev (unarySeq as) =
      (as.reverse.map fun a => delimit (Computability.encodeNat a)).flatten := by
  have ht : (unarySeq as).length ≤ (bitEncode (delimit (unarySeq as) ++ [false])).length + 1 := by
    rw [length_bitEncode_list, List.length_append, length_delimit]
    simp
    omega
  have h := uScan_unarySeq as [] _ ht
  simp only [List.append_nil] at h
  unfold unarySeqToBinRev
  change drop2 (uScan^[_] (delimit (unarySeq as) ++ delimit [])) = _
  rw [h]
  exact drop2_eq false false _

/-! ### Enumerating six unary copies of `0, ..., n - 1` -/

private def stairs6 (x : List Bool) : List Bool :=
  (List.range x.length).flatMap fun v =>
    (List.replicate 6 (List.replicate v true ++ [false])).flatten

private inductive SLab
  | loop
  | copy (j : Fin 6)
  | back (j : Fin 6)
  | rev
  | done
  deriving DecidableEq

private instance : Fintype SLab where
  elems := ⟨↑([SLab.loop, .rev, .done] ++
    (List.finRange 6).map SLab.copy ++ (List.finRange 6).map SLab.back), by decide⟩
  complete l := by
    cases l with
    | loop | rev | done => decide
    | copy j => fin_cases j <;> decide
    | back j => fin_cases j <;> decide

private def sProg : SLab → TM2.Stmt (fun _ : Fin 5 => Bool) SLab Bool
  | .loop =>
    .pop 0 (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .copy 0) (.goto fun _ => .rev)
  | .copy j =>
    .pop 1 (fun _ o => o.isSome) <| .branch id
      (.push 2 (fun _ => true) <| .push 3 (fun _ => true) <| .goto fun _ => .copy j)
      (.push 3 (fun _ => false) <| .goto fun _ => .back j)
  | .back j =>
    .pop 2 (fun _ o => o.isSome) <| .branch id
      (.push 1 (fun _ => true) <| .goto fun _ => .back j)
      (if h : j.val < 5 then .goto fun _ => .copy ⟨j.val + 1, by omega⟩
       else .push 1 (fun _ => true) <| .goto fun _ => .loop)
  | .rev => moveB 3 4 some id .rev .done
  | .done => .halt

private def sStk (x c b o f : List Bool) : Fin 5 → List Bool
  | 0 => x
  | 1 => c
  | 2 => b
  | 3 => o
  | 4 => f

private theorem sStk_up0 (x c b o f l : List Bool) :
    update (sStk x c b o f) 0 l = sStk l c b o f := by
  funext k; fin_cases k <;> rfl

private theorem sStk_up1 (x c b o f l : List Bool) :
    update (sStk x c b o f) 1 l = sStk x l b o f := by
  funext k; fin_cases k <;> rfl

private theorem sStk_up2 (x c b o f l : List Bool) :
    update (sStk x c b o f) 2 l = sStk x c l o f := by
  funext k; fin_cases k <;> rfl

private theorem sStk_up3 (x c b o f l : List Bool) :
    update (sStk x c b o f) 3 l = sStk x c b l f := by
  funext k; fin_cases k <;> rfl

private theorem sProg_copy_run (j : Fin 6) (k : ℕ) (x b o : List Bool) (v : Bool) :
    Run sProg (k + 1) ⟨some (.copy j), v, sStk x (List.replicate k true) b o []⟩
      ⟨some (.back j), false,
        sStk x [] (List.replicate k true ++ b) (false :: (List.replicate k true ++ o)) []⟩ := by
  induction k generalizing b o v with
  | zero =>
    apply Run.single
    simp [sProg, TM2.stepAux, sStk, sStk_up1, sStk_up3]
  | succ k ih =>
    have h1 : Run sProg 1
        ⟨some (.copy j), v, sStk x (List.replicate (k + 1) true) b o []⟩
        ⟨some (.copy j), true, sStk x (List.replicate k true) (true :: b) (true :: o) []⟩ := by
      apply Run.single
      simp [sProg, TM2.stepAux, sStk, sStk_up1, sStk_up2, sStk_up3, List.replicate_succ]
    have h2 := ih (true :: b) (true :: o) true
    have hr1 : List.replicate k true ++ true :: b = List.replicate (k + 1) true ++ b := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    have hr2 : List.replicate k true ++ true :: o = List.replicate (k + 1) true ++ o := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hr1, hr2] at h2
    exact (h1.trans h2).of_eq (by omega)

private theorem sProg_back_run (j : Fin 6) (k : ℕ) (x c o : List Bool) (v : Bool) :
    Run sProg (k + 1) ⟨some (.back j), v, sStk x c (List.replicate k true) o []⟩
      ⟨some (if h : j.val < 5 then .copy ⟨j.val + 1, by omega⟩ else .loop), false,
        sStk x (if j.val < 5 then List.replicate k true ++ c
          else true :: (List.replicate k true ++ c)) [] o []⟩ := by
  induction k generalizing c v with
  | zero =>
    apply Run.single
    split_ifs <;> simp [sProg, TM2.stepAux, sStk, sStk_up1, sStk_up2, *]
  | succ k ih =>
    have h1 : Run sProg 1
        ⟨some (.back j), v, sStk x c (List.replicate (k + 1) true) o []⟩
        ⟨some (.back j), true, sStk x (true :: c) (List.replicate k true) o []⟩ := by
      apply Run.single
      simp [sProg, TM2.stepAux, sStk, sStk_up1, sStk_up2, List.replicate_succ]
    have h2 := ih (true :: c) true
    have hr : List.replicate k true ++ true :: c = List.replicate (k + 1) true ++ c := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hr] at h2
    exact (h1.trans h2).of_eq (by omega)

private theorem sProg_six_run (k : ℕ) (x acc : List Bool) (v : Bool) :
    Run sProg (12 * k + 12) ⟨some (.copy 0), v, sStk x (List.replicate k true) [] acc.reverse []⟩
      ⟨some .loop, false, sStk x (List.replicate (k + 1) true) []
        ((acc ++ (List.replicate 6 (List.replicate k true ++ [false])).flatten).reverse) []⟩ := by
  have oneStep (j : Fin 6) (w : List Bool) (b : Bool) :
      Run sProg (2 * k + 2) ⟨some (.copy j), b, sStk x (List.replicate k true) [] w.reverse []⟩
        ⟨some (if h : j.val < 5 then .copy ⟨j.val + 1, by omega⟩ else .loop), false,
          sStk x (if j.val < 5 then List.replicate k true else List.replicate (k + 1) true) []
            (w ++ (List.replicate k true ++ [false])).reverse []⟩ := by
    have r1 := sProg_copy_run j k x [] w.reverse b
    have r2 := sProg_back_run j k x [] (false :: (List.replicate k true ++ w.reverse)) false
    simp only [List.append_nil] at r1 r2
    have hrev : false :: (List.replicate k true ++ w.reverse) =
        (w ++ (List.replicate k true ++ [false])).reverse := by
      simp [List.reverse_append, List.reverse_replicate]
    have hrep : true :: List.replicate k true = List.replicate (k + 1) true := rfl
    rw [hrev] at r1 r2
    split_ifs at r2 ⊢
    · exact (r1.trans r2).of_eq (by omega)
    · rw [hrep] at r2
      exact (r1.trans r2).of_eq (by omega)
  let u := List.replicate k true ++ [false]
  have r0 := oneStep 0 acc v
  have r1 := oneStep 1 (acc ++ u) false
  have r2 := oneStep 2 (acc ++ u ++ u) false
  have r3 := oneStep 3 (acc ++ u ++ u ++ u) false
  have r4 := oneStep 4 (acc ++ u ++ u ++ u ++ u) false
  have r5 := oneStep 5 (acc ++ u ++ u ++ u ++ u ++ u) false
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
    Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte,
    show (⟨1, _⟩ : Fin 6) = 1 from rfl, show (⟨2, _⟩ : Fin 6) = 2 from rfl,
    show (⟨3, _⟩ : Fin 6) = 3 from rfl, show (⟨4, _⟩ : Fin 6) = 4 from rfl,
    show (⟨5, _⟩ : Fin 6) = 5 from rfl] at r0 r1 r2 r3 r4 r5
  have r := r0.trans (r1.trans (r2.trans (r3.trans (r4.trans r5))))
  have heq : acc ++ u ++ u ++ u ++ u ++ u ++ u = acc ++ (List.replicate 6 u).flatten := by
    simp [List.replicate_succ, List.append_assoc]
  rw [heq] at r
  exact r.of_eq (by omega)

private theorem sProg_loop_run (x : List Bool) (k : ℕ) (acc : List Bool) (v : Bool) :
    RunLe sProg ((x.length + 1) * (12 * (k + x.length) + 13))
      ⟨some .loop, v, sStk x (List.replicate k true) [] acc.reverse []⟩
      ⟨some .rev, false, sStk [] (List.replicate (k + x.length) true) []
        ((acc ++ (List.range' k x.length).flatMap fun j =>
          (List.replicate 6 (List.replicate j true ++ [false])).flatten).reverse) []⟩ := by
  induction x generalizing k acc v with
  | nil =>
    have h1 : Run sProg 1 ⟨some .loop, v, sStk [] (List.replicate k true) [] acc.reverse []⟩
        ⟨some .rev, false, sStk [] (List.replicate k true) [] acc.reverse []⟩ := by
      apply Run.single
      simp [sProg, TM2.stepAux, sStk, sStk_up0]
    simpa using h1.le (by omega)
  | cons b x ih =>
    have h1 : Run sProg 1 ⟨some .loop, v, sStk (b :: x) (List.replicate k true) [] acc.reverse []⟩
        ⟨some (.copy 0), true, sStk x (List.replicate k true) [] acc.reverse []⟩ := by
      apply Run.single
      simp [sProg, TM2.stepAux, sStk, sStk_up0]
    have h2 := sProg_six_run k x acc true
    have h3 := ih (k + 1)
      (acc ++ (List.replicate 6 (List.replicate k true ++ [false])).flatten) false
    have hrange : List.range' k (b :: x).length = k :: List.range' (k + 1) x.length := by
      simp [List.range'_succ]
    have hadd : k + (b :: x).length = k + 1 + x.length := by simp; omega
    rw [hrange, List.flatMap_cons, hadd, ← List.append_assoc]
    refine (((h1.trans h2).le le_rfl).trans h3).mono ?_
    simp only [List.length_cons]
    nlinarith

private theorem length_stairs6 (x : List Bool) :
    (stairs6 x).length ≤ 6 * (x.length + 1) ^ 2 := by
  unfold stairs6
  rw [List.length_flatMap]
  have hle : ∀ v ∈ List.range x.length,
      ((List.replicate 6 (List.replicate v true ++ [false])).flatten).length ≤
        6 * (x.length + 1) := by
    intro v hv
    rw [List.mem_range] at hv
    simp
    omega
  have hsum := List.sum_le_length_nsmul _ (6 * (x.length + 1)) (fun a ha => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
    exact hle v hv)
  simp only [List.length_map, List.length_range, smul_eq_mul] at hsum
  nlinarith

private theorem polyStairs6 : IsPolyTime stairs6 := by
  let comp : Cslib.Complexity.Host.Comp := {
    K := Fin 5, Γ := fun _ => Bool, L := SLab, prog := sProg,
    ks := [0, 1, 2, 3, 4], ks_nodup := by decide, mem_ks := by decide }
  refine Cslib.Complexity.Host.isPolyTime_reduction (c := comp) (cX := 0) (cO := 4) (gX := id)
    (start := .loop) (done := .done) (Equiv.refl Bool) stairs6
    (Polynomial.C 25 * (Polynomial.X + 1) ^ 2) rfl fun x => ?_
  have hinit : update (fun _ : Fin 5 => ([] : List Bool)) 0 (x.map id) = sStk x [] [] [] [] := by
    funext k; fin_cases k <;> simp [sStk]
  rw [hinit]
  have h1 := sProg_loop_run x 0 [] false
  simp only [Nat.zero_add, List.nil_append, ← List.range_eq_range'] at h1
  obtain ⟨v', S', h2, -, ho, -⟩ := moveB_run (M := sProg) (self := SLab.rev) (next := .done)
    (a := (3 : Fin 5)) (b := 4) (d := some) (g := id) rfl (by decide)
    (stairs6 x).reverse (stairs6 x).reverse [] false
    (sStk [] (List.replicate x.length true) [] (stairs6 x).reverse [])
    (by simp [sStk]) (by simp [IsBitBlock]) rfl
  refine ⟨v', S', (h1.trans (h2.le le_rfl)).mono ?_, ?_⟩
  · have hlen := length_stairs6 x
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, List.length_reverse]
    nlinarith
  · rw [ho]; simp [sStk, Equiv.refl]

/-! ### Extracting fields of `Path.encodeP` and assembling the reduction -/

private def fieldStep (target : Fin 4) (q : Fin 4) (b : Bool) : Fin 4 × List Bool :=
  if h : q = 3 then (3, if target = 3 then [b] else [])
  else if b then (q, if q = target then [true] else [])
  else (⟨q.val + 1, by omega⟩, [])

private def extractField (target : Fin 4) : List Bool → List Bool :=
  scan (fieldStep target) (fun _ => []) 0

private theorem polyExtractField (target : Fin 4) : IsPolyTime (extractField target) :=
  polyScan _ _ _

private theorem scan_field_3 (target : Fin 4) (l : List Bool) :
    scan (fieldStep target) (fun _ => []) 3 l = if target = 3 then l else [] := by
  induction l with
  | nil => split_ifs <;> rfl
  | cons b l ih =>
    simp only [scan, fieldStep, ↓reduceDIte, ih]
    split_ifs <;> simp

private theorem scan_field_ones (target q : Fin 4) (hq : q ≠ 3) (k : ℕ) (r : List Bool) :
    scan (fieldStep target) (fun _ => []) q (List.replicate k true ++ false :: r) =
      (if q = target then List.replicate k true else []) ++
        scan (fieldStep target) (fun _ => []) ⟨q.val + 1, by omega⟩ r := by
  induction k with
  | zero => simp [scan, fieldStep, hq]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, scan, fieldStep, hq, ↓reduceDIte, ↓reduceIte,
      ih]
    split_ifs <;> simp

private theorem extractField_encodeP (s t n : ℕ) (es : List (ℕ × ℕ)) :
    extractField 0 (encodeP s t n es) = List.replicate s true ∧
    extractField 1 (encodeP s t n es) = List.replicate t true ∧
    extractField 2 (encodeP s t n es) = List.replicate n true ∧
    extractField 3 (encodeP s t n es) =
      es.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false]) := by
  have henc : encodeP s t n es = List.replicate s true ++ false ::
      (List.replicate t true ++ false :: (List.replicate n true ++ false ::
        es.flatMap fun e =>
          List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false]))) := rfl
  rw [henc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [extractField, scan_field_ones _ 0 (by decide),
      scan_field_ones _ 1 (by decide), scan_field_ones _ 2 (by decide),
      scan_field_3, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (⟨1, _⟩ : Fin 4) = 1 from rfl, show (⟨2, _⟩ : Fin 4) = 2 from rfl,
      show (⟨3, _⟩ : Fin 4) = 3 from rfl] <;>
    simp

private def encSingle (target : Fin 4) (x : List Bool) : List Bool :=
  field true false (unarySeqToBinRev (extractField target x ++ [false]))

private theorem polyEncSingle (target : Fin 4) : IsPolyTime (encSingle target) :=
  ((polyAppend (polyExtractField target) (polyConst [false])).comp polyUnarySeqToBinRev).comp
    (polyField true false)

private theorem encSingle_encodeP (s t n : ℕ) (es : List (ℕ × ℕ)) :
    encSingle 0 (encodeP s t n es) = Computability.encodeNat s ∧
    encSingle 1 (encodeP s t n es) = Computability.encodeNat t ∧
    encSingle 2 (encodeP s t n es) = Computability.encodeNat n := by
  obtain ⟨h0, h1, h2, -⟩ := extractField_encodeP s t n es
  have hrun (k : ℕ) :
      field true false (unarySeqToBinRev (List.replicate k true ++ [false])) =
        Computability.encodeNat k := by
    have hseq : List.replicate k true ++ [false] = unarySeq [k] := by simp [unarySeq]
    rw [hseq, unarySeqToBinRev_eq]
    simpa using field_delimit true false (Computability.encodeNat k) []
  exact ⟨by unfold encSingle; rw [h0, hrun], by unfold encSingle; rw [h1, hrun],
    by unfold encSingle; rw [h2, hrun]⟩

private def encFramedEdge (f g : List Bool → List Bool) (x : List Bool) : List Bool :=
  delimit (delimit (f x) ++ g x)

private theorem polyEncFramedEdge {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (encFramedEdge f g) :=
  (polyAppend (hf.comp polyDelimit) hg).comp polyDelimit

public def reduceComp (x : List Bool) : List Bool :=
  delimit (mul4Add 2 (encSingle 2 x)) ++
    (encFramedEdge (mul4Add 0 ∘ encSingle 2) (mul4Add 3 ∘ encSingle 1) x ++
      (encFramedEdge (mul4Add 0 ∘ encSingle 2) (mul4Add 1 ∘ encSingle 2) x ++
        encFramedEdge (mul4Add 0 ∘ encSingle 0) (mul4Add 1 ∘ encSingle 2) x)) ++
    roleScan internalRole (unarySeqToBinRev (stairs6 (extractField 2 x))) ++
    roleScan arcRole (unarySeqToBinRev (extractField 3 x))

@[expose] public def reduceSat (x : List Bool) : List Bool :=
  reduceComp (reduceHam x)

private theorem polyReduceComp : IsPolyTime reduceComp := by
  have h0 := polyEncSingle 0
  have h1 := polyEncSingle 1
  have h2 := polyEncSingle 2
  have hhdr : IsPolyTime fun x => delimit (mul4Add 2 (encSingle 2 x)) :=
    (h2.comp (polyMul4Add 2)).comp polyDelimit
  have hbr : IsPolyTime fun x =>
      encFramedEdge (mul4Add 0 ∘ encSingle 2) (mul4Add 3 ∘ encSingle 1) x ++
        (encFramedEdge (mul4Add 0 ∘ encSingle 2) (mul4Add 1 ∘ encSingle 2) x ++
          encFramedEdge (mul4Add 0 ∘ encSingle 0) (mul4Add 1 ∘ encSingle 2) x) :=
    polyAppend (polyEncFramedEdge (h2.comp (polyMul4Add 0)) (h1.comp (polyMul4Add 3)))
      (polyAppend (polyEncFramedEdge (h2.comp (polyMul4Add 0)) (h2.comp (polyMul4Add 1)))
        (polyEncFramedEdge (h0.comp (polyMul4Add 0)) (h2.comp (polyMul4Add 1))))
  have hint : IsPolyTime fun x =>
      roleScan internalRole (unarySeqToBinRev (stairs6 (extractField 2 x))) :=
    (((polyExtractField 2).comp polyStairs6).comp polyUnarySeqToBinRev).comp
      (polyRoleScan internalRole)
  have harc : IsPolyTime fun x =>
      roleScan arcRole (unarySeqToBinRev (extractField 3 x)) :=
    ((polyExtractField 3).comp polyUnarySeqToBinRev).comp (polyRoleScan arcRole)
  exact polyAppend (polyAppend (polyAppend hhdr hbr) hint) harc

public theorem reduceComp_encodeP (s t n : ℕ) (es : List (ℕ × ℕ)) :
    reduceComp (encodeP s t n es) = bitEncode (compInst s t n es) := by
  obtain ⟨-, -, hn, hes⟩ := extractField_encodeP s t n es
  obtain ⟨hS, hT, hN⟩ := encSingle_encodeP s t n es
  have hst : stairs6 (List.replicate n true) =
      unarySeq ((List.range n).flatMap fun v => List.replicate 6 v) := by
    simp only [stairs6, List.length_replicate, unarySeq, List.flatMap_assoc, List.flatMap_replicate]
  have hst_rev : ((List.range n).flatMap fun v => List.replicate 6 v).reverse =
      (List.range n).reverse.flatMap fun v => List.replicate 6 v := by
    rw [List.reverse_flatMap]
    simp only [Function.comp_def, List.reverse_replicate]
  have hst_bin : unarySeqToBinRev (stairs6 (extractField 2 (encodeP s t n es))) =
      (List.range n).reverse.flatMap fun v =>
        (List.replicate 6 (delimit (Computability.encodeNat v))).flatten := by
    rw [hn, hst, unarySeqToBinRev_eq, hst_rev]
    rw [List.map_flatMap, List.flatten_eq_flatMap, List.flatMap_assoc]
    congr 1
  have hes_seq : extractField 3 (encodeP s t n es) =
      unarySeq (es.flatMap fun e => [e.1, e.2]) := by
    rw [hes, unarySeq, List.flatMap_assoc]
    congr 1
    funext e
    simp [List.append_assoc]
  have hes_rev : (es.flatMap fun e => [e.1, e.2]).reverse =
      es.reverse.flatMap fun e => [e.2, e.1] := by
    rw [List.reverse_flatMap]
    congr 1
  have hes_bin : unarySeqToBinRev (extractField 3 (encodeP s t n es)) =
      es.reverse.flatMap fun e =>
        delimit (Computability.encodeNat e.2) ++ delimit (Computability.encodeNat e.1) := by
    rw [hes_seq, unarySeqToBinRev_eq, hes_rev, List.map_flatMap, List.flatten_eq_flatMap,
      List.flatMap_assoc]
    congr 1
    funext e
    simp
  have hinst : bitEncode (compInst s t n es) =
      delimit (Computability.encodeNat (4 * n + 2)) ++
        (bitEncode (bridgeEdges s t n) ++ bitEncode (internalEdges n) ++
          bitEncode (arcEdges es)) := by
    change delimit (Computability.encodeNat (4 * n + 2)) ++
      bitEncode (bridgeEdges s t n ++ internalEdges n ++ arcEdges es) = _
    simp only [bitEncode_eq_flatMap, List.flatMap_append]
  have hbr_eq :
      encFramedEdge (mul4Add 0 ∘ encSingle 2) (mul4Add 3 ∘ encSingle 1) (encodeP s t n es) ++
        (encFramedEdge (mul4Add 0 ∘ encSingle 2) (mul4Add 1 ∘ encSingle 2) (encodeP s t n es) ++
          encFramedEdge (mul4Add 0 ∘ encSingle 0) (mul4Add 1 ∘ encSingle 2) (encodeP s t n es)) =
      bitEncode (bridgeEdges s t n) := by
    simp only [encFramedEdge, Function.comp_apply, hS, hT, hN, mul4Add_encodeNat, bridgeEdges,
      bitEncode_cons, Fin.val_zero, Fin.val_one, show (3 : Fin 4).val = 3 from rfl, Nat.add_zero]
    change delimit (bitEncode (4 * n, 4 * t + 3)) ++
      (delimit (bitEncode (4 * n, 4 * n + 1)) ++ delimit (bitEncode (4 * s, 4 * n + 1))) =
      delimit (bitEncode (4 * n, 4 * t + 3)) ++
        (delimit (bitEncode (4 * n, 4 * n + 1)) ++ (delimit (bitEncode (4 * s, 4 * n + 1)) ++ []))
    simp
  rw [reduceComp, hN, mul4Add_encodeNat, hbr_eq, hst_bin, internalScan_eq, hes_bin, arcScan_eq,
    hinst]
  simp only [internalEdges, Fin.val_two, List.append_assoc]

public theorem reduceComp_correct {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n)
    (hnd : es.Nodup) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    hamPathDec (encodeP s t n es) =
      hamiltonianCircuitComparabilityDec (reduceComp (encodeP s t n es)) := by
  classical
  rw [Bool.eq_iff_iff, hamPathDec_encodeP, reduceComp_encodeP]
  simp only [hamiltonianCircuitComparabilityDec, bitDecode_bitEncode, decide_eq_true_eq,
    compInst_wellFormed hs ht hnd hes, true_and, compInst_feasible_iff hs ht hes]

/-- **SAT reduces to HAMILTONIAN CIRCUIT on comparability graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37], comment; Krishnamoorthy
(1975); Johnson (1985), Table 1. -/
public theorem satDec_polyManyOneRed_hamiltonianCircuitComparability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitComparabilityDec := by
  refine ⟨reduceSat, isPolyTime_reduceHam.comp polyReduceComp, fun x => ?_⟩
  apply (satDec_eq_hamPathDec_reduceHam x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [reduceSat, reduceHam, hd, toHam]
    exact reduceComp_correct (Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)))
      (Nat.lt_succ_self _) (hamEdges_nodup φ) (fun e he =>
        let h := EmitHam.hamEdges_bound φ e he
        ⟨Nat.lt_succ_of_le h.1, Nat.lt_succ_of_le h.2⟩)
  | none =>
    simp only [reduceSat, reduceHam, hd, noHam]
    exact reduceComp_correct (by decide) (by decide) List.nodup_nil (by simp)

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability
