/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPerfectDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.Karp.HamPathEmitSpec
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# SAT reduces to HAMILTONIAN CIRCUIT for perfect graphs

The reduction is derived here from the proved SAT-to-HAMPATH reduction
(`Cslib.Complexity.Karp.reduceHam`). Given a directed HAMPATH instance `(s, t, n, es)` on
`0, ..., n - 1` with `n ≥ 1`, each vertex `i` is split into a four-vertex path
`4i + 2 - 4i + 3 - 4i + 4 - 4i + 5`, and two bridge vertices `0` and `1` close the path with edges
`(0, 1)`, `(4s + 2, 1)`, and `(0, 4t + 5)`. Each directed arc `(u, v) ∈ es` becomes an edge
`(4v + 2, 4u + 5)` from the exit of `u` to the entry of `v`, deduplicated by keeping each pair at
its first occurrence.

Every emitted edge joins an even vertex to an odd vertex, so the graph is bipartite and therefore
perfect (every induced subgraph has chromatic number equal to its clique number, in `{0, 1, 2}`).
Since `0`, `1`, `4i + 3`, and `4i + 4` all have degree `2`, any Hamiltonian cycle must traverse
the bridge `4t + 5 - 0 - 1 - 4s + 2` and every four-vertex block in the same orientation, yielding
a directed Hamiltonian path from `s` to `t`.

The bitstring translation `translate` is polynomial-time on all bitstrings and is correct on
well-formed `Path.encodeP s t n es` encodings as produced by `Cslib.Complexity.Karp.reduceHam`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPerfect

open SimpleGraph Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)
open HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted (IsPerfect)

/-! ### Bipartite graphs are perfect -/

private theorem isPerfect_of_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hb : G.IsBipartite) : IsPerfect G := by
  classical
  intro s
  let H := G.induce s
  have hcol2 : H.Colorable 2 := hb.of_hom (SimpleGraph.Embedding.induce s).toHom
  have hle2 : H.chromaticNumber ≤ 2 := hcol2.chromaticNumber_le
  have hclq : (H.cliqueNum : ℕ∞) ≤ H.chromaticNumber := SimpleGraph.cliqueNum_le_chromaticNumber
  rcases isEmpty_or_nonempty s with hs | hs
  · have hzero : H.chromaticNumber = 0 := SimpleGraph.chromaticNumber_eq_zero_of_isEmpty
    rw [hzero] at hclq ⊢
    exact (le_antisymm hclq bot_le).symm
  · by_cases hedge : ∃ u v : s, H.Adj u v
    · obtain ⟨u, v, huv⟩ := hedge
      have hcl : H.IsClique (({u, v} : Finset s) : Set s) := by
        simpa [Finset.coe_pair] using SimpleGraph.isClique_pair.mpr fun _ => huv
      have hcard := hcl.card_le_cliqueNum
      rw [Finset.card_pair (H.ne_of_adj huv)] at hcard
      have hge2 : (2 : ℕ∞) ≤ (H.cliqueNum : ℕ∞) := by exact_mod_cast hcard
      exact le_antisymm (hle2.trans hge2) hclq
    · push Not at hedge
      have hbot : H = ⊥ := by
        ext u v
        simp [hedge u v]
      have hchi1 : H.chromaticNumber = 1 :=
        SimpleGraph.chromaticNumber_eq_one_iff.mpr ⟨hbot, hs⟩
      have hclq1 : H.cliqueNum = 1 := by
        rw [hbot]
        exact SimpleGraph.cliqueNum_bot s
      rw [hchi1, hclq1]
      rfl

/-! ### Bipartite four-vertex split construction -/

private abbrev Arc := ℕ × ℕ

private def vIn (i : ℕ) : ℕ := 4 * i + 2
private def vMidA (i : ℕ) : ℕ := 4 * i + 3
private def vMidB (i : ℕ) : ℕ := 4 * i + 4
private def vOut (i : ℕ) : ℕ := 4 * i + 5

private def bridgeEdges (s t : ℕ) : List Arc :=
  [(0, 1), (vIn s, 1), (0, vOut t)]

private def gadgetEdges (i : ℕ) : List Arc :=
  [(vIn i, vMidA i), (vMidB i, vMidA i), (vMidB i, vOut i)]

private def arcEdge (e : Arc) : Arc :=
  (vIn e.2, vOut e.1)

private def firstOccs (es : List Arc) : List Arc :=
  (List.range es.length).flatMap fun i =>
    if ∀ j < i, es.getD j (0, 0) ≠ es.getD i (0, 0) then [arcEdge (es.getD i (0, 0))] else []

private def targetEdges (s t n : ℕ) (es : List Arc) : List Arc :=
  bridgeEdges s t ++ ((List.range n).flatMap gadgetEdges ++ firstOccs es)

private abbrev targetGraph (s t n : ℕ) (es : List Arc) : HamiltonianCycleUndirectedInstance :=
  (4 * n + 2, targetEdges s t n es)

private theorem mem_firstOccs {es : List Arc} {a : Arc} :
    a ∈ firstOccs es ↔ ∃ e ∈ es, arcEdge e = a := by
  classical
  simp only [firstOccs, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, ha⟩
    split_ifs at ha with h
    · simp only [List.mem_singleton] at ha
      refine ⟨es.getD i (0, 0), ?_, ha.symm⟩
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    · simp at ha
  · rintro ⟨e, he, rfl⟩
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp he
    have hex : ∃ i, i < es.length ∧ es.getD i (0, 0) = e :=
      ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk]; exact hke⟩
    let i := Nat.find hex
    obtain ⟨hi, hie⟩ := Nat.find_spec hex
    refine ⟨i, hi, ?_⟩
    have hmin : ∀ j < i, es.getD j (0, 0) ≠ es.getD i (0, 0) := by
      intro j hj heq
      exact Nat.find_min hex hj ⟨hj.trans hi, heq.trans hie⟩
    rw [ite_eq_left hmin, hie]
    simp

private theorem nodup_firstOccs (es : List Arc) : (firstOccs es).Nodup := by
  classical
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro i _
    split_ifs <;> simp
  · refine List.pairwise_lt_range.imp_of_mem ?_
    intro i j _ _ hij
    apply List.disjoint_left.mpr
    intro a hi hj
    dsimp only at hi hj
    split_ifs at hi with hfi
    · split_ifs at hj with hfj
      · simp only [List.mem_singleton] at hi hj
        have hpair : arcEdge (es.getD i (0, 0)) = arcEdge (es.getD j (0, 0)) :=
          hi.symm.trans hj
        have heq : es.getD i (0, 0) = es.getD j (0, 0) := by
          simp only [arcEdge, vIn, vOut, Prod.mk.injEq] at hpair
          exact Prod.ext (by omega) (by omega)
        exact hfj i hij heq
      · simp at hj
    · simp at hi

private theorem mem_targetEdges {s t n a b : ℕ} {es : List Arc} :
    (a, b) ∈ targetEdges s t n es ↔
      (a = 0 ∧ b = 1) ∨ (a = vIn s ∧ b = 1) ∨ (a = 0 ∧ b = vOut t) ∨
      (∃ i < n, (a = vIn i ∧ b = vMidA i) ∨ (a = vMidB i ∧ b = vMidA i) ∨
        (a = vMidB i ∧ b = vOut i)) ∨
      (∃ u v, (u, v) ∈ es ∧ a = vIn v ∧ b = vOut u) := by
  simp only [targetEdges, bridgeEdges, gadgetEdges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, List.mem_flatMap, List.mem_range, mem_firstOccs,
    arcEdge, Prod.exists]
  constructor
  · rintro ((h | h | h) | ⟨i, hi, h | h | h⟩ | ⟨u, v, huv, ha, hb⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inl h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inl h)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr h)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, v, huv, ha.symm, hb.symm⟩)))
  · rintro (h | h | h | ⟨i, hi, h | h | h⟩ | ⟨u, v, huv, ha, hb⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl ⟨i, hi, Or.inl h⟩)
    · exact Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inl h)⟩)
    · exact Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr h)⟩)
    · exact Or.inr (Or.inr ⟨u, v, huv, ha.symm, hb.symm⟩)

private theorem parity_of_mem_targetEdges {s t n a b : ℕ} {es : List Arc}
    (h : (a, b) ∈ targetEdges s t n es) : a % 2 = 0 ∧ b % 2 = 1 := by
  rw [mem_targetEdges] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨i, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨u, v, _, rfl, rfl⟩ <;>
    simp only [vIn, vMidA, vMidB, vOut] <;>
    exact ⟨by first | decide | omega, by first | decide | omega⟩

private theorem targetGraph_bipartite (s t n : ℕ) (es : List Arc) :
    (Graph (targetGraph s t n es)).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun x : Fin (4 * n + 2) => (⟨x.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ?_⟩
  intro x y hxy
  rw [Graph, edgeGraph, SimpleGraph.fromRel_adj] at hxy
  rcases hxy.2 with h | h
  · have hp := parity_of_mem_targetEdges h
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  · have hp := parity_of_mem_targetEdges h
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    omega

private theorem targetGraph_wellFormed {s t n : ℕ} {es : List Arc}
    (hs : s < n) (ht : t < n) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (targetGraph s t n es) := by
  refine ⟨⟨Nat.zero_lt_succ _, ?_, ?_⟩,
    isPerfect_of_isBipartite (targetGraph_bipartite s t n es)⟩
  · refine List.nodup_append.mpr ⟨?_, List.nodup_append.mpr ⟨?_, nodup_firstOccs es, ?_⟩, ?_⟩
    · simp only [bridgeEdges, vIn, vOut, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
      omega
    · refine List.nodup_flatMap.mpr ⟨?_, List.nodup_range.pairwise_of_forall_ne ?_⟩
      · intro i _
        simp only [gadgetEdges, vIn, vMidA, vMidB, vOut, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
        omega
      · intro i _ j _ hij
        apply List.disjoint_left.mpr
        rintro ⟨a, b⟩ hi hj
        simp only [gadgetEdges, vIn, vMidA, vMidB, vOut, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq] at hi hj
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rintro ⟨a, b⟩ hg _ hf rfl
      obtain ⟨i, _, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨⟨u, v⟩, _, hf⟩ := mem_firstOccs.mp hf
      simp only [gadgetEdges, arcEdge, vIn, vMidA, vMidB, vOut, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at hg hf
      rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rintro ⟨a, b⟩ hbr _ hrest rfl
      simp only [bridgeEdges, vIn, vOut, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hbr
      rcases List.mem_append.mp hrest with hg | hf
      · obtain ⟨i, _, hg⟩ := List.mem_flatMap.mp hg
        simp only [gadgetEdges, vIn, vMidA, vMidB, vOut, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq] at hg
        rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hg with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · obtain ⟨⟨u, v⟩, _, hf⟩ := mem_firstOccs.mp hf
        simp only [arcEdge, vIn, vOut, Prod.mk.injEq] at hf
        rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rintro ⟨a, b⟩ h
    have hp := parity_of_mem_targetEdges h
    have hlt : a < 4 * n + 2 ∧ b < 4 * n + 2 := by
      rw [mem_targetEdges] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨u, v, huv, rfl, rfl⟩
      · omega
      · simp only [vIn]; omega
      · simp only [vOut]; omega
      · simp only [vIn, vMidA]; omega
      · simp only [vMidB, vMidA]; omega
      · simp only [vMidB, vOut]; omega
      · have := hb _ huv
        simp only [vIn, vOut]; omega
    refine ⟨hlt.1, hlt.2, by omega, fun hrev => ?_⟩
    have hpr := parity_of_mem_targetEdges hrev
    omega

/-! ### Cycle characterization and forward direction -/

private theorem adj_targetGraph {s t n : ℕ} {es : List Arc}
    {x y : Fin (4 * n + 2)} :
    (Graph (targetGraph s t n es)).Adj x y ↔
      (x.val, y.val) ∈ targetEdges s t n es ∨ (y.val, x.val) ∈ targetEdges s t n es := by
  rw [Graph, edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro heq
    rw [heq] at h
    rcases h with h | h <;> have hp := parity_of_mem_targetEdges h <;> omega

private theorem fin_sub_val_eq_one_iff {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i j : Fin N) :
    (j - i).val = 1 ↔ j = i + 1 := by
  have h1 : (1 : Fin N).val = 1 := by
    change 1 % N = 1
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro h
    have hji : j - i = 1 := Fin.ext (h.trans h1.symm)
    rw [← hji]
    abel
  · rintro rfl
    rw [add_sub_cancel_left]
    exact h1

private theorem isHamiltonian_of_cycle {N : ℕ} [NeZero N] (hN : 3 ≤ N) {G : SimpleGraph (Fin N)}
    (q : Fin N → Fin N) (hq : Function.Injective q)
    (hadj : ∀ i : Fin N, G.Adj (q i) (q (i + 1))) : G.IsHamiltonian := by
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simpa), Fintype.card_fin]
  refine ⟨⟨⟨q, ?_⟩, hq⟩⟩
  intro i j hij
  rcases SimpleGraph.cycleGraph_adj'.mp hij with h | h
  · rw [fin_sub_val_eq_one_iff (by omega)] at h
    subst h
    exact (hadj j).symm
  · rw [fin_sub_val_eq_one_iff (by omega)] at h
    subst h
    exact hadj i

private theorem forward {s t n : ℕ} {es : List Arc} {p : List ℕ}
    (hn : 1 ≤ n) (hp : IsHamPath n es s t p) :
    HamiltonianCycleUndirectedFeasible (targetGraph s t n es) := by
  obtain ⟨hnd, hlen, hbound, hhead, hlast, hchain⟩ := hp
  have hp0 : p[0]'(by omega) = s := by
    rw [List.head?_eq_some_head (by intro h; simp [h] at hlen; omega),
      List.head_eq_getElem] at hhead
    exact Option.some.inj hhead
  have hplast : p[n - 1]'(by omega) = t := by
    rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at hlen; omega),
      List.getLast_eq_getElem] at hlast
    have he := Option.some.inj hlast
    simpa [hlen] using he
  have hpk : ∀ k (hk : k < n), p[k]'(by omega) < n := fun k hk =>
    hbound _ (List.getElem_mem (by omega))
  let q : Fin (4 * n + 2) → Fin (4 * n + 2) := fun i =>
    if h0 : i.val = 0 then ⟨0, by omega⟩
    else if h1 : i.val = 1 then ⟨1, by omega⟩
    else
      let k := (i.val - 2) / 4
      let r := (i.val - 2) % 4
      ⟨4 * p[k]'(by omega) + 2 + r, by have := hpk k (by omega); omega⟩
  have hq_val : ∀ i : Fin (4 * n + 2),
      (i.val = 0 → (q i).val = 0) ∧
      (i.val = 1 → (q i).val = 1) ∧
      (2 ≤ i.val → (q i).val = 4 * p[(i.val - 2) / 4]'(by omega) + 2 + (i.val - 2) % 4) := by
    intro i
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · dsimp only [q]; rw [dite_eq_left h]
    · have h0 : i.val ≠ 0 := by omega
      dsimp only [q]; rw [dite_eq_right h0, dite_eq_left h]
    · have h0 : i.val ≠ 0 := by omega
      have h1 : i.val ≠ 1 := by omega
      dsimp only [q]; rw [dite_eq_right h0, dite_eq_right h1]
  change 3 ≤ 4 * n + 2 ∧ (Graph (4 * n + 2, targetEdges s t n es)).IsHamiltonian
  refine ⟨by omega, isHamiltonian_of_cycle (by omega) q ?_ ?_⟩
  · intro i j hij
    have hv := congrArg Fin.val hij
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · by_cases hj1 : j.val = 1
        · rw [(hq_val i).1 hi0, (hq_val j).2.1 hj1] at hv; omega
        · rw [(hq_val i).1 hi0, (hq_val j).2.2 (by omega)] at hv; omega
    · by_cases hi1 : i.val = 1
      · by_cases hj0 : j.val = 0
        · rw [(hq_val i).2.1 hi1, (hq_val j).1 hj0] at hv; omega
        · by_cases hj1 : j.val = 1
          · exact Fin.ext (by omega)
          · rw [(hq_val i).2.1 hi1, (hq_val j).2.2 (by omega)] at hv; omega
      · by_cases hj0 : j.val = 0
        · rw [(hq_val i).2.2 (by omega), (hq_val j).1 hj0] at hv; omega
        · by_cases hj1 : j.val = 1
          · rw [(hq_val i).2.2 (by omega), (hq_val j).2.1 hj1] at hv; omega
          · rw [(hq_val i).2.2 (by omega), (hq_val j).2.2 (by omega)] at hv
            have hr : (i.val - 2) % 4 = (j.val - 2) % 4 := by omega
            have hp_eq : p[(i.val - 2) / 4]'(by omega) = p[(j.val - 2) / 4]'(by omega) := by omega
            have hk_eq : (i.val - 2) / 4 = (j.val - 2) / 4 := by
              have hinj := List.nodup_iff_injective_getElem.mp hnd
              have hfin : (⟨(i.val - 2) / 4, by omega⟩ : Fin p.length) =
                  ⟨(j.val - 2) / 4, by omega⟩ := hinj hp_eq
              exact congrArg Fin.val hfin
            exact Fin.ext (by omega)
  · intro i
    rw [adj_targetGraph]
    have h1val : (1 : Fin (4 * n + 2)).val = 1 := by
      change 1 % (4 * n + 2) = 1
      exact Nat.mod_eq_of_lt (by omega)
    have hnext : (i + 1).val = if i.val + 1 < 4 * n + 2 then i.val + 1 else 0 := by
      rw [Fin.val_add, h1val]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [show i.val + 1 = 4 * n + 2 by omega, Nat.mod_self]
    by_cases hi0 : i.val = 0
    · left
      have h1' : (i + 1).val = 1 := by rw [hnext, hi0, ite_eq_left (by omega)]
      rw [(hq_val i).1 hi0, (hq_val (i + 1)).2.1 h1']
      exact mem_targetEdges.mpr (Or.inl ⟨rfl, rfl⟩)
    · by_cases hi1 : i.val = 1
      · right
        have h2 : (i + 1).val = 2 := by rw [hnext, hi1, ite_eq_left (by omega)]
        rw [(hq_val i).2.1 hi1, (hq_val (i + 1)).2.2 (by rw [h2])]
        simp only [h2, Nat.sub_self, Nat.zero_div, Nat.zero_mod, Nat.add_zero, hp0]
        exact mem_targetEdges.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · by_cases hilast : i.val = 4 * n + 1
        · right
          have h0' : (i + 1).val = 0 := by rw [hnext, hilast, ite_eq_right (by omega)]
          rw [(hq_val (i + 1)).1 h0', (hq_val i).2.2 (by omega)]
          have hk : (i.val - 2) / 4 = n - 1 := by omega
          have hr : (i.val - 2) % 4 = 3 := by omega
          simp only [hk, hr, hplast]
          exact mem_targetEdges.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [vOut]⟩)))
        · have hi2 : 2 ≤ i.val := by omega
          have hlt : i.val + 1 < 4 * n + 2 := by omega
          have hsucc : (i + 1).val = i.val + 1 := by rw [hnext, ite_eq_left hlt]
          rw [(hq_val i).2.2 hi2, (hq_val (i + 1)).2.2 (by rw [hsucc]; omega)]
          let k := (i.val - 2) / 4
          let r := (i.val - 2) % 4
          have hklt : k < n := by omega
          have hrlt : r < 4 := Nat.mod_lt _ (by decide)
          have hmod_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
          rcases hmod_cases with hr0 | hr1 | hr2 | hr3
          · left
            have hk' : ((i + 1).val - 2) / 4 = k := by rw [hsucc]; omega
            have hr' : ((i + 1).val - 2) % 4 = 1 := by rw [hsucc]; omega
            change (4 * p[k]'(by omega) + 2 + r,
                4 * p[((i + 1).val - 2) / 4]'(by omega) + 2 + ((i + 1).val - 2) % 4) ∈ _
            simp only [hk', hr', hr0]
            exact mem_targetEdges.mpr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨p[k]'(by omega), hpk k hklt, Or.inl ⟨by simp [vIn], by simp [vMidA]⟩⟩))))
          · right
            have hk' : ((i + 1).val - 2) / 4 = k := by rw [hsucc]; omega
            have hr' : ((i + 1).val - 2) % 4 = 2 := by rw [hsucc]; omega
            change (4 * p[((i + 1).val - 2) / 4]'(by omega) + 2 + ((i + 1).val - 2) % 4,
                4 * p[k]'(by omega) + 2 + r) ∈ _
            simp only [hk', hr', hr1]
            exact mem_targetEdges.mpr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨p[k]'(by omega), hpk k hklt, Or.inr (Or.inl ⟨by simp [vMidB], by simp [vMidA]⟩)⟩))))
          · left
            have hk' : ((i + 1).val - 2) / 4 = k := by rw [hsucc]; omega
            have hr' : ((i + 1).val - 2) % 4 = 3 := by rw [hsucc]; omega
            change (4 * p[k]'(by omega) + 2 + r,
                4 * p[((i + 1).val - 2) / 4]'(by omega) + 2 + ((i + 1).val - 2) % 4) ∈ _
            simp only [hk', hr', hr2]
            exact mem_targetEdges.mpr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨p[k]'(by omega), hpk k hklt, Or.inr (Or.inr ⟨by simp [vMidB], by simp [vOut]⟩)⟩))))
          · right
            have hk' : ((i + 1).val - 2) / 4 = k + 1 := by rw [hsucc]; omega
            have hr' : ((i + 1).val - 2) % 4 = 0 := by rw [hsucc]; omega
            have harc := (List.isChain_iff_getElem.mp hchain k (by omega)).1
            change (4 * p[((i + 1).val - 2) / 4]'(by omega) + 2 + ((i + 1).val - 2) % 4,
                4 * p[k]'(by omega) + 2 + r) ∈ _
            simp only [hk', hr', hr3]
            exact mem_targetEdges.mpr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨p[k]'(by omega), p[k + 1]'(by omega), harc, by simp [vIn], by simp [vOut]⟩))))

/-! ### Neighbor structure and backward direction -/

private theorem adj_zero {s t n : ℕ} {es : List Arc} {x : Fin (4 * n + 2)}
    (h : (Graph (targetGraph s t n es)).Adj ⟨0, Nat.zero_lt_succ _⟩ x) :
    x.val = 1 ∨ x.val = vOut t := by
  rw [adj_targetGraph] at h
  rcases h with h | h <;> rw [mem_targetEdges] at h <;>
    rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨i, _, ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨u, v, _, _, _⟩ <;>
    simp only [vIn, vMidA, vMidB, vOut] at * <;> omega

private theorem adj_one {s t n : ℕ} {es : List Arc} {x : Fin (4 * n + 2)}
    (h : (Graph (targetGraph s t n es)).Adj ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ x) :
    x.val = 0 ∨ x.val = vIn s := by
  rw [adj_targetGraph] at h
  rcases h with h | h <;> rw [mem_targetEdges] at h <;>
    rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨i, _, ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨u, v, _, _, _⟩ <;>
    simp only [vIn, vMidA, vMidB, vOut] at * <;> omega

private theorem adj_vMidA {s t n i : ℕ} {es : List Arc} (hi : vMidA i < 4 * n + 2)
    {x : Fin (4 * n + 2)} (h : (Graph (targetGraph s t n es)).Adj ⟨vMidA i, hi⟩ x) :
    x.val = vIn i ∨ x.val = vMidB i := by
  rw [adj_targetGraph] at h
  rcases h with h | h <;> rw [mem_targetEdges] at h <;>
    rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨k, _, ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨u, v, _, _, _⟩ <;>
    simp only [vIn, vMidA, vMidB, vOut] at * <;> omega

private theorem adj_vMidB {s t n i : ℕ} {es : List Arc} (hi : vMidB i < 4 * n + 2)
    {x : Fin (4 * n + 2)} (h : (Graph (targetGraph s t n es)).Adj ⟨vMidB i, hi⟩ x) :
    x.val = vMidA i ∨ x.val = vOut i := by
  rw [adj_targetGraph] at h
  rcases h with h | h <;> rw [mem_targetEdges] at h <;>
    rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨k, _, ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨u, v, _, _, _⟩ <;>
    simp only [vIn, vMidA, vMidB, vOut] at * <;> omega

private theorem adj_vOut {s t n i : ℕ} {es : List Arc} (hi : vOut i < 4 * n + 2)
    {x : Fin (4 * n + 2)} (h : (Graph (targetGraph s t n es)).Adj ⟨vOut i, hi⟩ x) :
    x.val = vMidB i ∨ (i = t ∧ x.val = 0) ∨ ∃ j, (i, j) ∈ es ∧ x.val = vIn j := by
  rw [adj_targetGraph] at h
  rcases h with h | h <;> rw [mem_targetEdges] at h
  · rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨k, _, ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨u, v, _, _, _⟩ <;>
      simp only [vIn, vMidA, vMidB, vOut] at * <;> omega
  · rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨h0, ht⟩ |
        ⟨k, _, ⟨_, _⟩ | ⟨_, _⟩ | ⟨h1, h2⟩⟩ | ⟨u, v, huv, hx, hu⟩
    · simp only [vOut] at *; omega
    · simp only [vIn, vOut] at *; omega
    · exact Or.inr (Or.inl ⟨by simp only [vOut] at ht; omega, h0⟩)
    · simp only [vIn, vMidA, vOut] at *; omega
    · simp only [vMidB, vMidA, vOut] at *; omega
    · exact Or.inl (by simp only [vMidB, vOut] at h1 h2 ⊢; omega)
    · have hui : u = i := by simp only [vOut] at hu; omega
      subst hui
      exact Or.inr (Or.inr ⟨v, huv, hx⟩)

private theorem fin_pred_ne_succ {N : ℕ} [NeZero N] (hN : 3 ≤ N) (k : Fin N) : k - 1 ≠ k + 1 := by
  intro h
  have h2eq : (2 : Fin N) = 1 + 1 := by
    apply Fin.ext
    rw [Fin.val_add]
    change 2 % N = (1 % N + 1 % N) % N
    rw [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega : 2 < N)]
  have h2 : (2 : Fin N) = 0 := by
    have := congrArg (fun x => x - (k - 1)) h
    have hsub : k + 1 - (k - 1) = 2 := by rw [h2eq]; abel
    simpa [sub_self, hsub] using this.symm
  have hv := congrArg Fin.val h2
  change 2 % N = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem cycle_next_of_deg2 {N : ℕ} [NeZero N] (hN : 3 ≤ N) {G : SimpleGraph (Fin N)}
    (f : Fin N ≃ Fin N) (hf : ∀ i, G.Adj (f i) (f (i + 1))) (k : Fin N) (a b : ℕ)
    (hdeg : ∀ x, G.Adj (f k) x → x.val = a ∨ x.val = b) (hprev : (f (k - 1)).val = a) :
    (f (k + 1)).val = b := by
  rcases hdeg (f (k + 1)) (hf k) with ha | hb
  · exfalso
    have heq : f (k + 1) = f (k - 1) := Fin.ext (ha.trans hprev.symm)
    exact fin_pred_ne_succ hN k (f.injective heq).symm
  · exact hb

private theorem backward {s t n : ℕ} {es : List Arc}
    (hs : s < n) (ht : t < n) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hfeas : HamiltonianCycleUndirectedFeasible (targetGraph s t n es)) :
    ∃ p, IsHamPath n es s t p := by
  have hn : 1 ≤ n := by omega
  set N := 4 * n + 2
  have hN : 6 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  set G := Graph (targetGraph s t n es)
  have hham : SimpleGraph.cycleGraph N ⊑ G := by
    have h := (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp; omega)).mp hfeas.2
    rw [Fintype.card_fin] at h
    exact h
  obtain ⟨c⟩ := hham
  let f₀ : Fin N ≃ Fin N := Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective')
  have hf₀ : ∀ i : Fin N, G.Adj (f₀ i) (f₀ (i + 1)) := fun i =>
    c.toHom.map_rel' (SimpleGraph.cycleGraph_adj'.mpr
      (Or.inr ((fin_sub_val_eq_one_iff (by omega) i (i + 1)).mpr rfl)))
  let rot : Fin N ≃ Fin N := Equiv.addRight (f₀.symm ⟨0, by omega⟩)
  let f₁ : Fin N ≃ Fin N := rot.trans f₀
  have hf₁ : ∀ i : Fin N, G.Adj (f₁ i) (f₁ (i + 1)) := fun i => by
    have he : rot (i + 1) = rot i + 1 := by simp [rot]; abel
    simpa [f₁, he] using hf₀ (rot i)
  have hf₁0 : f₁ 0 = ⟨0, by omega⟩ := by simp [f₁, rot]
  have hf₁_neg : G.Adj (f₁ 0) (f₁ (-1)) := by
    simpa using (hf₁ (-1)).symm
  have h1_or_neg : (f₁ 1).val = 1 ∨ (f₁ (-1)).val = 1 := by
    have h1 := adj_zero (hf₁0 ▸ hf₁ 0)
    have h2 := adj_zero (hf₁0 ▸ hf₁_neg)
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · rcases h2 with h2 | h2
      · exact Or.inr h2
      · exfalso
        have heq : f₁ 1 = f₁ (-1) := Fin.ext (h1.trans h2.symm)
        have hne : (0 : Fin N) - 1 ≠ 0 + 1 := fin_pred_ne_succ (by omega) 0
        exact hne (by simpa using (f₁.injective heq).symm)
  obtain ⟨f, hf, hf0, hf1⟩ :
      ∃ f : Fin N ≃ Fin N, (∀ i, G.Adj (f i) (f (i + 1))) ∧
        (f 0).val = 0 ∧ (f 1).val = 1 := by
    rcases h1_or_neg with h1 | h2
    · exact ⟨f₁, hf₁, by simp [hf₁0], h1⟩
    · refine ⟨(Equiv.neg (Fin N)).trans f₁, fun i => ?_, by simp [hf₁0], by simpa using h2⟩
      have hneg : -(i + 1) + 1 = -i := by abel
      simpa [hneg] using (hf₁ (-(i + 1))).symm
  have hf_adj_pred : ∀ i : Fin N, G.Adj (f i) (f (i - 1)) := fun i => by
    have h := (hf (i - 1)).symm
    simpa [sub_add_cancel] using h
  have hf0_eq : f 0 = ⟨0, by omega⟩ := Fin.ext hf0
  have hf1_eq : f 1 = ⟨1, by omega⟩ := Fin.ext hf1
  have hflast : (f (-1)).val = vOut t := by
    have h := adj_zero (hf0_eq ▸ hf_adj_pred 0)
    rcases h with h1 | h2
    · exfalso
      have heq : f (-1) = f 1 := Fin.ext (h1.trans hf1.symm)
      have hne : (0 : Fin N) - 1 ≠ 0 + 1 := fin_pred_ne_succ (by omega) 0
      exact hne (by simpa using f.injective heq)
    · simpa using h2
  have hf2 : (f 2).val = vIn s := by
    have h := cycle_next_of_deg2 (by omega) f hf 1 0 (vIn s)
      (fun x hx => adj_one (hf1_eq ▸ hx)) (by simpa using hf0)
    simpa [show (1 : Fin N) + 1 = 2 by rfl] using h
  have hblock : ∀ (k : Fin N) (u : ℕ), u < n → (f k).val = vIn u → (f (k - 1)).val ≠ vMidA u →
      (f (k + 1)).val = vMidA u ∧ (f (k + 2)).val = vMidB u ∧ (f (k + 3)).val = vOut u := by
    intro k u hu hfk hprev
    have hmidA_lt : vMidA u < N := by simp [vMidA, N]; omega
    let m := f.symm ⟨vMidA u, hmidA_lt⟩
    have hfm : f m = ⟨vMidA u, hmidA_lt⟩ := f.apply_symm_apply _
    have hm_succ : (f (k + 1)).val = vMidA u := by
      have h1 := adj_vMidA hmidA_lt (hfm ▸ hf m)
      have h2 := adj_vMidA hmidA_lt (hfm ▸ hf_adj_pred m)
      have hne_mv : f (m - 1) ≠ f (m + 1) := fun e => fin_pred_ne_succ (by omega) m (f.injective e)
      have hex : (f (m - 1)).val = vIn u ∨ (f (m + 1)).val = vIn u := by
        rcases h2 with h2 | h2
        · exact Or.inl h2
        · rcases h1 with h1 | h1
          · exact Or.inr h1
          · exact (hne_mv (Fin.ext (h2.trans h1.symm))).elim
      rcases hex with hL | hR
      · have heq : m - 1 = k := f.injective (Fin.ext (hL.trans hfk.symm))
        have hmk : k + 1 = m := by rw [← heq]; abel
        rw [hmk, hfm]
      · exfalso
        have heq : m + 1 = k := f.injective (Fin.ext (hR.trans hfk.symm))
        have hmk : k - 1 = m := by rw [← heq]; abel
        exact hprev (by rw [hmk, hfm])
    have hfm1 : f (k + 1) = ⟨vMidA u, hmidA_lt⟩ := Fin.ext hm_succ
    have hm2 : (f (k + 2)).val = vMidB u := by
      have h := cycle_next_of_deg2 (by omega) f hf (k + 1) (vIn u) (vMidB u)
        (fun x hx => adj_vMidA hmidA_lt (hfm1 ▸ hx)) (by simpa [add_sub_cancel_right] using hfk)
      simpa [add_assoc, show (1 : Fin N) + 1 = 2 by rfl] using h
    have hmidB_lt : vMidB u < N := by simp [vMidB, N]; omega
    have hfm2 : f (k + 2) = ⟨vMidB u, hmidB_lt⟩ := Fin.ext hm2
    have hm3 : (f (k + 3)).val = vOut u := by
      have h2eq : (2 : Fin N) = 1 + 1 := by
        apply Fin.ext
        rw [Fin.val_add]
        change 2 % N = (1 % N + 1 % N) % N
        rw [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega : 2 < N)]
      have h3eq : (3 : Fin N) = 2 + 1 := by
        apply Fin.ext
        rw [Fin.val_add]
        change 3 % N = (2 % N + 1 % N) % N
        rw [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega : 2 < N),
          Nat.mod_eq_of_lt (by omega : 3 < N)]
      have hsub21 : (k + 2 : Fin N) - 1 = k + 1 := by rw [h2eq]; abel
      have hadd21 : (k + 2 : Fin N) + 1 = k + 3 := by rw [h3eq]; abel
      have h := cycle_next_of_deg2 (by omega) f hf (k + 2) (vMidA u) (vOut u)
        (fun x hx => adj_vMidB hmidB_lt (hfm2 ▸ hx))
        (by rw [hsub21]; exact hm_succ)
      rw [hadd21] at h
      exact h
    exact ⟨hm_succ, hm2, hm3⟩
  have hval1 : (1 : Fin N).val = 1 := by change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega)
  have hval2 : (2 : Fin N).val = 2 := by change 2 % N = 2; exact Nat.mod_eq_of_lt (by omega)
  have hval3 : (3 : Fin N).val = 3 := by change 3 % N = 3; exact Nat.mod_eq_of_lt (by omega)
  have hfin_add1 : ∀ (a : ℕ) (ha : a < N) (hab : a + 1 < N),
      (⟨a, ha⟩ : Fin N) + 1 = ⟨a + 1, hab⟩ := by
    intro a ha hab
    apply Fin.ext
    rw [Fin.val_add, hval1]
    exact Nat.mod_eq_of_lt hab
  have hfin_add2 : ∀ (a : ℕ) (ha : a < N) (hab : a + 2 < N),
      (⟨a, ha⟩ : Fin N) + 2 = ⟨a + 2, hab⟩ := by
    intro a ha hab
    apply Fin.ext
    rw [Fin.val_add, hval2]
    exact Nat.mod_eq_of_lt hab
  have hfin_add3 : ∀ (a : ℕ) (ha : a < N) (hab : a + 3 < N),
      (⟨a, ha⟩ : Fin N) + 3 = ⟨a + 3, hab⟩ := by
    intro a ha hab
    apply Fin.ext
    rw [Fin.val_add, hval3]
    exact Nat.mod_eq_of_lt hab
  have hfin_sub1 : ∀ (a : ℕ) (ha1 : 1 ≤ a) (ha : a < N),
      (⟨a, ha⟩ : Fin N) - 1 = ⟨a - 1, by omega⟩ := by
    intro a ha1 ha
    have h := hfin_add1 (a - 1) (by omega) (by omega)
    have h' : (⟨a - 1, by omega⟩ : Fin N) + 1 = ⟨a, ha⟩ := by
      simpa [Nat.sub_add_cancel ha1] using h
    rw [← h', add_sub_cancel_right]
  have hstep : ∀ m : ℕ, (hm : m < n) →
      ∃ u < n,
        (f ⟨4 * m + 2, by omega⟩).val = vIn u ∧
        (f ⟨4 * m + 3, by omega⟩).val = vMidA u ∧
        (f ⟨4 * m + 4, by omega⟩).val = vMidB u ∧
        (f ⟨4 * m + 5, by omega⟩).val = vOut u := by
    intro m
    induction m with
    | zero =>
      intro _
      have hk : (⟨2, by omega⟩ : Fin N) = 2 := by
        apply Fin.ext; change 2 = 2 % N; rw [Nat.mod_eq_of_lt (by omega)]
      have hprev : ((f (⟨2, by omega⟩ - 1)).val) ≠ vMidA s := by
        rw [hfin_sub1 2 (by omega) (by omega)]
        have h1eq : (⟨1, by omega⟩ : Fin N) = 1 := by
          apply Fin.ext; change 1 = 1 % N; rw [Nat.mod_eq_of_lt (by omega)]
        rw [h1eq, hf1]
        simp [vMidA]
      have hbl := hblock ⟨2, by omega⟩ s hs (by rw [hk]; exact hf2) hprev
      refine ⟨s, hs, by rw [hk]; exact hf2, ?_, ?_, ?_⟩
      · simpa [hfin_add1 2 (by omega) (by omega)] using hbl.1
      · simpa [hfin_add2 2 (by omega) (by omega)] using hbl.2.1
      · simpa [hfin_add3 2 (by omega) (by omega)] using hbl.2.2
    | succ m ih =>
      intro hm
      obtain ⟨u, hu, _, _, hmB, hmOut⟩ := ih (by omega)
      have hout_lt : vOut u < N := by simp [vOut, N]; omega
      have hfmOut : f ⟨4 * m + 5, by omega⟩ = ⟨vOut u, hout_lt⟩ := Fin.ext hmOut
      have hadj_next : G.Adj ⟨vOut u, hout_lt⟩ (f ⟨4 * m + 6, by omega⟩) := by
        have h := hf ⟨4 * m + 5, by omega⟩
        rw [hfmOut, hfin_add1 (4 * m + 5) (by omega) (by omega)] at h
        exact h
      rcases adj_vOut hout_lt hadj_next with hB | ⟨_, h0⟩ | ⟨v, huv, hv⟩
      · exfalso
        have heq : f ⟨4 * m + 6, by omega⟩ = f ⟨4 * m + 4, by omega⟩ :=
          Fin.ext (hB.trans hmB.symm)
        have hidx := congrArg Fin.val (f.injective heq)
        dsimp only at hidx
        omega
      · exfalso
        have heq : f ⟨4 * m + 6, by omega⟩ = f 0 := Fin.ext (h0.trans hf0.symm)
        have hidx := congrArg Fin.val (f.injective heq)
        change 4 * m + 6 = 0 at hidx
        omega
      · have hvlt : v < n := (hb _ huv).2
        have hprev : (f (⟨4 * (m + 1) + 2, by omega⟩ - 1)).val ≠ vMidA v := by
          rw [hfin_sub1 (4 * (m + 1) + 2) (by omega) (by omega)]
          have hsub : 4 * (m + 1) + 2 - 1 = 4 * m + 5 := by omega
          simp only [hsub, hmOut, vOut, vMidA]
          omega
        have hbl := hblock ⟨4 * (m + 1) + 2, by omega⟩ v hvlt
          (by simpa [show 4 * (m + 1) + 2 = 4 * m + 6 by omega] using hv) hprev
        refine ⟨v, hvlt, by simpa [show 4 * (m + 1) + 2 = 4 * m + 6 by omega] using hv, ?_, ?_, ?_⟩
        · simpa [hfin_add1 (4 * (m + 1) + 2) (by omega) (by omega)] using hbl.1
        · simpa [hfin_add2 (4 * (m + 1) + 2) (by omega) (by omega)] using hbl.2.1
        · simpa [hfin_add3 (4 * (m + 1) + 2) (by omega) (by omega)] using hbl.2.2
  choose u hu_lt hu_in hu_midA hu_midB hu_out using fun m : Fin n => hstep m.val m.isLt
  let p : List ℕ := List.ofFn u
  have hplen : p.length = n := List.length_ofFn
  have hp_ne : p ≠ [] := by simp [p]; omega
  refine ⟨p, ?_, hplen, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < n := hplen ▸ i.isLt
    have hj : j.val < n := hplen ▸ j.isLt
    simp only [p, List.getElem_ofFn] at hij
    have heq : f ⟨4 * i.val + 2, by omega⟩ = f ⟨4 * j.val + 2, by omega⟩ := by
      apply Fin.ext
      rw [hu_in ⟨i.val, hi⟩, hu_in ⟨j.val, hj⟩, hij]
    have hidx := congrArg Fin.val (f.injective heq)
    dsimp only at hidx
    exact Fin.ext (by omega)
  · intro v hv
    obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hv
    exact hu_lt m
  · rw [List.head?_eq_some_head hp_ne, List.head_eq_getElem]
    simp only [p, List.getElem_ofFn, Option.some.injEq]
    have h0 := hu_in ⟨0, by omega⟩
    have hk2 : (⟨2, by omega⟩ : Fin N) = 2 := by
      apply Fin.ext; change 2 = 2 % N; rw [Nat.mod_eq_of_lt (by omega)]
    simp only [Nat.mul_zero, Nat.zero_add, hk2, hf2, vIn] at h0
    omega
  · rw [List.getLast?_eq_some_getLast hp_ne, List.getLast_eq_getElem]
    simp only [p, List.length_ofFn, List.getElem_ofFn, Option.some.injEq]
    have hlast_eq : (⟨4 * (n - 1) + 5, by omega⟩ : Fin N) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      apply Fin.ext
      rw [Fin.val_add, hval1]
      change (4 * (n - 1) + 5 + 1) % N = 0
      rw [show 4 * (n - 1) + 5 + 1 = N by omega, Nat.mod_self]
    have hlast_out := hu_out ⟨n - 1, by omega⟩
    rw [hlast_eq, hflast] at hlast_out
    simp only [vOut] at hlast_out
    omega
  · rw [List.isChain_iff_getElem]
    intro k hk
    simp only [p, List.length_ofFn, List.getElem_ofFn] at hk ⊢
    have hout_lt : vOut (u ⟨k, by omega⟩) < N := by
      have := hu_lt ⟨k, by omega⟩; simp [vOut, N]; omega
    have hfmOut : f ⟨4 * k + 5, by omega⟩ = ⟨vOut (u ⟨k, by omega⟩), hout_lt⟩ :=
      Fin.ext (hu_out ⟨k, by omega⟩)
    have hadj_next : G.Adj ⟨vOut (u ⟨k, by omega⟩), hout_lt⟩
        (f ⟨4 * (k + 1) + 2, by omega⟩) := by
      have h := hf ⟨4 * k + 5, by omega⟩
      rw [hfmOut, hfin_add1 (4 * k + 5) (by omega) (by omega)] at h
      simpa [show 4 * (k + 1) + 2 = 4 * k + 6 by omega] using h
    rcases adj_vOut hout_lt hadj_next with hB | ⟨_, h0⟩ | ⟨v, huv, hv⟩
    · exfalso
      rw [hu_in ⟨k + 1, hk⟩] at hB
      simp only [vIn, vMidB] at hB
      omega
    · exfalso
      rw [hu_in ⟨k + 1, hk⟩] at h0
      simp only [vIn] at h0
      omega
    · rw [hu_in ⟨k + 1, hk⟩] at hv
      have hveq : u ⟨k + 1, hk⟩ = v := by simp only [vIn] at hv; omega
      rw [hveq]
      exact ⟨huv, hu_lt ⟨k, by omega⟩, (hb _ huv).2⟩

/-! ### Polynomial-time bitstring translation -/

private abbrev Bits := List Bool

private abbrev zeros (k : ℕ) : Bits := List.replicate k false

private abbrev ones (k : ℕ) : Bits := List.replicate k true

private def headerStep (target : Fin 3) (q : Fin 4) (b : Bool) : Fin 4 × Bits :=
  if b then (q, if q.val = target.val then [false] else [])
  else (if h : q.val < 3 then ⟨q.val + 1, by omega⟩ else 3, [])

private def header (target : Fin 3) : Bits → Bits :=
  scan (headerStep target) (fun _ => []) 0

private theorem polyHeader (target : Fin 3) : IsPolyTime (header target) :=
  polyScan _ _ _

private theorem header_all_false (target : Fin 3) (q : Fin 4) (w : Bits) :
    scan (headerStep target) (fun _ => []) q w =
      zeros (scan (headerStep target) (fun _ => []) q w).length := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp only [scan, headerStep, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ih _
    · simp only [scan, headerStep, ↓reduceIte]
      split_ifs
      · change false :: scan (headerStep target) (fun _ => []) q w =
          false :: zeros (scan (headerStep target) (fun _ => []) q w).length
        rw [← ih q]
      · simpa using ih q

private theorem header_eq_zeros (target : Fin 3) (x : Bits) :
    header target x = zeros (header target x).length :=
  header_all_false target 0 x

private theorem header_skip3 (target : Fin 3) (r : Bits) :
    scan (headerStep target) (fun _ => []) 3 r = [] := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    cases b
    · exact ih
    · have hne : (3 : ℕ) ≠ target.val := by omega
      simp [scan, headerStep, hne, ih]

private theorem header_field (target : Fin 3) (q : Fin 4) (hq : q.val < 3) (m : ℕ) (r : Bits) :
    scan (headerStep target) (fun _ => []) q (ones m ++ false :: r) =
      (if q.val = target.val then zeros m else []) ++
        scan (headerStep target) (fun _ => []) ⟨q.val + 1, by omega⟩ r := by
  induction m with
  | zero =>
    simp [ones, zeros, scan, headerStep, hq]
  | succ m ih =>
    rw [show ones (m + 1) = true :: ones m from List.replicate_succ .., List.cons_append, scan]
    simp only [headerStep, ↓reduceIte, ih]
    split_ifs
    · rfl
    · simp

private theorem header_encodeP (target : Fin 3) (s t n : ℕ) (es : List Arc) :
    header target (Path.encodeP s t n es) =
      match target with
      | 0 => zeros s
      | 1 => zeros t
      | 2 => zeros n := by
  unfold header Path.encodeP encodeE
  rw [header_field target 0 (by decide)]
  rw [show (⟨(0 : Fin 4).val + 1, by decide⟩ : Fin 4) = 1 from rfl,
    header_field target 1 (by decide)]
  rw [show (⟨(1 : Fin 4).val + 1, by decide⟩ : Fin 4) = 2 from rfl,
    header_field target 2 (by decide)]
  rw [show (⟨(2 : Fin 4).val + 1, by decide⟩ : Fin 4) = 3 from rfl, header_skip3]
  fin_cases target <;> simp

private def arcCountStep (q : Fin 5) (b : Bool) : Fin 5 × Bits :=
  if b then (q, [])
  else match q with
    | 0 => (1, [])
    | 1 => (2, [])
    | 2 => (3, [])
    | 3 => (4, [])
    | 4 => (3, [false])

private def arcCount : Bits → Bits :=
  scan arcCountStep (fun _ => []) 0

private theorem polyArcCount : IsPolyTime arcCount := polyScan _ _ _

private theorem arcCount_all_false (q : Fin 5) (w : Bits) :
    scan arcCountStep (fun _ => []) q w = zeros (scan arcCountStep (fun _ => []) q w).length := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    cases b
    · fin_cases q <;> simp only [scan, arcCountStep, Bool.false_eq_true, ↓reduceIte,
        List.nil_append]
      all_goals try exact ih _
      change false :: scan arcCountStep (fun _ => []) 3 w =
        false :: zeros (scan arcCountStep (fun _ => []) 3 w).length
      rw [← ih 3]
    · simpa [scan, arcCountStep] using ih q

private theorem arcCount_eq_zeros (x : Bits) : arcCount x = zeros (arcCount x).length :=
  arcCount_all_false 0 x

private theorem arcCount_ones (q : Fin 5) (m : ℕ) (r : Bits) :
    scan arcCountStep (fun _ => []) q (ones m ++ r) = scan arcCountStep (fun _ => []) q r := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show ones (m + 1) = true :: ones m from List.replicate_succ .., List.cons_append, scan]
    exact ih

private theorem arcCount_encodeP (s t n : ℕ) (es : List Arc) :
    arcCount (Path.encodeP s t n es) = zeros es.length := by
  unfold arcCount Path.encodeP encodeE
  rw [arcCount_ones, show scan arcCountStep (fun _ => []) 0 (false :: _) =
      scan arcCountStep (fun _ => []) 1 _ from rfl,
    arcCount_ones, show scan arcCountStep (fun _ => []) 1 (false :: _) =
      scan arcCountStep (fun _ => []) 2 _ from rfl,
    arcCount_ones, show scan arcCountStep (fun _ => []) 2 (false :: _) =
      scan arcCountStep (fun _ => []) 3 _ from rfl]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.length_cons]
    change scan arcCountStep (fun _ => []) 3
      (ones e.1 ++ false :: (ones e.2 ++ false :: _)) = false :: zeros es.length
    rw [arcCount_ones]
    change scan arcCountStep (fun _ => []) 4 (ones e.2 ++ false :: _) = false :: zeros es.length
    rw [arcCount_ones]
    change false :: scan arcCountStep (fun _ => []) 3 ([] ++ _) = false :: zeros es.length
    rw [List.nil_append, ih]

private def arcPayload (e : Arc) : Bits :=
  delimit (zeros e.1) ++ zeros e.2

private def arcStreamOf (es : List Arc) : Bits :=
  ((es.map arcPayload).map delimit).flatten

private def arcStreamStep (q : Fin 5) (b : Bool) : Fin 5 × Bits :=
  if b then
    match q with
    | 3 => (3, [true, true, true, false])
    | 4 => (4, [true, false])
    | _ => (q, [])
  else
    match q with
    | 0 => (1, [])
    | 1 => (2, [])
    | 2 => (3, [])
    | 3 => (4, [true, false])
    | 4 => (3, [false])

private def arcStream : Bits → Bits :=
  scan arcStreamStep (fun _ => []) 0

private theorem polyArcStream : IsPolyTime arcStream := polyScan _ _ _

private theorem arcStream_skip (q : Fin 5) (hq : q.val < 3) (m : ℕ) (r : Bits) :
    scan arcStreamStep (fun _ => []) q (ones m ++ false :: r) =
      scan arcStreamStep (fun _ => []) ⟨q.val + 1, by omega⟩ r := by
  induction m with
  | zero =>
    fin_cases q <;> first | rfl | (simp at hq)
  | succ m ih =>
    rw [show ones (m + 1) = true :: ones m from List.replicate_succ .., List.cons_append, scan]
    have hs : arcStreamStep q true = (q, []) := by fin_cases q <;> first | rfl | (simp at hq)
    rw [hs, List.nil_append, ih]

private theorem arcStream_pair (u v : ℕ) (r : Bits) :
    scan arcStreamStep (fun _ => []) 3 (ones u ++ false :: (ones v ++ false :: r)) =
      delimit (arcPayload (u, v)) ++ scan arcStreamStep (fun _ => []) 3 r := by
  have hv (k : ℕ) : scan arcStreamStep (fun _ => []) 4 (ones k ++ false :: r) =
      delimit (zeros k) ++ scan arcStreamStep (fun _ => []) 3 r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show ones (k + 1) = true :: ones k from List.replicate_succ .., List.cons_append]
      change true :: false :: scan arcStreamStep (fun _ => []) 4 (ones k ++ false :: r) = _
      rw [ih]
      rfl
  induction u with
  | zero =>
    change true :: false :: scan arcStreamStep (fun _ => []) 4 (ones v ++ false :: r) = _
    rw [hv]
    rfl
  | succ u ih =>
    rw [show ones (u + 1) = true :: ones u from List.replicate_succ .., List.cons_append]
    change true :: true :: true :: false ::
      scan arcStreamStep (fun _ => []) 3 (ones u ++ false :: (ones v ++ false :: r)) = _
    rw [ih]
    rfl

private theorem arcStream_encodeP (s t n : ℕ) (es : List Arc) :
    arcStream (Path.encodeP s t n es) = arcStreamOf es := by
  unfold arcStream Path.encodeP encodeE
  rw [arcStream_skip 0 (by decide)]
  rw [show (⟨(0 : Fin 5).val + 1, by decide⟩ : Fin 5) = 1 from rfl, arcStream_skip 1 (by decide)]
  rw [show (⟨(1 : Fin 5).val + 1, by decide⟩ : Fin 5) = 2 from rfl, arcStream_skip 2 (by decide)]
  change scan arcStreamStep (fun _ => []) 3 _ = arcStreamOf es
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, arcStreamOf,
      List.map_cons, List.flatten_cons]
    change scan arcStreamStep (fun _ => []) 3
      (ones e.1 ++ false :: (ones e.2 ++ false :: ([] ++ _))) = _
    rw [List.nil_append, arcStream_pair, ih]
    rfl

private theorem polyLenNat {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => encodeNat (f x).length) := by
  have h := hf.comp (polyFramedLength.comp polyFirstFrame)
  convert h using 2 with x
  simp only [Function.comp_apply]
  simpa only [List.append_nil] using (firstFrame_delimit (encodeNat (f x).length) []).symm

private theorem polyLinear4 {f : Bits → Bits} (hf : IsPolyTime f) (c : ℕ) :
    IsPolyTime (fun x => encodeNat (4 * (f x).length + c)) := by
  have h := polyLenNat (polyAppend (polyAppend hf hf)
    (polyAppend (polyAppend hf hf) (polyConst (zeros c))))
  convert h using 2 with x
  simp only [List.length_append, zeros, List.length_replicate]
  congr 1
  omega

private def edgeFrame (a b : Bits) : Bits :=
  delimit (delimit a ++ b)

private theorem edgeFrame_eq_delimit_bitEncode (a b : ℕ) :
    edgeFrame (encodeNat a) (encodeNat b) = delimit (bitEncode (a, b)) := rfl

private theorem polyEdgeFrame {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => edgeFrame (a x) (b x)) :=
  (polyPack ha hb).comp polyDelimit

private def encodeBridge (x : Bits) : Bits :=
  edgeFrame (encodeNat 0) (encodeNat 1) ++
    (edgeFrame (encodeNat (4 * (header 0 x).length + 2)) (encodeNat 1) ++
      edgeFrame (encodeNat 0) (encodeNat (4 * (header 1 x).length + 5)))

private theorem polyEncodeBridge : IsPolyTime encodeBridge :=
  polyAppend (polyConst _)
    (polyAppend (polyEdgeFrame (polyLinear4 (polyHeader 0) 2) (polyConst _))
      (polyEdgeFrame (polyConst _) (polyLinear4 (polyHeader 1) 5)))

private theorem encodeBridge_encodeP (s t n : ℕ) (es : List Arc) :
    encodeBridge (Path.encodeP s t n es) = bitEncode (bridgeEdges s t) := by
  simp only [encodeBridge, header_encodeP, zeros, List.length_replicate, bridgeEdges,
    bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    edgeFrame_eq_delimit_bitEncode, vIn, vOut]

private def encodeGadget (i : ℕ) : Bits :=
  edgeFrame (encodeNat (vIn i)) (encodeNat (vMidA i)) ++
    (edgeFrame (encodeNat (vMidB i)) (encodeNat (vMidA i)) ++
      edgeFrame (encodeNat (vMidB i)) (encodeNat (vOut i)))

private def encodeGadgets (x : Bits) : Bits :=
  (List.range (header 2 x).length).flatMap encodeGadget

private theorem polyEncodeGadgets : IsPolyTime encodeGadgets := by
  have hn : IsPolyTime (fun x => List.replicate (header 2 x).length false) := by
    convert polyHeader 2 using 1
    funext x
    exact (header_eq_zeros 2 x).symm
  have hf : IsPolyTime (fun s => encodeGadget (firstFrame s).length) :=
    polyAppend (polyEdgeFrame (polyLinear4 polyFirstFrame 2) (polyLinear4 polyFirstFrame 3))
      (polyAppend (polyEdgeFrame (polyLinear4 polyFirstFrame 4) (polyLinear4 polyFirstFrame 3))
        (polyEdgeFrame (polyLinear4 polyFirstFrame 4) (polyLinear4 polyFirstFrame 5)))
  exact polyFlatMapRange hn hf

private theorem encodeGadgets_encodeP (s t n : ℕ) (es : List Arc) :
    encodeGadgets (Path.encodeP s t n es) = bitEncode ((List.range n).flatMap gadgetEdges) := by
  simp only [encodeGadgets, header_encodeP, zeros, List.length_replicate, bitEncode_eq_flatMap,
    List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  simp only [encodeGadget, gadgetEdges, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    edgeFrame_eq_delimit_bitEncode]

private def sameArc (p q : Bits) : Bool :=
  decide ((firstFrame p).length = (firstFrame q).length) &&
    decide ((afterFrame p).length = (afterFrame q).length)

private theorem polySameArc {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (fun s => sameArc (p s) (q s)) := by
  have h1 := polyNatEq (polyLenNat (hp.comp polyFirstFrame)) (polyLenNat (hq.comp polyFirstFrame))
  have h2 := polyNatEq (polyLenNat (hp.comp polyAfterFrame)) (polyLenNat (hq.comp polyAfterFrame))
  have h := h1.combine Bool.and h2
  convert h using 2 with s
  simp only [sameArc, Function.comp_apply, decode_encodeNat]

private def dupFlags (y : Bits) : Bits :=
  (List.range (firstFrame y).length).flatMap fun j =>
    if sameArc (frameAt (encodeNat j) (afterFrame y))
        (frameAt (encodeNat (firstFrame y).length) (afterFrame y))
    then [true] else []

private theorem polyDupFlags : IsPolyTime dupFlags := by
  have hn : IsPolyTime (fun y => List.replicate (firstFrame y).length false) := by
    simpa [Function.comp_def] using polyFirstFrame.comp (polySize Polynomial.X)
  have hS : IsPolyTime (fun s => afterFrame (afterFrame s)) :=
    polyAfterFrame.comp polyAfterFrame
  have hPJ : IsPolyTime (fun s =>
      frameAt (encodeNat (firstFrame s).length) (afterFrame (afterFrame s))) :=
    polyFrameAt (polyLenNat polyFirstFrame) hS
  have hPI : IsPolyTime (fun s =>
      frameAt (encodeNat (firstFrame (afterFrame s)).length) (afterFrame (afterFrame s))) :=
    polyFrameAt (polyLenNat (polyAfterFrame.comp polyFirstFrame)) hS
  have hf := polyIte (polySameArc hPJ hPI) (polyConst [true]) (polyConst [])
  exact polyFlatMapRange hn hf

private def encodeArcs (x : Bits) : Bits :=
  (List.range (arcCount x).length).flatMap fun i =>
    if (dupFlags (delimit (zeros i) ++ arcStream x)).isEmpty then
      let p := frameAt (encodeNat i) (arcStream x)
      edgeFrame (encodeNat (4 * (afterFrame p).length + 2))
        (encodeNat (4 * (firstFrame p).length + 5))
    else []

private theorem polyEncodeArcs : IsPolyTime encodeArcs := by
  have hn : IsPolyTime (fun x => List.replicate (arcCount x).length false) := by
    convert polyArcCount using 1
    funext x
    exact (arcCount_eq_zeros x).symm
  have hS : IsPolyTime (fun s => arcStream (afterFrame s)) :=
    polyAfterFrame.comp polyArcStream
  have hctx : IsPolyTime (fun s =>
      delimit (zeros (firstFrame s).length) ++ arcStream (afterFrame s)) := by
    have hz : IsPolyTime (fun s => zeros (firstFrame s).length) := by
      simpa [Function.comp_def] using polyFirstFrame.comp (polySize Polynomial.X)
    exact polyPack hz hS
  have hcond : IsPolyTime (fun s =>
      (dupFlags (delimit (zeros (firstFrame s).length) ++ arcStream (afterFrame s))).isEmpty) :=
    hctx.comp (polyDupFlags.comp polyIsEmpty)
  have hP : IsPolyTime (fun s =>
      frameAt (encodeNat (firstFrame s).length) (arcStream (afterFrame s))) :=
    polyFrameAt (polyLenNat polyFirstFrame) hS
  have hbody := polyEdgeFrame (polyLinear4 (hP.comp polyAfterFrame) 2)
    (polyLinear4 (hP.comp polyFirstFrame) 5)
  exact polyFlatMapRange hn (polyIte hcond hbody (polyConst []))

private theorem frameAt_arcStreamOf (es : List Arc) (i : ℕ) (hi : i < es.length) :
    frameAt (encodeNat i) (arcStreamOf es) = arcPayload (es.getD i (0, 0)) := by
  simp only [frameAt, arcStreamOf, undelimitBlocks_flatten_delimit, decode_encodeNat]
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]

private theorem sameArc_payload (e₁ e₂ : Arc) :
    sameArc (arcPayload e₁) (arcPayload e₂) = decide (e₁ = e₂) := by
  simp only [sameArc, arcPayload, firstFrame_delimit, afterFrame_delimit, zeros,
    List.length_replicate]
  rw [Bool.eq_iff_iff]
  simp [Prod.ext_iff]

private theorem encodeArcs_encodeP (s t n : ℕ) (es : List Arc) :
    encodeArcs (Path.encodeP s t n es) = bitEncode (firstOccs es) := by
  classical
  simp only [encodeArcs, arcCount_encodeP, arcStream_encodeP, zeros, List.length_replicate,
    firstOccs, bitEncode_eq_flatMap, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  have hcond : (dupFlags (delimit (zeros i) ++ arcStreamOf es)).isEmpty = true ↔
      ∀ j < i, es.getD j (0, 0) ≠ es.getD i (0, 0) := by
    simp only [List.isEmpty_iff, dupFlags, firstFrame_delimit, afterFrame_delimit, zeros,
      List.length_replicate, List.flatMap_eq_nil_iff, List.mem_range]
    constructor
    · intro h j hj heq
      have h1 := h j hj
      rw [frameAt_arcStreamOf es j (hj.trans hi), frameAt_arcStreamOf es i hi,
        sameArc_payload, heq] at h1
      simp at h1
    · intro h j hj
      rw [frameAt_arcStreamOf es j (hj.trans hi), frameAt_arcStreamOf es i hi,
        sameArc_payload, decide_eq_false (h j hj)]
      rfl
  by_cases h : ∀ j < i, es.getD j (0, 0) ≠ es.getD i (0, 0)
  · have ht : (dupFlags (delimit (zeros i) ++ arcStreamOf es)).isEmpty = true := hcond.mpr h
    rw [ite_eq_left ht, ite_eq_left h, frameAt_arcStreamOf es i hi]
    simp only [arcPayload, firstFrame_delimit, afterFrame_delimit, zeros, List.length_replicate,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, edgeFrame_eq_delimit_bitEncode,
      arcEdge, vIn, vOut]
  · have hf : (dupFlags (delimit (zeros i) ++ arcStreamOf es)).isEmpty = false :=
      Bool.eq_false_iff.mpr fun ht => h (hcond.mp ht)
    rw [ite_eq_right (by simp [hf]), ite_eq_right h]
    rfl

private def translate (x : Bits) : Bits :=
  delimit (encodeNat (4 * (header 2 x).length + 2)) ++
    (encodeBridge x ++ (encodeGadgets x ++ encodeArcs x))

private theorem polyTranslate : IsPolyTime translate :=
  polyPack (polyLinear4 (polyHeader 2) 2)
    (polyAppend polyEncodeBridge (polyAppend polyEncodeGadgets polyEncodeArcs))

private theorem translate_encodeP (s t n : ℕ) (es : List Arc) :
    translate (Path.encodeP s t n es) = bitEncode (targetGraph s t n es) := by
  simp only [translate, header_encodeP, zeros, List.length_replicate, encodeBridge_encodeP,
    encodeGadgets_encodeP, encodeArcs_encodeP, targetGraph, targetEdges]
  change delimit (encodeNat (4 * n + 2)) ++
      (bitEncode (bridgeEdges s t) ++
        (bitEncode ((List.range n).flatMap gadgetEdges) ++ bitEncode (firstOccs es))) =
    delimit (encodeNat (4 * n + 2)) ++
      bitEncode (bridgeEdges s t ++ ((List.range n).flatMap gadgetEdges ++ firstOccs es))
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

private theorem translate_correct {s t n : ℕ} {es : List Arc}
    (hs : s < n) (ht : t < n) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    hamPathDec (Path.encodeP s t n es) =
      hamiltonianCircuitPerfectDec (translate (Path.encodeP s t n es)) := by
  classical
  rw [translate_encodeP, Bool.eq_iff_iff, hamPathDec_encodeP, hamiltonianCircuitPerfectDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  have hw := targetGraph_wellFormed hs ht hb
  simp only [hw, true_and]
  exact ⟨fun ⟨_, hp⟩ => forward (by omega) hp, backward hs ht hb⟩

/-- **SAT reduces to HAMILTONIAN CIRCUIT for perfect graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37]; Akiyama, Nishizeki and
Saito (1980); de Figueiredo, de Melo, Sasaki and Silva (2022), Table 1. -/
public theorem satDec_polyManyOneRed_hamiltonianCircuitPerfect :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitPerfectDec := by
  refine ⟨translate ∘ reduceHam, isPolyTime_reduceHam.comp polyTranslate, fun x => ?_⟩
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, reduceHam]
  split
  · rename_i φ _
    exact translate_correct (Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)))
      (Nat.lt_succ_self _) (fun e he => by
        have h := EmitHam.hamEdges_bound φ e he
        exact ⟨Nat.lt_succ_of_le h.1, Nat.lt_succ_of_le h.2⟩)
  · exact translate_correct (s := 0) (t := 0) (n := 2) (es := []) (by decide) (by decide)
      (by simp)

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPerfect
