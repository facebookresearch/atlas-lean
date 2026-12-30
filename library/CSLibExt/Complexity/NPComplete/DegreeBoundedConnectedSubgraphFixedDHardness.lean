/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedDDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# SAT reduces to DEGREE-BOUNDED CONNECTED SUBGRAPH with a fixed degree bound

This module proves `satDec_polyManyOneRed_degreeBoundedConnectedSubgraphFixedD`: for every fixed
degree bound `d ≥ 2`, SAT reduces to DEGREE-BOUNDED CONNECTED SUBGRAPH with degree bound `d`.

Source: derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedD

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open DegreeBoundedConnectedSubgraph (DegreeBoundedConnectedSubgraphInstance
  DegreeBoundedConnectedSubgraphFeasible)

private abbrev HamInst := HamiltonianPathUndirected.HamiltonianPathUndirectedInstance

-- The construction. A graph `(n, E)` becomes an instance on `L + n` vertices, `L = n (d - 2)`:
-- the vertices `k < L` are leaves, leaf `k` hangs from the vertex `k / (d - 2) + L`, and the
-- vertex `v` of the graph becomes `v + L`. A connected subgraph of degree at most `d` keeps every
-- leaf, so it keeps at most two edges of the graph at each vertex.

-- The vertices of the graph that the construction keeps: all of them when the graph has at most
-- one more vertex than edges, as every graph with a Hamiltonian path has, and none otherwise.
private def width (g : HamInst) : ℕ := if g.1 < g.2.length + 2 then g.1 else 0

-- The number of leaves: `d - 2` for each vertex kept.
private def depth (d : ℕ) (g : HamInst) : ℕ := width g * (d - 2)

-- Leaf `k` hangs from the vertex `k / (d - 2)` of the graph, which becomes `k / (d - 2) + depth`.
private def leafEdges (d : ℕ) (g : HamInst) : List (ℕ × ℕ) :=
  (List.range (depth d g)).map fun k => (k / (d - 2) + depth d g, k)

-- The edges of the graph, moved above the leaves.
private def raised (d : ℕ) (g : HamInst) : List (ℕ × ℕ) :=
  g.2.map fun e => (e.1 + depth d g, e.2 + depth d g)

-- The instance of a graph: degree bound `d` and edge bound `1`.
private def expand (d : ℕ) (g : HamInst) : DegreeBoundedConnectedSubgraphInstance :=
  (depth d g + width g, leafEdges d g ++ raised d g, d, 1)

-- The one-vertex graph becomes the one-edge graph: both have a Hamiltonian path, and the
-- construction needs two vertices.
private def prep (g : HamInst) : HamInst :=
  if g.1 = 1 ∧ g.2.length = 0 then (2, [(0, 1)]) else g

-- The reduction on bit strings.
private def reduce (d : ℕ) (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := HamInst) x).elim
    ((0, [], d, 0) : DegreeBoundedConnectedSubgraphInstance) fun g => expand d (prep g))

/-! ### Polynomial time -/

private theorem width_le (g : HamInst) : width g ≤ (bitEncode g).length + 1 := by
  have h₁ := PolyRaw.length_le_encode_list g.2
  have h₂ : (bitEncode g.2).length ≤ (bitEncode g).length := by
    rw [PolyRaw.encode_prod, List.length_append]
    omega
  unfold width
  split_ifs <;> omega

private theorem polyWidth : PolyRaw width := by
  have hp := PolyRaw.comp (PolyRaw.pair (PolyRaw.fst (α := ℕ) (β := List (ℕ × ℕ)))
    (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.length) PolyRaw.succ)
      PolyRaw.succ)) PolyRaw.natLt
  exact (PolyRaw.ite hp PolyRaw.fst (PolyRaw.const 0)).congr fun g => by
    simp only [width, decide_eq_true_eq]

-- The owner of each leaf, leaf by leaf.
private def owners (d : ℕ) (g : HamInst) : List ℕ :=
  (List.range (width g)).flatMap fun v => (List.range (d - 2)).map fun _ => v

private theorem owners_eq (d : ℕ) (g : HamInst) :
    owners d g = (List.range (depth d g)).map (· / (d - 2)) := by
  rw [owners, depth]
  generalize width g = n
  generalize d - 2 = m
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append,
      List.map_map]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.mp hj
    simp only [Function.comp_apply]
    exact (Nat.div_eq_of_lt_le (Nat.le_add_right _ _) (by rw [Nat.add_mul, one_mul]; omega)).symm

private theorem polyOwners (d : ℕ) : PolyRaw (owners d) :=
  PolyRaw.listFlatMap (h := fun g : HamInst => List.range (width g))
    (f := fun _ v => (List.range (d - 2)).map fun _ => v)
    (PolyRaw.range polyWidth (Polynomial.X + 1) fun g => by simpa using width_le g)
    (PolyRaw.listMap (h := fun _ : HamInst × ℕ => List.range (d - 2)) (f := fun p _ => p.2)
      (PolyRaw.const _) (PolyRaw.comp PolyRaw.fst PolyRaw.snd))

private theorem polyDepth (d : ℕ) : PolyRaw (depth d) :=
  (PolyRaw.comp (polyOwners d) PolyRaw.length).congr fun g => by simp [owners_eq]

private theorem zipIdx_owners (d : ℕ) (g : HamInst) :
    (owners d g).zipIdx.map (fun p => (p.1 + depth d g, p.2)) = leafEdges d g := by
  apply List.ext_getElem
  · simp [leafEdges, owners_eq]
  · intro k h₁ h₂
    simp only [List.getElem_map, List.getElem_zipIdx, leafEdges, List.getElem_range]
    rw [List.getElem_of_eq (owners_eq d g)]
    simp

private theorem polyLeafEdges (d : ℕ) : PolyRaw (leafEdges d) := by
  have hadd : PolyRaw fun p : ℕ × ℕ => p.1 + p.2 := BinaryNatArith.natAdd_raw
  exact (PolyRaw.listMap (h := fun g => (owners d g).zipIdx)
    (f := fun g p => (p.1 + depth d g, p.2)) (PolyRaw.comp (polyOwners d) PolyRaw.zipIdx)
    (PolyRaw.pair (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
      (PolyRaw.comp PolyRaw.fst (polyDepth d))) hadd)
      (PolyRaw.comp PolyRaw.snd PolyRaw.snd))).congr (zipIdx_owners d)

private theorem polyRaised (d : ℕ) : PolyRaw (raised d) := by
  have hadd : PolyRaw fun p : ℕ × ℕ => p.1 + p.2 := BinaryNatArith.natAdd_raw
  have hL : PolyRaw fun r : HamInst × (ℕ × ℕ) => depth d r.1 :=
    PolyRaw.comp PolyRaw.fst (polyDepth d)
  exact PolyRaw.listMap (h := fun g : HamInst => g.2)
    (f := fun g e => (e.1 + depth d g, e.2 + depth d g)) PolyRaw.snd
    (PolyRaw.pair (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.fst) hL) hadd)
      (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.snd) hL) hadd))

private theorem polyExpand (d : ℕ) : PolyRaw (expand d) := by
  have hadd : PolyRaw fun p : ℕ × ℕ => p.1 + p.2 := BinaryNatArith.natAdd_raw
  exact PolyRaw.pair (PolyRaw.comp (PolyRaw.pair (polyDepth d) polyWidth) hadd)
    (PolyRaw.pair (PolyRaw.append (polyLeafEdges d) (polyRaised d)) (PolyRaw.const (d, 1)))

private theorem polyPrep : PolyRaw prep := by
  have h₁ := PolyRaw.comp (PolyRaw.pair (PolyRaw.fst (α := ℕ) (β := List (ℕ × ℕ)))
    (PolyRaw.const 1)) PolyRaw.natEq
  have h₂ := PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.snd (α := ℕ)
    (β := List (ℕ × ℕ))) PolyRaw.length) (PolyRaw.const 0)) PolyRaw.natEq
  exact (PolyRaw.ite (PolyRaw.boolOp (· && ·) h₁ h₂) (PolyRaw.const ((2, [(0, 1)]) : HamInst))
    PolyRaw.id).congr fun g => by
      simp only [prep, Bool.and_eq_true, decide_eq_true_eq]

private theorem polyReduce (d : ℕ) : IsPolyTime (reduce d) := by
  have hc : PolyCanonical HamInst := polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd := FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
    (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      FrameLoop.polyDecodable_nat))
  exact (PolyRaw.decodeElim hc hd (PolyRaw.comp polyPrep (polyExpand d)) _).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-! ### Paths in graphs -/

-- Every entry of a list whose consecutive entries are adjacent is reachable from its head.
private theorem reachable_head {V : Type*} {G : SimpleGraph V} :
    ∀ (x : V) (l : List V), (x :: l).IsChain G.Adj → ∀ c ∈ x :: l, G.Reachable x c
  | x, [], _, c, hc => by
    obtain rfl := List.mem_singleton.mp hc
    exact SimpleGraph.Reachable.refl _
  | x, y :: l, h, c, hc => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact SimpleGraph.Reachable.refl _
    · exact h.1.reachable.trans (reachable_head y l h.2 c hc)

-- In a connected graph on `Fin N` whose vertices below `L` have at most one neighbour each, and
-- in which no vertex has three neighbours at or above `L`, a path through some of the vertices
-- at or above `L` that misses one of them extends by one vertex.
private theorem grow {N L : ℕ} {H : SimpleGraph (Fin N)} (hc : H.Connected)
    (hleaf : ∀ ℓ z z' : Fin N, ℓ.val < L → H.Adj ℓ z → H.Adj ℓ z' → z = z')
    (h3 : ∀ x a b c : Fin N, L ≤ a.val → L ≤ b.val → L ≤ c.val → H.Adj x a → H.Adj x b →
      H.Adj x c → a ≠ b → a ≠ c → b ≠ c → False)
    {p : List (Fin N)} (hne : p ≠ []) (hnd : p.Nodup) (hch : p.IsChain H.Adj)
    (hcore : ∀ v ∈ p, L ≤ v.val) {w : Fin N} (hw : L ≤ w.val) (hwp : w ∉ p) :
    ∃ q : List (Fin N), q.length = p.length + 1 ∧ q.Nodup ∧ q.IsChain H.Adj ∧
      ∀ v ∈ q, L ≤ v.val := by
  -- A walk from the path to `w` leaves the path and the leaves hanging from it along an edge.
  obtain ⟨W⟩ := hc.preconnected (p.head hne) w
  obtain ⟨e, -, heS, heS'⟩ := W.exists_boundary_dart
    {v | v ∈ p ∨ (v.val < L ∧ ∃ x ∈ p, H.Adj v x)} (Or.inl (List.head_mem hne))
    (fun h => h.elim hwp fun h => absurd hw (by omega))
  have hadj : H.Adj e.toProd.1 e.toProd.2 := e.adj
  have ha : e.toProd.1 ∈ p := by
    rcases heS with h | ⟨hl, x, hx, hax⟩
    · exact h
    · exact absurd (Or.inl (hleaf _ _ _ hl hadj hax ▸ hx)) heS'
  have hb : L ≤ e.toProd.2.val := by
    by_contra hlt
    exact heS' (Or.inr ⟨by omega, _, ha, hadj.symm⟩)
  have hbp : e.toProd.2 ∉ p := fun h => heS' (Or.inl h)
  generalize e.toProd.1 = a at ha hadj
  generalize e.toProd.2 = b at hb hbp hadj
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.eq_nil_or_concat s with rfl | ⟨s, x, rfl⟩
  · -- `a` is the first vertex of the path: `b` goes in front.
    simp only [List.nil_append] at hnd hch hcore hbp ⊢
    refine ⟨b :: a :: t, rfl, List.nodup_cons.mpr ⟨hbp, hnd⟩,
      List.isChain_cons_cons.mpr ⟨hadj.symm, hch⟩, ?_⟩
    rintro v (_ | ⟨_, hv⟩)
    · exact hb
    · exact hcore v hv
  · rcases t with _ | ⟨y, t⟩
    · -- `a` is the last vertex of the path: `b` goes at the end.
      refine ⟨s ++ [x] ++ [a] ++ [b], by simp, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨by simpa using hnd, List.nodup_singleton _, fun u hu v hv => by
          rw [List.mem_singleton] at hv
          exact fun h => hbp (by simpa [h, hv] using hu)⟩
      · rw [List.isChain_append]
        refine ⟨by simpa using hch, List.isChain_singleton _, fun u hu v hv => ?_⟩
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.mem_def, Option.some.injEq, List.head?_cons] at hu hv
        exact hu ▸ hv ▸ hadj
      · intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact hcore v (by simpa using hv)
        · rw [List.mem_singleton.mp hv]
          exact hb
    · -- `a` is inside the path: its neighbours `x`, `y` on the path and `b` are three.
      exfalso
      rw [List.isChain_append] at hch
      have hxa : H.Adj x a := hch.2.2 x (by simp) a (by simp)
      have hay : H.Adj a y := (List.isChain_cons_cons.mp hch.2.1).1
      rw [List.nodup_append] at hnd
      have hxy : x ≠ y := hnd.2.2 x (by simp) y (by simp)
      have hxb : x ≠ b := fun h => hbp (by simp [← h])
      have hyb : y ≠ b := fun h => hbp (by simp [← h])
      exact h3 a x y b (hcore x (by simp)) (hcore y (by simp)) hb hxa.symm hay hadj hxy hxb hyb

-- Under the hypotheses of `grow`, some path runs through exactly the vertices at or above `L`.
private theorem core_path {N L : ℕ} {H : SimpleGraph (Fin N)} (hc : H.Connected) (hL : L < N)
    (hleaf : ∀ ℓ z z' : Fin N, ℓ.val < L → H.Adj ℓ z → H.Adj ℓ z' → z = z')
    (h3 : ∀ x a b c : Fin N, L ≤ a.val → L ≤ b.val → L ≤ c.val → H.Adj x a → H.Adj x b →
      H.Adj x c → a ≠ b → a ≠ c → b ≠ c → False) :
    ∃ p : List (Fin N), p.Nodup ∧ (∀ v, v ∈ p ↔ L ≤ v.val) ∧ p.IsChain H.Adj := by
  suffices key : ∀ k, ∀ p : List (Fin N), N - p.length = k → p ≠ [] → p.Nodup →
      p.IsChain H.Adj → (∀ v ∈ p, L ≤ v.val) →
      ∃ q : List (Fin N), q.Nodup ∧ (∀ v, v ∈ q ↔ L ≤ v.val) ∧ q.IsChain H.Adj from
    key _ [⟨L, hL⟩] rfl (List.cons_ne_nil _ _) (List.nodup_singleton _)
      (List.isChain_singleton _) (by simp)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hk hne hnd hch hcore
    by_cases hall : ∀ v : Fin N, L ≤ v.val → v ∈ p
    · exact ⟨p, hnd, fun v => ⟨hcore v, hall v⟩, hch⟩
    · push Not at hall
      obtain ⟨w, hw, hwp⟩ := hall
      obtain ⟨q, hql, hqnd, hqch, hqc⟩ := grow hc hleaf h3 hne hnd hch hcore hw hwp
      have hlen := hqnd.length_le_card
      rw [Fintype.card_fin] at hlen
      exact ih _ (by omega) q rfl (List.ne_nil_of_length_pos (by omega)) hqnd hqch hqc

/-! ### Correctness -/

-- The edge-list part of well-formedness, the same in both problems.
private def Simple (N : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E

private theorem mem_leafEdges {d : ℕ} {g : HamInst} {x : ℕ × ℕ} :
    x ∈ leafEdges d g ↔ ∃ k < depth d g, (k / (d - 2) + depth d g, k) = x := by
  simp [leafEdges]

private theorem mem_raised {d : ℕ} {g : HamInst} {x : ℕ × ℕ} :
    x ∈ raised d g ↔ ∃ e ∈ g.2, (e.1 + depth d g, e.2 + depth d g) = x := by
  simp [raised]

private theorem simple_iff (d : ℕ) (g : HamInst) (hw : width g = g.1) :
    Simple (depth d g + width g) (leafEdges d g ++ raised d g) ↔ Simple g.1 g.2 := by
  have hl : ∀ x ∈ leafEdges d g, x.2 < depth d g ∧ depth d g ≤ x.1 ∧ x.1 < depth d g + g.1 := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_leafEdges.mp hx
    have : k / (d - 2) < width g := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
    exact ⟨hk, by simp, by simp; omega⟩
  have hinj : Function.Injective fun e : ℕ × ℕ => (e.1 + depth d g, e.2 + depth d g) :=
    fun e f h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
  rw [hw]
  constructor
  · rintro ⟨hnd, he⟩
    refine ⟨(List.nodup_append.mp hnd).2.1.of_map _, fun e hE => ?_⟩
    have hm : (e.1 + depth d g, e.2 + depth d g) ∈ leafEdges d g ++ raised d g :=
      List.mem_append_right _ (mem_raised.mpr ⟨e, hE, rfl⟩)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := he _ hm
    refine ⟨by simp at h₁; omega, by simp at h₂; omega, fun h => h₃ (by simp [h]), fun h => h₄ ?_⟩
    exact List.mem_append_right _ (mem_raised.mpr ⟨_, h, rfl⟩)
  · rintro ⟨hnd, he⟩
    refine ⟨List.nodup_append.mpr ⟨?_, hnd.map hinj, fun x hx y hy h => ?_⟩, fun x hx => ?_⟩
    · have h : (leafEdges d g).map Prod.snd = List.range (depth d g) := by
        simp [leafEdges, List.map_map, Function.comp_def]
      exact List.Nodup.of_map Prod.snd (h ▸ List.nodup_range)
    · obtain ⟨f, -, rfl⟩ := mem_raised.mp hy
      have := (hl x hx).1
      rw [h] at this
      simp at this
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨h₁, h₂, h₃⟩ := hl x hx
        refine ⟨h₃, by omega, by omega, fun h => ?_⟩
        rcases List.mem_append.mp h with h | h
        · have := (hl _ h).2.1
          simp at this
          omega
        · obtain ⟨f, -, hf⟩ := mem_raised.mp h
          simp only [Prod.mk.injEq] at hf
          omega
      · obtain ⟨f, hf, rfl⟩ := mem_raised.mp hx
        obtain ⟨h₁, h₂, h₃, h₄⟩ := he f hf
        refine ⟨by simp; omega, by simp; omega, by simpa using h₃, fun h => ?_⟩
        rcases List.mem_append.mp h with h | h
        · have := (hl _ h).1
          simp at this
        · obtain ⟨f', hf', h'⟩ := mem_raised.mp h
          simp only [Prod.mk.injEq] at h'
          exact h₄ (by convert hf' using 1; exact Prod.ext (by simp; omega) (by simp; omega))

-- Every edge at a leaf joins it to its owner.
private theorem leaf_adj {d : ℕ} {g : HamInst} {es : List (ℕ × ℕ)}
    (hsub : ∀ x ∈ es, x ∈ leafEdges d g ++ raised d g) {N : ℕ} {ℓ z : Fin N}
    (hℓ : ℓ.val < depth d g) (h : (Cslib.Complexity.Karp.edgeGraph N es).Adj ℓ z) :
    z.val = ℓ.val / (d - 2) + depth d g := by
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h <;> rcases List.mem_append.mp (hsub _ h) with h | h
  · obtain ⟨k, -, hk⟩ := mem_leafEdges.mp h
    simp only [Prod.mk.injEq] at hk
    generalize k / (d - 2) = c at hk
    omega
  · obtain ⟨e, -, he⟩ := mem_raised.mp h
    simp only [Prod.mk.injEq] at he
    omega
  · obtain ⟨k, -, hk⟩ := mem_leafEdges.mp h
    simp only [Prod.mk.injEq] at hk
    obtain ⟨h₁, rfl⟩ := hk
    exact h₁.symm
  · obtain ⟨e, -, he⟩ := mem_raised.mp h
    simp only [Prod.mk.injEq] at he
    omega

-- An edge between two vertices at or above the leaves comes from an edge of the graph.
private theorem core_adj {d : ℕ} {g : HamInst} {es : List (ℕ × ℕ)}
    (hsub : ∀ x ∈ es, x ∈ leafEdges d g ++ raised d g) {N : ℕ} {a b : Fin N}
    (ha : depth d g ≤ a.val) (hb : depth d g ≤ b.val)
    (h : (Cslib.Complexity.Karp.edgeGraph N es).Adj a b) :
    (a.val - depth d g, b.val - depth d g) ∈ g.2 ∨
      (b.val - depth d g, a.val - depth d g) ∈ g.2 := by
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h <;> rcases List.mem_append.mp (hsub _ h) with h | h
  · obtain ⟨k, hk, he⟩ := mem_leafEdges.mp h
    simp only [Prod.mk.injEq] at he
    generalize k / (d - 2) = c at he
    omega
  · obtain ⟨e, he, hee⟩ := mem_raised.mp h
    simp only [Prod.mk.injEq] at hee
    left
    convert he using 1
    exact Prod.ext (by simp; omega) (by simp; omega)
  · obtain ⟨k, hk, he⟩ := mem_leafEdges.mp h
    simp only [Prod.mk.injEq] at he
    generalize k / (d - 2) = c at he
    omega
  · obtain ⟨e, he, hee⟩ := mem_raised.mp h
    simp only [Prod.mk.injEq] at hee
    right
    convert he using 1
    exact Prod.ext (by simp; omega) (by simp; omega)

-- A connected subgraph of degree at most `d` gives a Hamiltonian path of the graph.
private theorem backward {d : ℕ} (hd : 2 ≤ d) {g : HamInst} (hfit : g.1 < g.2.length + 2)
    (hn : 2 ≤ g.1) (hf : DegreeBoundedConnectedSubgraphFeasible (expand d g)) :
    HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible g := by
  classical
  simp only [DegreeBoundedConnectedSubgraphFeasible, expand] at hf
  obtain ⟨es, hsub, -, hc, hdeg⟩ := hf
  have hw : width g = g.1 := ite_eq_left_iff.mpr fun h => absurd hfit h
  have hsub' : ∀ x ∈ es, x ∈ leafEdges d g ++ raised d g := fun x hx => hsub.subset hx
  have hL : depth d g = g.1 * (d - 2) := by rw [depth, hw]
  set H := Cslib.Complexity.Karp.edgeGraph (depth d g + width g) es with hH
  -- Every vertex has a neighbour.
  have : Nontrivial (Fin (depth d g + width g)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hnb : ∀ u : Fin (depth d g + width g), ∃ z, H.Adj u z :=
    hc.preconnected.exists_adj_of_nontrivial
  have hleaf : ∀ ℓ z z' : Fin (depth d g + width g), ℓ.val < depth d g → H.Adj ℓ z →
      H.Adj ℓ z' → z = z' := fun ℓ z z' hℓ h h' =>
    Fin.ext (by rw [leaf_adj hsub' hℓ h, leaf_adj hsub' hℓ h'])
  have h3 : ∀ x a b c : Fin (depth d g + width g), depth d g ≤ a.val → depth d g ≤ b.val →
      depth d g ≤ c.val → H.Adj x a → H.Adj x b → H.Adj x c → a ≠ b → a ≠ c → b ≠ c → False := by
    intro x a b c ha hb hc' hxa hxb hxc hab hac hbc
    by_cases hx : x.val < depth d g
    · exact hab (hleaf x a b hx hxa hxb)
    push Not at hx
    -- The `d - 2` leaves of `x` are neighbours of `x` too.
    have hv : x.val - depth d g < g.1 := by have := x.isLt; omega
    have hlt : ∀ j : Fin (d - 2), (x.val - depth d g) * (d - 2) + j.val < depth d g := by
      intro j
      have h₁ : (x.val - depth d g + 1) * (d - 2) ≤ g.1 * (d - 2) := Nat.mul_le_mul_right _ hv
      rw [Nat.add_mul, one_mul] at h₁
      have := j.isLt
      omega
    let leaf : Fin (d - 2) → Fin (depth d g + width g) := fun j =>
      ⟨(x.val - depth d g) * (d - 2) + j.val, by have := hlt j; omega⟩
    have hleafx : ∀ j, H.Adj x (leaf j) := fun j => by
      obtain ⟨z, hz⟩ := hnb (leaf j)
      have hzv := leaf_adj hsub' (hlt j) hz
      have hdiv : (leaf j).val / (d - 2) = x.val - depth d g :=
        Nat.div_eq_of_lt_le (Nat.le_add_right _ _) (by
          show _ < _
          have := j.isLt
          rw [Nat.add_mul, one_mul]
          simp only [leaf]
          omega)
      have hzx : z = x := Fin.ext (by omega)
      exact (hzx ▸ hz).symm
    have hinj : Function.Injective leaf := fun i j h => Fin.ext (by
      have := congrArg Fin.val h
      simp only [leaf] at this
      omega)
    have hdisj : Disjoint ({a, b, c} : Finset _) (Finset.univ.image leaf) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz'
      have hval : (leaf j).val < depth d g := hlt j
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h <;> rw [h] at hval <;> omega
    have hsubset : ({a, b, c} : Finset _) ∪ Finset.univ.image leaf ⊆ H.neighborFinset x := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_union.mp hz with hz | hz
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
        exact hleafx j
    have hcard := Finset.card_le_card hsubset
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin, Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩]
      at hcard
    have hdx : (H.neighborFinset x).card ≤ d := by
      have := hdeg x
      unfold SimpleGraph.degree at this
      convert this using 2
      ext w
      simp only [SimpleGraph.mem_neighborFinset, hH]
      exact (@SimpleGraph.mem_neighborFinset _ _ x _ w).symm
    omega
  obtain ⟨p, hpnd, hpcov, hpch⟩ := core_path hc (by omega) hleaf h3
  have hbound : ∀ c ∈ p, depth d g ≤ c.val ∧ c.val - depth d g < g.1 := fun c hc => by
    have := (hpcov c).1 hc
    have := c.isLt
    exact ⟨by omega, by omega⟩
  have hqnd : (p.pmap (fun c hc => (⟨c.val - depth d g, hc.2⟩ : Fin g.1)) hbound).Nodup :=
    hpnd.pmap fun a ha b hb h => Fin.ext (by
      have := congrArg Fin.val h
      simp only at this
      omega)
  have hqcov : ∀ u : Fin g.1,
      u ∈ p.pmap (fun c hc => (⟨c.val - depth d g, hc.2⟩ : Fin g.1)) hbound := by
    intro u
    rw [List.mem_pmap]
    exact ⟨⟨u.val + depth d g, by omega⟩, (hpcov _).2 (by simp), Fin.ext (by simp)⟩
  refine ⟨_, hqnd, ?_, hqcov, fun j hj => ?_⟩
  · rw [← List.toFinset_card_of_nodup hqnd, Finset.eq_univ_of_forall fun u =>
      List.mem_toFinset.mpr (hqcov u), Finset.card_univ, Fintype.card_fin]
  · simp only [List.getElem_pmap]
    have hlen : j + 1 < p.length := by simpa using hj
    have hadj := List.isChain_iff_getElem.mp hpch j hlen
    have h₁ := (hpcov p[j]).1 (List.getElem_mem _)
    have h₂ := (hpcov p[j + 1]).1 (List.getElem_mem _)
    have hne : p[j].val ≠ p[j + 1].val := fun h => H.ne_of_adj hadj (Fin.ext h)
    simp only [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj]
    exact ⟨fun h => hne (by have := congrArg Fin.val h; simp only at this; omega),
      core_adj hsub' h₁ h₂ hadj⟩

-- A Hamiltonian path gives a connected subgraph of degree at most `d`: the path and every leaf.
private theorem forward {d : ℕ} (hd : 2 ≤ d) {g : HamInst} (hfit : g.1 < g.2.length + 2)
    (hn : 2 ≤ g.1) (hf : HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible g) :
    DegreeBoundedConnectedSubgraphFeasible (expand d g) := by
  classical
  obtain ⟨q, hqnd, hqlen, hqcov, hqadj⟩ := hf
  have hw : width g = g.1 := ite_eq_left_iff.mpr fun h => absurd hfit h
  have hL : depth d g = g.1 * (d - 2) := by rw [depth, hw]
  -- The edges of the graph joining consecutive vertices of the path.
  let P : ℕ × ℕ → Prop := fun e => ∃ j, ∃ h : j + 1 < q.length,
    ((q[j]'(by omega)).val = e.1 ∧ (q[j + 1]).val = e.2) ∨
      ((q[j + 1]).val = e.1 ∧ (q[j]'(by omega)).val = e.2)
  let es := leafEdges d g ++ (g.2.filter fun e => decide (P e)).map
    fun e => (e.1 + depth d g, e.2 + depth d g)
  have hsub : es.Sublist (leafEdges d g ++ raised d g) :=
    (List.filter_sublist.map _).append_left _
  have hsub' : ∀ x ∈ es, x ∈ leafEdges d g ++ raised d g := fun x hx => hsub.subset hx
  set H := Cslib.Complexity.Karp.edgeGraph (depth d g + width g) es with hH
  let lift : Fin g.1 → Fin (depth d g + width g) := fun u => ⟨u.val + depth d g, by omega⟩
  -- Consecutive vertices of the path are adjacent.
  have hstep : ∀ j (h : j + 1 < q.length), H.Adj (lift (q[j]'(by omega))) (lift q[j + 1]) := by
    intro j h
    have hadj := hqadj j h
    simp only [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj] at hadj
    simp only [hH, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun he => hadj.1 (Fin.ext (by
      have := congrArg Fin.val he
      simp only [lift] at this
      omega)), ?_⟩
    rcases hadj.2 with he | he
    · left
      refine List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨he, ?_⟩, rfl⟩)
      exact decide_eq_true ⟨j, h, Or.inl ⟨rfl, rfl⟩⟩
    · right
      refine List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨he, ?_⟩, rfl⟩)
      exact decide_eq_true ⟨j, h, Or.inr ⟨rfl, rfl⟩⟩
  -- Every leaf is adjacent to its owner.
  have hown : ∀ ℓ : Fin (depth d g + width g), ∀ hℓ : ℓ.val < depth d g,
      H.Adj ⟨ℓ.val / (d - 2) + depth d g, by
        have : ℓ.val / (d - 2) < width g := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hℓ)
        omega⟩ ℓ := by
    intro ℓ hℓ
    simp only [hH, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => ?_, Or.inl (List.mem_append_left _ (mem_leafEdges.mpr ⟨ℓ.val, hℓ, rfl⟩))⟩
    have := congrArg Fin.val h
    simp only at this
    generalize (ℓ : ℕ) / (d - 2) = c at this
    omega
  have hchain : (q.map lift).IsChain H.Adj :=
    List.isChain_iff_getElem.mpr fun j h => by
      simp only [List.getElem_map]
      exact hstep j (by simpa using h)
  have hcore : ∀ c : Fin (depth d g + width g), depth d g ≤ c.val → c ∈ q.map lift := by
    intro c hc
    have := c.isLt
    exact List.mem_map.mpr ⟨⟨c.val - depth d g, by omega⟩, hqcov _, Fin.ext (by simp [lift]; omega)⟩
  have hroot : ∀ u : Fin (depth d g + width g), ∃ c, c ∈ q.map lift ∧ H.Reachable u c := by
    intro u
    by_cases hu : u.val < depth d g
    · exact ⟨_, hcore _ (by simp), (hown u hu).reachable.symm⟩
    · exact ⟨u, hcore u (by omega), SimpleGraph.Reachable.refl _⟩
  simp only [DegreeBoundedConnectedSubgraphFeasible, expand]
  refine ⟨es, hsub, ?_, ?_, ?_⟩
  · have h01 := hstep 0 (by omega)
    simp only [hH, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h01
    rcases h01.2 with h | h <;> exact List.length_pos_of_mem h
  · obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil (show q.map lift ≠ [] by
      simp only [ne_eq, List.map_eq_nil_iff]
      rintro rfl
      simp at hqlen
      omega)
    rw [hxl] at hchain
    have : Nonempty (Fin (depth d g + width g)) := ⟨x⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨cu, hcu, hu⟩ := hroot u
    obtain ⟨cv, hcv, hv⟩ := hroot v
    rw [hxl] at hcu hcv
    exact hu.trans ((reachable_head x l hchain cu hcu).symm.trans
      ((reachable_head x l hchain cv hcv).trans hv.symm))
  · intro z
    unfold SimpleGraph.degree
    suffices key : (H.neighborFinset z).card ≤ d by
      convert key using 2
      ext w
      simp only [SimpleGraph.mem_neighborFinset, hH]
      exact @SimpleGraph.mem_neighborFinset _ _ z _ w
    by_cases hz : z.val < depth d g
    · -- A leaf has its owner as its only neighbour.
      have : (H.neighborFinset z).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        rw [SimpleGraph.mem_neighborFinset] at ha hb
        exact Fin.ext (by rw [leaf_adj hsub' hz ha, leaf_adj hsub' hz hb])
      omega
    push Not at hz
    -- Below the leaves, `z` has its `d - 2` leaves; above them, at most its two path neighbours.
    have hv : z.val - depth d g < g.1 := by have := z.isLt; omega
    have hlow : ((H.neighborFinset z).filter fun w => w.val < depth d g).card ≤ d - 2 := by
      have hm : ∀ w ∈ (H.neighborFinset z).filter fun w => w.val < depth d g,
          w.val / (d - 2) = z.val - depth d g ∧ 0 < d - 2 := by
        intro w hw
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
        have := leaf_adj hsub' hw.2 hw.1.symm
        refine ⟨by omega, Nat.pos_of_ne_zero fun h0 => ?_⟩
        have h₁ : w.val < depth d g := hw.2
        have h₂ : depth d g = 0 := by rw [hL, h0, Nat.mul_zero]
        omega
      by_cases hm0 : d - 2 = 0
      · rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun w hw => by
          have := (hm w hw).2
          omega)]
        omega
      have hsub2 : (H.neighborFinset z).filter (fun w => w.val < depth d g) ⊆
          (Finset.univ : Finset (Fin (d - 2))).image fun j =>
            (⟨(z.val - depth d g) * (d - 2) + j.val, by
              have h₁ : (z.val - depth d g + 1) * (d - 2) ≤ g.1 * (d - 2) :=
                Nat.mul_le_mul_right _ hv
              rw [Nat.add_mul, one_mul] at h₁
              have := j.isLt
              omega⟩ : Fin (depth d g + width g)) := by
        intro w hw
        obtain ⟨h₁, h₂⟩ := hm w hw
        refine Finset.mem_image.mpr ⟨⟨w.val % (d - 2), Nat.mod_lt _ h₂⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        have := Nat.div_add_mod w.val (d - 2)
        rw [h₁] at this
        simp only
        rw [Nat.mul_comm]
        omega
      exact (Finset.card_le_card hsub2).trans (Finset.card_image_le.trans (by simp))
    have hhigh : ((H.neighborFinset z).filter fun w => ¬ w.val < depth d g).card ≤ 2 := by
      by_contra hgt
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (not_le.mp hgt)
      -- The position `i` of `z` on the path; every neighbour above the leaves sits at `i ± 1`.
      obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp (hqcov ⟨z.val - depth d g, hv⟩)
      have hidx : ∀ w, w ∈ (H.neighborFinset z).filter (fun w => ¬ w.val < depth d g) →
          ∃ k, ∃ hk : k < q.length, (q[k]).val + depth d g = w.val ∧ (k = i + 1 ∨ k + 1 = i) := by
        intro w hw
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
        obtain ⟨hzw, hwL⟩ := hw
        push Not at hwL
        simp only [hH, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hzw
        have hpos : ∀ j (hj : j < q.length), (q[j]).val = z.val - depth d g → j = i := by
          intro j hj h
          exact (hqnd.getElem_inj_iff).mp (by rw [hqi]; exact Fin.ext h)
        rcases hzw.2 with h | h <;> rcases List.mem_append.mp h with h | h
        · obtain ⟨k, hk, he⟩ := mem_leafEdges.mp h
          simp only [Prod.mk.injEq] at he
          omega
        · obtain ⟨e, he, hee⟩ := List.mem_map.mp h
          obtain ⟨-, hPe⟩ := List.mem_filter.mp he
          obtain ⟨j, hj, hj'⟩ := of_decide_eq_true hPe
          simp only [Prod.mk.injEq] at hee
          rcases hj' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact ⟨j + 1, hj, by omega, Or.inl (by rw [hpos j (by omega) (by omega)])⟩
          · exact ⟨j, by omega, by omega, Or.inr (hpos (j + 1) hj (by omega))⟩
        · obtain ⟨k, hk, he⟩ := mem_leafEdges.mp h
          simp only [Prod.mk.injEq] at he
          omega
        · obtain ⟨e, he, hee⟩ := List.mem_map.mp h
          obtain ⟨-, hPe⟩ := List.mem_filter.mp he
          obtain ⟨j, hj, hj'⟩ := of_decide_eq_true hPe
          simp only [Prod.mk.injEq] at hee
          rcases hj' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact ⟨j, by omega, by omega, Or.inr (hpos (j + 1) hj (by omega))⟩
          · exact ⟨j + 1, hj, by omega, Or.inl (by rw [hpos j (by omega) (by omega)])⟩
      obtain ⟨ka, hka, hqa, hia⟩ := hidx a ha
      obtain ⟨kb, hkb, hqb, hib⟩ := hidx b hb
      obtain ⟨kc, hkc, hqc, hic⟩ := hidx c hc
      have : ka = kb ∨ ka = kc ∨ kb = kc := by omega
      rcases this with h | h | h
      · subst h; exact hab (Fin.ext (by omega))
      · subst h; exact hac (Fin.ext (by omega))
      · subst h; exact hbc (Fin.ext (by omega))
    have hsplit : H.neighborFinset z ⊆ ((H.neighborFinset z).filter fun w => w.val < depth d g) ∪
        ((H.neighborFinset z).filter fun w => ¬ w.val < depth d g) := by
      intro w hw
      by_cases h : w.val < depth d g
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h⟩)
    have := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    omega

-- A graph with a Hamiltonian path has at most one more vertex than edges.
private theorem fits_of_yes {g : HamInst} (hw : HamiltonianPathUndirected.WellFormed g)
    (hf : HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible g) :
    g.1 < g.2.length + 2 := by
  classical
  obtain ⟨q, -, -, hcov, hadj⟩ := hf
  have hne : q ≠ [] := fun h => by simpa [h] using hcov ⟨0, hw.1⟩
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hch : (x :: l).IsChain (HamiltonianPathUndirected.Graph g).Adj :=
    List.isChain_iff_getElem.mpr fun j h => hadj j h
  have : Nonempty (Fin g.1) := ⟨x⟩
  have hconn : (HamiltonianPathUndirected.Graph g).Connected :=
    ⟨fun u v => (reachable_head x l hch u (hcov u)).symm.trans (reachable_head x l hch v (hcov v))⟩
  have h₁ := hconn.card_vert_le_card_edgeSet_add_one
  -- Each edge of the graph is listed in `E`.
  let f : Fin g.2.length → Sym2 (Fin g.1) := fun k =>
    s(⟨(g.2[k.val]).1 % g.1, Nat.mod_lt _ hw.1⟩, ⟨(g.2[k.val]).2 % g.1, Nat.mod_lt _ hw.1⟩)
  have hsub : (HamiltonianPathUndirected.Graph g).edgeSet ⊆ Set.range f := by
    intro e he
    induction e using Sym2.ind with
    | h i j =>
      rw [SimpleGraph.mem_edgeSet] at he
      simp only [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj] at he
      rcases he.2 with h | h
      · obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp h
        refine ⟨⟨k, hk⟩, Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext ?_, Fin.ext ?_⟩)⟩
        · simp only [hkv]
          exact Nat.mod_eq_of_lt i.isLt
        · simp only [hkv]
          exact Nat.mod_eq_of_lt j.isLt
      · obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp h
        refine ⟨⟨k, hk⟩, Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext ?_, Fin.ext ?_⟩)⟩
        · simp only [hkv]
          exact Nat.mod_eq_of_lt j.isLt
        · simp only [hkv]
          exact Nat.mod_eq_of_lt i.isLt
  have h₂ : Nat.card (HamiltonianPathUndirected.Graph g).edgeSet ≤ g.2.length :=
    (Nat.card_mono (Set.finite_range f) hsub).trans
      ((Finite.card_range_le f).trans (by simp))
  have h₃ : Nat.card (Fin g.1) = g.1 := by simp
  rw [h₃] at h₁
  omega

private theorem key {d : ℕ} (hd : 2 ≤ d) {g : HamInst} (hg : ¬(g.1 = 1 ∧ g.2.length = 0)) :
    (HamiltonianPathUndirected.WellFormed g ∧
        HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible g) ↔
      (WellFormed d (expand d g) ∧ DegreeBoundedConnectedSubgraphFeasible (expand d g)) := by
  by_cases hfit : g.1 < g.2.length + 2
  · have hw : width g = g.1 := ite_eq_left_iff.mpr fun h => absurd hfit h
    have hL : depth d g = g.1 * (d - 2) := by rw [depth, hw]
    constructor
    · rintro ⟨hwf, hf⟩
      have hn2 : 2 ≤ g.1 := by
        by_contra h
        have h₁ : g.1 = 1 := by have := hwf.1; omega
        refine hg ⟨h₁, ?_⟩
        rcases hE : g.2 with _ | ⟨e, t⟩
        · rfl
        · obtain ⟨h₂, h₃, h₄, -⟩ := hwf.2.2 e (by simp [hE])
          omega
      have h₂ := Nat.mul_le_mul_right (d - 2) hn2
      refine ⟨⟨⟨(simple_iff d g hw).mpr hwf.2, ?_, Nat.one_pos, ?_⟩, rfl⟩,
        forward hd hfit hn2 hf⟩
      · change d ≤ depth d g + width g
        omega
      · change 1 ≤ (leafEdges d g ++ raised d g).length
        simp only [List.length_append, raised, List.length_map]
        omega
    · rintro ⟨⟨⟨hs, hdN, -, -⟩, -⟩, hf⟩
      have hs' := (simple_iff d g hw).mp hs
      have hn2 : 2 ≤ g.1 := by
        by_contra h
        have := Nat.mul_le_mul_right (d - 2) (show g.1 ≤ 1 by omega)
        change d ≤ depth d g + width g at hdN
        omega
      exact ⟨⟨by omega, hs'⟩, backward hd hfit hn2 hf⟩
  · have hw : width g = 0 := ite_eq_right_iff.mpr fun h => absurd h hfit
    constructor
    · rintro ⟨hwf, hf⟩
      exact absurd (fits_of_yes hwf hf) hfit
    · rintro ⟨⟨⟨-, hdN, -⟩, -⟩, -⟩
      change d ≤ depth d g + width g at hdN
      simp [depth, hw] at hdN
      omega

private theorem yes_one :
    HamiltonianPathUndirected.WellFormed (1, []) ∧
      HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible (1, []) :=
  ⟨⟨Nat.one_pos, List.nodup_nil, by simp⟩,
    ⟨[0], List.nodup_singleton _, rfl, fun v => by simp [Fin.fin_one_eq_zero v],
      fun j h => by simp at h⟩⟩

private theorem yes_two :
    HamiltonianPathUndirected.WellFormed (2, [(0, 1)]) ∧
      HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible (2, [(0, 1)]) := by
  refine ⟨⟨by norm_num, List.nodup_singleton _, by simp⟩,
    ⟨[0, 1], by simp, rfl, fun v => by fin_cases v <;> simp, fun j h => ?_⟩⟩
  obtain rfl : j = 0 := by simp at h; omega
  simp [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

private theorem prep_iff (g : HamInst) :
    (HamiltonianPathUndirected.WellFormed g ∧
        HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible g) ↔
      (HamiltonianPathUndirected.WellFormed (prep g) ∧
        HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible (prep g)) := by
  unfold prep
  split_ifs with h
  · obtain ⟨n, E⟩ := g
    obtain ⟨rfl, hE⟩ := h
    rw [List.length_eq_zero_iff] at hE
    subst hE
    exact iff_of_true yes_one yes_two
  · rfl

private theorem prep_ne (g : HamInst) : ¬((prep g).1 = 1 ∧ (prep g).2.length = 0) := by
  unfold prep
  split_ifs with h
  · simp
  · exact h

private theorem dec_eq {d : ℕ} (hd : 2 ≤ d) (x : List Bool) :
    HamiltonianPathUndirected.hamiltonianPathUndirectedDec x =
      degreeBoundedConnectedSubgraphFixedDDec d (reduce d x) := by
  simp only [reduce, degreeBoundedConnectedSubgraphFixedDDec, bitDecode_bitEncode,
    HamiltonianPathUndirected.hamiltonianPathUndirectedDec]
  rcases bitDecode (α := HamInst) x with _ | g
  · simp [WellFormed, DegreeBoundedConnectedSubgraph.WellFormed]
  · simp only [Option.elim_some]
    exact decide_eq_decide.mpr ((prep_iff g).trans (key hd (prep_ne g)))

/-- **SAT reduces to DEGREE-BOUNDED CONNECTED SUBGRAPH for every fixed degree bound `d ≥ 2`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT26], comment; Yannakakis
(1978); Yannakakis (1981). -/
public theorem satDec_polyManyOneRed_degreeBoundedConnectedSubgraphFixedD (d : ℕ)
    (hd : 2 ≤ d) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (degreeBoundedConnectedSubgraphFixedDDec d) :=
  HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected.trans
    ⟨reduce d, polyReduce d, dec_eq hd⟩

end MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedD
