/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ConnectedTransitiveSubgraphDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# From SAT to connected transitive subgraphs

The reduction to three-coloring produces a loopless graph even on malformed SAT input.
For each vertex, add three color keys and a sink (the demand) whose only possible neighbors
are those keys. For each edge and color, add a source (the gate) whose only possible neighbors
are the endpoints' keys for that color. Connectivity gives every demand and gate a neighbor.
No key can serve both: transitivity would require a missing gate-to-demand arc. Choosing one
key per demand therefore gives a proper coloring.

Conversely, put the gates, the chosen keys and hub 0 on the left, and all remaining vertices
on the right. Keep only left-to-right arcs, so no two arcs compose. Every key is adjacent to
one of the two hubs, which are themselves adjacent, and every demand and gate attaches to a
key. The hub arc alone meets the size threshold of one. This construction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph

open TransitiveSubgraph (TransitiveSubgraphInstance WellFormed)
open Cslib.Complexity.Karp

/-! ## The graph -/

-- Two hubs, four nodes per vertex (three keys and one demand), three gates per edge.
private def key (u k : ℕ) := 4 * u + k + 2
private def demand (u : ℕ) := 4 * u + 5
private def gate (n i k : ℕ) := 4 * n + 3 * i + k + 2
private def order (n m : ℕ) := 4 * n + 3 * m + 2

private def offers (u : ℕ) : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun k => [(0, key u k), (key u k, 1), (key u k, demand u)]

private def bans (n i : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun k => [(gate n i k, key e.1 k), (gate n i k, key e.2 k)]

private def arcs (n : ℕ) (es : List (ℕ × ℕ)) :=
  (0, 1) :: ((List.range n).flatMap offers ++
    (List.range es.length).flatMap fun i => bans n i (es.getD i (0, 0)))

private def target (n : ℕ) (es : List (ℕ × ℕ)) : TransitiveSubgraphInstance :=
  (order n es.length, arcs n es, 1)

private theorem mem_offers (u a b : ℕ) : (a, b) ∈ offers u ↔
    ∃ k < 3, (a = 0 ∧ b = key u k) ∨ a = key u k ∧ (b = 1 ∨ b = demand u) := by
  simp only [offers, List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false, and_or_left]

private theorem mem_bans (n i : ℕ) (e : ℕ × ℕ) (a b : ℕ) : (a, b) ∈ bans n i e ↔
    ∃ k < 3, a = gate n i k ∧ (b = key e.1 k ∨ b = key e.2 k) := by
  simp only [bans, List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false, and_or_left]

private theorem mem_arcs (n : ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) : (a, b) ∈ arcs n es ↔
    (a = 0 ∧ b = 1) ∨ (∃ u < n, (a, b) ∈ offers u) ∨
      ∃ i < es.length, (a, b) ∈ bans n i (es.getD i (0, 0)) := by
  simp only [arcs, List.mem_cons, Prod.mk.injEq, List.mem_append, List.mem_flatMap, List.mem_range]

private theorem offers_nodup (n : ℕ) : ((List.range n).flatMap offers).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, List.nodup_range.pairwise_of_forall_ne ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun k _ => ?_, List.nodup_range.pairwise_of_forall_ne ?_⟩
    · simp [key, demand]
    · intro k _ l _ h
      apply List.disjoint_left.mpr
      rintro ⟨a, b⟩ ha hb
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, key] at ha hb
      omega
  · intro u _ v _ h
    apply List.disjoint_left.mpr
    rintro ⟨a, b⟩ ha hb
    obtain ⟨k, hk, h₁⟩ := (mem_offers ..).mp ha
    obtain ⟨l, hl, h₂⟩ := (mem_offers ..).mp hb
    unfold key at h₁ h₂
    omega

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem wellFormed (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (target n es) := by
  have edge (i : ℕ) (hi : i < es.length) := hb (es.getD i (0, 0))
    (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  refine ⟨⟨?_, ?_⟩, Nat.zero_lt_one, Nat.succ_pos _⟩
  · change (arcs n es).Nodup
    rw [arcs, List.nodup_cons, List.nodup_append]
    refine ⟨?_, offers_nodup n, List.nodup_flatMap.mpr ⟨?_,
      List.nodup_range.pairwise_of_forall_ne ?_⟩, ?_⟩
    · simp [List.mem_flatMap, mem_bans, mem_offers, gate, key]
    · intro i hi
      have he := (edge i (List.mem_range.mp hi)).2.2
      refine List.nodup_flatMap.mpr ⟨fun k _ => ?_, List.nodup_range.pairwise_of_forall_ne ?_⟩
      · simp [key, -List.getD_eq_getElem?_getD, he]
      · intro k _ l _ h
        apply List.disjoint_left.mpr
        rintro ⟨a, b⟩ ha hb'
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, gate] at ha hb'
        omega
    · intro i _ j _ hij
      apply List.disjoint_left.mpr
      rintro ⟨a, b⟩ ha hb'
      obtain ⟨k, hk, h₁, -⟩ := (mem_bans ..).mp ha
      obtain ⟨l, hl, h₂, -⟩ := (mem_bans ..).mp hb'
      unfold gate at h₁ h₂
      omega
    · rintro ⟨a, b⟩ ha _ hb' rfl
      obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp ha
      obtain ⟨k, hk, h₁⟩ := (mem_offers ..).mp h
      obtain ⟨i, _, h⟩ := List.mem_flatMap.mp hb'
      obtain ⟨l, _, h₂, -⟩ := (mem_bans ..).mp h
      rw [List.mem_range] at hu
      unfold key at h₁
      unfold gate at h₂
      omega
  · rintro ⟨a, b⟩ h
    change a < order n es.length ∧ b < order n es.length ∧ a ≠ b
    unfold order
    rcases (mem_arcs ..).mp h with h | ⟨u, hu, h⟩ | ⟨i, hi, h⟩
    · omega
    · obtain ⟨k, hk, h⟩ := (mem_offers ..).mp h
      unfold key demand at h
      omega
    · obtain ⟨k, hk, h⟩ := (mem_bans ..).mp h
      have := edge i hi
      unfold key gate at h
      omega

/-! ## Correctness -/

-- The source side of a directed cut: hub 0, all gates, and the chosen keys.
private def leftSide (n : ℕ) (c : ℕ → Fin 3) (a : ℕ) : Prop :=
  a = 0 ∨ 4 * n + 2 ≤ a ∨ ∃ u < n, a = key u (c u)

private theorem key_side (c : ℕ → Fin 3) {u k : ℕ} (hu : u < n) (hk : k < 3) :
    leftSide n c (key u k) ↔ k = c u := by
  refine ⟨fun h => ?_, fun h => .inr (.inr ⟨u, hu, by rw [h]⟩)⟩
  rcases h with h | h | ⟨v, _, h⟩ <;> unfold key at h
  · omega
  · omega
  · have : v = u := by omega
    subst v
    omega

private theorem feasible_of_coloring (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {c : ℕ → Fin 3} (hc : ColProper c es) :
    ConnectedTransitiveSubgraphFeasible (target n es) := by
  have hw := wellFormed hb
  let H : Digraph (Fin (order n es.length)) :=
    ⟨fun a b => (a.val, b.val) ∈ arcs n es ∧ leftSide n c a ∧ ¬leftSide n c b⟩
  let root : Fin (order n es.length) := ⟨0, by unfold order; omega⟩
  let sink : Fin (order n es.length) := ⟨1, by unfold order; omega⟩
  have h0 : leftSide n c 0 := .inl rfl
  have h1 : ¬leftSide n c 1 := by simp [leftSide, key]
  have h01 : (0, 1) ∈ arcs n es := List.mem_cons_self
  refine ⟨H, fun _ _ h => h.1, ?_, ⟨fun _ _ _ h g => (h.2.2 g.2.1).elim⟩, ?_⟩
  · refine (Set.ncard_pos (s := {a : Fin (order n es.length) × Fin (order n es.length) |
      H.Adj a.1 a.2})).mpr ⟨(root, sink), h01, h0, h1⟩
  change H.toSimpleGraphInclusive.Connected
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root, fun w => ?_⟩
  let R (j : ℕ) := ∃ v : Fin (order n es.length), v.val = j ∧
    H.toSimpleGraphInclusive.Reachable root v
  have cross {a b : ℕ} (h : (a, b) ∈ arcs n es) (ha : leftSide n c a)
      (hb' : ¬leftSide n c b) : R a ↔ R b := by
    obtain ⟨ha', hb'', hne⟩ := hw.1.2 (a, b) h
    let x : Fin (order n es.length) := ⟨a, ha'⟩
    let y : Fin (order n es.length) := ⟨b, hb''⟩
    have adj : H.toSimpleGraphInclusive.Adj x y :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun e => hne (congrArg Fin.val e), .inl ⟨h, ha, hb'⟩⟩
    constructor
    · rintro ⟨v, hv, hr⟩
      have : v = x := Fin.ext hv
      subst v
      exact ⟨y, rfl, hr.trans adj.reachable⟩
    · rintro ⟨v, hv, hr⟩
      have : v = y := Fin.ext hv
      subst v
      exact ⟨x, rfl, hr.trans adj.symm.reachable⟩
  have r0 : R 0 := ⟨root, rfl, .refl _⟩
  have r1 := (cross h01 h0 h1).mp r0
  have rKey (u k : ℕ) (hu : u < n) (hk : k < 3) : R (key u k) := by
    by_cases h : leftSide n c (key u k)
    · exact (cross ((mem_arcs ..).mpr (.inr (.inl ⟨u, hu,
        (mem_offers ..).mpr ⟨k, hk, .inr ⟨rfl, .inl rfl⟩⟩⟩))) h h1).mpr r1
    · exact (cross ((mem_arcs ..).mpr (.inr (.inl ⟨u, hu,
        (mem_offers ..).mpr ⟨k, hk, .inl ⟨rfl, rfl⟩⟩⟩))) h0 h).mp r0
  have rDemand (u : ℕ) (hu : u < n) : R (demand u) := by
    have hd : ¬leftSide n c (demand u) := by
      rintro (h | h | ⟨v, _, h⟩) <;> unfold demand at h
      · omega
      · omega
      · unfold key at h; omega
    exact (cross ((mem_arcs ..).mpr (.inr (.inl ⟨u, hu, (mem_offers ..).mpr
      ⟨c u, (c u).isLt, .inr ⟨rfl, .inr rfl⟩⟩⟩))) (.inr (.inr ⟨u, hu, rfl⟩)) hd).mp
        (rKey u _ hu (c u).isLt)
  have rGate (i k : ℕ) (hi : i < es.length) (hk : k < 3) : R (gate n i k) := by
    let e := es.getD i (0, 0)
    have he : e ∈ es := by rw [show e = es[i] from List.getD_eq_getElem _ _ hi]; simp
    have hu := hb e he
    have hne := hc e he
    have hg : leftSide n c (gate n i k) := .inr (.inl (by unfold gate; omega))
    have pick (u : ℕ) (hu' : u < n) (h : k ≠ c u) (he' : u = e.1 ∨ u = e.2) :
        R (gate n i k) := by
      apply (cross (b := key u k) _ hg (mt (key_side c hu' hk).mp h)).mpr (rKey u k hu' hk)
      exact (mem_arcs ..).mpr (.inr (.inr ⟨i, hi, (mem_bans ..).mpr
        ⟨k, hk, rfl, he'.imp (congrArg (key · k)) (congrArg (key · k))⟩⟩))
    by_cases h : k = c e.1
    · exact pick _ hu.2.1 (fun hh => hne (Fin.ext (h.symm.trans hh))) (.inr rfl)
    · exact pick _ hu.1 h (.inl rfl)
  have reach : R w.val := by
    have hw' := w.isLt
    unfold order at hw'
    by_cases h : w.val < 2
    · rcases show w.val = 0 ∨ w.val = 1 by omega with e | e
      · exact e.symm ▸ r0
      · exact e.symm ▸ r1
    by_cases h' : w.val < 4 * n + 2
    · let u := (w.val - 2) / 4
      let k := (w.val - 2) % 4
      by_cases hk : k < 3
      · rw [show w.val = key u k by unfold key; omega]
        exact rKey u k (by omega) hk
      · rw [show w.val = demand u by unfold demand; omega]
        exact rDemand u (by omega)
    · let i := (w.val - (4 * n + 2)) / 3
      let k := (w.val - (4 * n + 2)) % 3
      rw [show w.val = gate n i k by unfold gate; omega]
      exact rGate i k (by omega) (by omega)
  obtain ⟨v, hv, hr⟩ := reach
  exact (show v = w from Fin.ext hv) ▸ hr

private theorem coloring_of_feasible (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (h : ConnectedTransitiveSubgraphFeasible (target n es)) :
    ∃ c, ColProper c es := by
  dsimp only [ConnectedTransitiveSubgraphFeasible, target] at h
  obtain ⟨H, sub, _, ht, conn⟩ := h
  let N := order n es.length
  let A (a b : ℕ) := ∃ x y : Fin N, x.val = a ∧ y.val = b ∧ H.Adj x y
  have inc (a : ℕ) (ha : a < N) : ∃ b, A a b ∨ A b a := by
    let inst : Nontrivial (Fin (order n es.length)) :=
      ⟨⟨⟨0, by unfold order; omega⟩, ⟨1, by unfold order; omega⟩,
        fun he => Nat.zero_ne_one (congrArg Fin.val he)⟩⟩
    have hc : H.toSimpleGraphInclusive.Preconnected := conn.preconnected
    obtain ⟨v, hv⟩ := hc.exists_adj_of_nontrivial ⟨a, ha⟩
    refine ⟨v.val, ?_⟩
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp hv).2 with g | g
    · exact .inl ⟨_, _, rfl, rfl, g⟩
    · exact .inr ⟨_, _, rfl, rfl, g⟩
  have member {a b : ℕ} (g : A a b) : (a, b) ∈ arcs n es := by
    obtain ⟨x, y, rfl, rfl, g⟩ := g
    exact sub g
  have trans {a b d : ℕ} (g : A a b) (f : A b d) : A a d := by
    obtain ⟨x, y, rfl, rfl, g⟩ := g
    obtain ⟨z, w, he, rfl, f⟩ := f
    have : z = y := Fin.ext he
    subst z
    exact ⟨_, _, rfl, rfl, ht.trans _ _ _ g f⟩
  have takeColor (u : ℕ) : ∃ k : Fin 3, u < n → A (key u k) (demand u) := by
    by_cases hu : u < n
    · obtain ⟨b, g⟩ := inc (demand u) (by unfold N order demand; omega)
      rcases g with g | g
      · rcases (mem_arcs ..).mp (member g) with h' | ⟨v, _, h'⟩ | ⟨i, _, h'⟩
        · unfold demand at h'; omega
        · obtain ⟨k, hk, h'⟩ := (mem_offers ..).mp h'
          unfold demand key at h'; omega
        · obtain ⟨k, _, h', -⟩ := (mem_bans ..).mp h'
          unfold demand gate at h'; omega
      · rcases (mem_arcs ..).mp (member g) with h' | ⟨v, _, h'⟩ | ⟨i, _, h'⟩
        · unfold demand at h'; omega
        · obtain ⟨k, hk, h'⟩ := (mem_offers ..).mp h'
          unfold demand key at h'
          have hb' : key u k = b := by unfold key; omega
          exact ⟨⟨k, hk⟩, fun _ => hb' ▸ g⟩
        · obtain ⟨k, hk, _, h'⟩ := (mem_bans ..).mp h'
          unfold demand key at h'; omega
    · exact ⟨0, fun h' => (hu h').elim⟩
  choose c hc using takeColor
  refine ⟨c, fun e he eq => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  let k := (c es[i].1).val
  have hk : k < 3 := (c es[i].1).isLt
  obtain ⟨b, g⟩ := inc (gate n i k) (by unfold N order gate; omega)
  have out {d : ℕ} (hd : A (gate n i k) d) : d = key es[i].1 k ∨ d = key es[i].2 k := by
    rcases (mem_arcs ..).mp (member hd) with h' | ⟨u, hu, h'⟩ | ⟨j, _, h'⟩
    · unfold gate at h'; omega
    · obtain ⟨l, hl, h'⟩ := (mem_offers ..).mp h'
      unfold gate key at h'; omega
    · obtain ⟨l, hl, he, h'⟩ := (mem_bans ..).mp h'
      unfold gate at he
      obtain rfl : j = i := by omega
      obtain rfl : l = k := by omega
      rwa [List.getD_eq_getElem _ _ hi] at h'
  have he := hb _ (List.getElem_mem hi)
  rcases g with g | g
  · have bad : ∀ u, A (gate n i k) (demand u) → False := by
      intro u f
      have := out f
      unfold demand key at this
      omega
    rcases out g with rfl | rfl
    · exact bad _ (trans g (hc _ he.1))
    · have hg := hc _ he.2.1
      rw [← eq] at hg
      exact bad _ (trans g hg)
  · rcases (mem_arcs ..).mp (member g) with h' | ⟨u, hu, h'⟩ | ⟨j, hj, h'⟩
    · unfold gate at h'; omega
    · obtain ⟨l, hl, h'⟩ := (mem_offers ..).mp h'
      unfold gate key demand at h'; omega
    · obtain ⟨l, hl, _, h'⟩ := (mem_bans ..).mp h'
      rw [List.getD_eq_getElem _ _ hj] at h'
      have := hb _ (List.getElem_mem hj)
      unfold gate key at h'; omega

/-! ## Polynomial-time output in blocks

The loop writes one block per vertex or edge, counting down so it can prepend the blocks.
The iteration theorem requires a uniform growth bound even on malformed states. Reserve space
for all blocks up front and truncate each new state to the previous length. Only padding is
truncated on states reached from the initializer.
-/

open Cslib.Complexity (isPolyTime_fst)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polySize polyConst)
open MetaMathlibExt.ComplexityTheory (IsPolyTime isPolyTime_dup)
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode delimit length_delimit)
open Computability (encodeNat decode_encodeNat)

private def table (f : Bits → Bits) (n : ℕ) (x : Bits) :=
  (List.range n).flatMap fun i => f (delimit (List.replicate i false) ++ x)

private def output (s : Bits) := firstFrame (afterFrame (afterFrame s))

private def writeStep (f : Bits → Bits) (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else
    let k := (firstFrame s).tail
    let x := firstFrame (afterFrame s)
    let next := delimit k ++ (delimit x ++ delimit (f (delimit k ++ x) ++ output s))
    (next ++ s).take s.length

private theorem polyWriteStep {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (writeStep f) := by
  have hi : IsPolyTime (fun x : Bits => x) := isPolyTime_dup.comp isPolyTime_fst
  have hk := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have ho : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hw := polyPack hk (polyPack hx ((polyAppend ((polyPack hk hx).comp hf) ho).comp polyDelimit))
  apply polyIte (polyFirstFrame.comp polyIsEmpty) hi
  have hz := (polyPair (polyAppend hw hi) (polySize Polynomial.X)).comp
    Cslib.Complexity.PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor
  convert hz using 1
  funext s
  simp only [Function.comp_apply, Polynomial.eval_X]
  apply List.ext_getElem
  · simp [Nat.min_comm]
  · intro i h₁ h₂
    rw [List.getElem_take, List.getElem_zipWith, List.getElem_replicate, Bool.xor_false]

private def state (n : ℕ) (x acc pad : Bits) :=
  delimit (List.replicate n false) ++ (delimit x ++ (delimit acc ++ pad))

private theorem write_run (f : Bits → Bits) (x : Bits) (b n : ℕ)
    (h : ∀ i < n, (f (delimit (List.replicate i false) ++ x)).length ≤ b)
    (acc pad : Bits) (hp : 2 * (n * b) ≤ pad.length) (t : ℕ) (ht : n ≤ t) :
    output ((writeStep f)^[t] (state n x acc pad)) = table f n x ++ acc := by
  induction n generalizing t acc pad with
  | zero =>
    have fix : writeStep f (state 0 x acc pad) = state 0 x acc pad := by
      simp [writeStep, state]
    rw [Function.iterate_fixed fix]
    simp [output, state, table]
  | succ n ih =>
    obtain _ | t := t
    · omega
    let s := state (n + 1) x acc pad
    let r := f (delimit (List.replicate n false) ++ x)
    let pre := delimit (List.replicate n false) ++ (delimit x ++ delimit (r ++ acc))
    have enough : pre.length + 2 * (n * b) ≤ s.length := by
      have hr : r.length ≤ b := h n (by omega)
      rw [Nat.succ_mul n b] at hp
      simp only [pre, s, state, List.length_append, length_delimit, List.length_replicate]
      omega
    have step : writeStep f s = (pre ++ s).take s.length := by
      simp only [writeStep, s, state, firstFrame_delimit, afterFrame_delimit, output]
      rw [List.replicate_succ]
      rfl
    let rest := s.take (s.length - pre.length)
    have hs : writeStep f s = state n x (r ++ acc) rest := by
      rw [step, List.take_append, List.take_of_length_le (by omega : pre.length ≤ s.length)]
      simp only [pre, state, rest, List.append_assoc]
    have hrest : 2 * (n * b) ≤ rest.length := by simp only [rest, List.length_take]; omega
    rw [Function.iterate_succ_apply, show writeStep f (state (n + 1) x acc pad) = _ from hs,
      ih (fun i hi => h i (by omega)) _ _ hrest t (by omega)]
    simp only [table, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc, r]

private theorem polyTable {f len ctx : Bits → Bits} (hf : IsPolyTime f)
    (hl : IsPolyTime len) (hc : IsPolyTime ctx) :
    IsPolyTime (fun s => table f (len s).length (ctx s)) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  let input (s : Bits) := delimit (List.replicate (len s).length false) ++ ctx s
  have hk : IsPolyTime (fun s => List.replicate (len s).length false) := by
    simpa only [Function.comp_def, Polynomial.eval_X] using hl.comp (polySize Polynomial.X)
  have hin : IsPolyTime input := polyPack hk hc
  let q := Polynomial.C 2 * (Polynomial.X * p)
  let pad (s : Bits) := List.replicate (q.eval (input s).length) false
  have hi : IsPolyTime (fun s => state (len s).length (ctx s) [] (pad s)) :=
    polyPack hk (polyPack hc (polyPack (polyConst []) (hin.comp (polySize q))))
  have it := (polyWriteStep hf).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold writeStep
    split
    · omega
    · simp only [List.length_take]; omega)
  have out : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  convert (hi.comp it).comp out using 1
  funext s
  let b := p.eval (input s).length
  have hlen : (len s).length ≤ (input s).length := by
    simp only [input, List.length_append, length_delimit, List.length_replicate]; omega
  have hpad : 2 * ((len s).length * b) ≤ (pad s).length := by
    simp only [pad, q, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlen)
  symm
  simp only [Function.comp_apply]
  rw [write_run f (ctx s) b _ _ _ _ hpad, List.append_nil]
  · rw [length_bitEncode_bits]
    simp only [state, List.length_append, length_delimit, List.length_replicate]
    omega
  · intro i hi'
    apply (hp _).trans
    apply TM2Composition.eval_mono
    simp only [input, List.length_append, length_delimit, List.length_replicate]
    omega

/-! ## Encoding the graph -/

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open MetaMathlibExt.BitstringEncoding (undelimitBlocks_flatten_delimit)

-- Keep vertex arithmetic in unary until each endpoint is written in binary.
private def Tally (a : Bits → ℕ) := IsPolyTime (fun s => List.replicate (a s) false)

private theorem Tally.of_length {f : Bits → Bits} (h : IsPolyTime f) :
    Tally (fun s => (f s).length) := by
  simpa only [Tally, Function.comp_def, Polynomial.eval_X] using h.comp (polySize Polynomial.X)

private theorem Tally.const (k : ℕ) : Tally (fun _ => k) := polyConst _

private theorem Tally.add {a b : Bits → ℕ} (ha : Tally a) (hb : Tally b) :
    Tally (fun s => a s + b s) := by
  simp only [Tally, List.replicate_add]
  exact polyAppend ha hb

private theorem Tally.scale {a : Bits → ℕ} (ha : Tally a) (k : ℕ) :
    Tally (fun s => k * a s) := by
  unfold Tally at ha ⊢
  have h := ha.comp (polySize (Polynomial.C k * Polynomial.X))
  simp only [Function.comp_def, List.length_replicate] at h
  convert h using 1
  funext s
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

private theorem Tally.binary {a : Bits → ℕ} (ha : Tally a) :
    IsPolyTime (fun s => encodeNat (a s)) := by
  unfold Tally at ha
  have first (p : Bits) : firstFrame (delimit p) = p := by
    simpa only [List.append_nil] using firstFrame_delimit p []
  simpa only [Function.comp_def, List.length_replicate, first] using
    (ha.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame

private theorem polyArc {a b : Bits → ℕ} {r : Bits → List (ℕ × ℕ)}
    (ha : Tally a) (hb : Tally b) (hr : IsPolyTime (fun s => bitEncode (r s))) :
    IsPolyTime (fun s => bitEncode ((a s, b s) :: r s)) :=
  polyPack (polyPack ha.binary hb.binary) hr

private theorem polyColors (rows : Bits → ℕ → List (ℕ × ℕ))
    (h : ∀ k, IsPolyTime (fun s => bitEncode (rows s k))) :
    IsPolyTime (fun s => bitEncode ((List.range 3).flatMap (rows s))) := by
  simp only [bitEncode_eq_flatMap, List.flatMap_assoc] at h ⊢
  exact polyAppend (h 0) (polyAppend (h 1) (polyAppend (h 2) (polyConst [])))

private def offerBlock (s : Bits) := bitEncode (offers (firstFrame s).length)

private theorem polyOfferBlock : IsPolyTime offerBlock := by
  have hu := Tally.of_length polyFirstFrame
  unfold offerBlock offers
  apply polyColors
  intro k
  have hk := ((hu.scale 4).add (.const k)).add (.const 2)
  exact polyArc (.const 0) hk (polyArc hk (.const 1)
    (polyArc hk ((hu.scale 4).add (.const 5)) (polyConst [])))

-- The context is a frame for the vertex count followed by a frame for each edge.
private def endpoints (s : Bits) :=
  frameAt (encodeNat (firstFrame s).length) (afterFrame (afterFrame s))

private def banBlock (s : Bits) :=
  bitEncode (bans (firstFrame (afterFrame s)).length (firstFrame s).length
    ((firstFrame (endpoints s)).length, (afterFrame (endpoints s)).length))

private theorem polyBanBlock : IsPolyTime banBlock := by
  have hi := Tally.of_length polyFirstFrame
  have hn := Tally.of_length (polyAfterFrame.comp polyFirstFrame)
  have he : IsPolyTime endpoints := polyFrameAt hi.binary (polyAfterFrame.comp polyAfterFrame)
  have hu := Tally.of_length (he.comp polyFirstFrame)
  have hv := Tally.of_length (he.comp polyAfterFrame)
  unfold banBlock bans
  apply polyColors
  intro k
  have hg := (((hn.scale 4).add (hi.scale 3)).add (.const k)).add (.const 2)
  exact polyArc hg (((hu.scale 4).add (.const k)).add (.const 2))
    (polyArc hg (((hv.scale 4).add (.const k)).add (.const 2)) (polyConst []))

private def convertGraph (s : Bits) : Bits :=
  let m := frameMarks (afterFrame s)
  delimit (encodeNat (order (firstFrame s).length m.length)) ++
    (delimit (delimit (bitEncode ((0, 1) : ℕ × ℕ)) ++
      (table offerBlock (firstFrame s).length [] ++ table banBlock m.length s)) ++ encodeNat 1)

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hm : IsPolyTime (fun s => frameMarks (afterFrame s)) :=
    polyAfterFrame.comp (polyScan _ _ _)
  have hn := (((Tally.of_length polyFirstFrame).scale 4).add
    ((Tally.of_length hm).scale 3)).add (.const 2)
  exact polyPack hn.binary (polyPack (polyAppend (polyConst _) (polyAppend
    (polyTable polyOfferBlock polyFirstFrame (polyConst []))
    (polyTable polyBanBlock hm (isPolyTime_dup.comp isPolyTime_fst)))) (polyConst _))

private def pairFrame (e : ℕ × ℕ) :=
  delimit (List.replicate e.1 false) ++ List.replicate e.2 false

private def frames (n : ℕ) (es : List (ℕ × ℕ)) :=
  delimit (List.replicate n false) ++ ((es.map pairFrame).map delimit).flatten

private theorem convert_frames (n : ℕ) (es : List (ℕ × ℕ)) :
    convertGraph (frames n es) = bitEncode (target n es) := by
  have atEdge (i : ℕ) (hi : i < es.length) :
      endpoints (delimit (List.replicate i false) ++ frames n es) = pairFrame es[i] := by
    simp only [endpoints, frames, afterFrame_delimit, firstFrame_delimit, List.length_replicate,
      frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  have offers_eq : table offerBlock n [] = bitEncode ((List.range n).flatMap offers) := by
    rw [table, bitEncode_eq_flatMap, List.flatMap_assoc]
    apply List.flatMap_congr
    intro i _
    simp only [offerBlock, firstFrame_delimit, List.length_replicate, bitEncode_eq_flatMap]
  have bans_eq : table banBlock es.length (frames n es) =
      bitEncode ((List.range es.length).flatMap fun i => bans n i (es.getD i (0, 0))) := by
    rw [table, bitEncode_eq_flatMap, List.flatMap_assoc]
    apply List.flatMap_congr
    intro i hi
    rw [List.mem_range] at hi
    simp only [banBlock, atEdge i hi, firstFrame_delimit, afterFrame_delimit,
      List.length_replicate, pairFrame, List.getD_eq_getElem _ _ hi, bitEncode_eq_flatMap]
    simp only [frames, firstFrame_delimit, List.length_replicate]
  have hn : firstFrame (frames n es) = List.replicate n false := firstFrame_delimit _ _
  have hm : frameMarks (afterFrame (frames n es)) = List.replicate es.length true := by
    simp only [frames, afterFrame_delimit, frameMarks_frames, List.length_map]
  simp only [convertGraph, hn, hm, List.length_replicate, offers_eq, bans_eq]
  change _ = delimit (bitEncode (order n es.length)) ++
    (delimit (bitEncode (arcs n es)) ++ bitEncode (1 : ℕ))
  simp only [arcs, bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_append,
    BinaryNatEncoding.bitEncode_nat]

-- Scan the unary 3-COLOR encoding. In state 1 the first endpoint is inside two frames.
private def parseStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [true, false])
  | 0, false => (1, [false])
  | 1, true => (1, [true, true, true, false])
  | 1, false => (2, [true, false])
  | 2, true => (2, [true, false])
  | 2, false => (1, [false])

private def parse (q : Fin 3) := scan parseStep (fun _ => []) q

private theorem parse_frames (n : ℕ) (es : List (ℕ × ℕ)) :
    parse 0 (encodeE n es) = frames n es := by
  have last (v : ℕ) (r : Bits) : parse 2 (List.replicate v true ++ false :: r) =
      delimit (List.replicate v false) ++ parse 1 r := by
    induction v with
    | zero => rfl
    | succ v ih => simpa [parse, List.replicate_succ, scan, parseStep, delimit] using ih
  have pair (u v : ℕ) (r : Bits) :
      parse 1 (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
        delimit (pairFrame (u, v)) ++ parse 1 r := by
    induction u with
    | zero =>
      change true :: false :: parse 2 (List.replicate v true ++ false :: r) = _
      rw [last]; rfl
    | succ u ih =>
      simpa [parse, List.replicate_succ, scan, parseStep, pairFrame, delimit] using ih
  have edges : parse 1 (edgeBits es) = ((es.map pairFrame).map delimit).flatten := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      change parse 1 ((List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ [false])) ++ edgeBits es) = _
      simp only [List.append_assoc, List.cons_append, List.nil_append, pair, ih, List.map_cons,
        List.flatten_cons]
  rw [encodeE_eq, frames, ← edges]
  induction n with
  | zero => rfl
  | succ n ih => simpa [parse, List.replicate_succ, scan, parseStep, delimit] using ih

/-- **SAT reduces to CONNECTED TRANSITIVE SUBGRAPH.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT29], comment; Yannakakis
(1978), Theorem 15 and the end of Section 4. -/
public theorem satDec_polyManyOneRed_connectedTransitiveSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec connectedTransitiveSubgraphDec := by
  refine ⟨convertGraph ∘ parse 0 ∘ reduceCol,
    (isPolyTime_reduceCol.comp (polyScan parseStep (fun _ => []) 0)).comp polyConvertGraph, ?_⟩
  intro x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply]
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [he, parse_frames, convert_frames, Bool.eq_iff_iff, col3Dec_encodeE_eq_true,
    colorable_iff_exists_colProper hb]
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [and_iff_right hr]
  simp only [true_and, connectedTransitiveSubgraphDec, bitDecode_bitEncode,
    decide_eq_true_eq, wellFormed hb]
  exact ⟨fun ⟨_, hc⟩ => feasible_of_coloring hb hc, coloring_of_feasible hb⟩

end MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph
