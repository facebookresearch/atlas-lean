/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs
public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to undirected Hamiltonian cycle

This module proves `hamiltonianPathUndirected_polyManyOneRed_hamiltonianCycleUndirected`, a
polynomial-time many-one reduction from HAMILTONIAN PATH (UNDIRECTED) to HAMILTONIAN CYCLE
(UNDIRECTED) on every bit string, and `satDec_polyManyOneRed_hamiltonianCycleUndirected`, its
composition with `satDec_polyManyOneRed_hamiltonianPathUndirected`. The reduction is derived here.
-/

-- Construction: a graph on `n ≥ 2` vertices has a Hamiltonian path exactly when the graph with one
-- more vertex `n`, adjacent to every old vertex, has a Hamiltonian cycle: the path closes through
-- the new vertex, and a cycle opens there. On bit strings the reduction copies the edge list and
-- appends the edges `(i, n)`. Inputs that do not decode, the one-vertex case, and inputs with more
-- vertices than twice the input length (too few edges for a Hamiltonian path) are sent to fixed
-- instances with the same answer.

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible)

/-! ### The apex graph -/

-- The edges `(i, n)` for `i < m`.
private def apexEdges (n m : ℕ) : List (ℕ × ℕ) := (List.range m).map fun i => (i, n)

private theorem mem_apexEdges {n m : ℕ} {e : ℕ × ℕ} : e ∈ apexEdges n m ↔ e.1 < m ∧ e.2 = n := by
  obtain ⟨a, b⟩ := e
  simp [apexEdges, eq_comm]

-- The apex graph adds one vertex `n` adjacent to every old vertex.
private abbrev apexGraph (n : ℕ) (E : List (ℕ × ℕ)) : SimpleGraph (Fin (n + 1)) :=
  Cslib.Complexity.Karp.edgeGraph (n + 1) (E ++ apexEdges n n)

private theorem apex_adj_castSucc {n : ℕ} {E : List (ℕ × ℕ)} (u v : Fin n) :
    (apexGraph n E).Adj u.castSucc v.castSucc ↔ (Cslib.Complexity.Karp.edgeGraph n E).Adj u v := by
  simp only [apexGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_append,
    mem_apexEdges, Fin.val_castSucc, ne_eq, Fin.castSucc_inj]
  have hu := u.isLt
  have hv := v.isLt
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rcases h' with (h' | h') | (h' | h') <;> first | exact Or.inl h' | exact Or.inr h' | omega
  · rintro ⟨h, h' | h'⟩
    · exact ⟨h, Or.inl (Or.inl h')⟩
    · exact ⟨h, Or.inr (Or.inl h')⟩

private theorem apex_adj_last {n : ℕ} {E : List (ℕ × ℕ)} (u : Fin n) :
    (apexGraph n E).Adj u.castSucc (Fin.last n) := by
  simp only [apexGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_append,
    mem_apexEdges, Fin.val_castSucc, Fin.val_last, ne_eq]
  exact ⟨Fin.castSucc_ne_last u, Or.inl (Or.inr ⟨u.isLt, trivial⟩)⟩

private theorem head_ne_getLast {α : Type*} {l : List α} (hd : l.Nodup) (hl : 2 ≤ l.length)
    (hne : l ≠ []) : l.head hne ≠ l.getLast hne := by
  rw [List.head_eq_getElem, List.getLast_eq_getElem]
  intro h
  have := (hd.getElem_inj_iff).mp h
  omega

-- A Hamiltonian path on at least two vertices closes through the apex.
private theorem apex_isHamiltonian {n : ℕ} {E : List (ℕ × ℕ)} (hn : 2 ≤ n)
    (h : HamiltonianPathUndirectedFeasible (n, E)) : (apexGraph n E).IsHamiltonian := by
  obtain ⟨path, hnd, hl, -, hadj⟩ := h
  intro _
  set H := apexGraph n E
  let P := path.map Fin.castSucc
  have hPl : P.length = n := by simp [P, hl]
  have hne : P ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [hPl, List.length_nil] at this
    omega
  have hch : P.IsChain H.Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    simp only [P, List.getElem_map]
    exact (apex_adj_castSucc _ _).mpr (hadj j (by simpa [P] using hj))
  have hPnd : P.Nodup := hnd.map (Fin.castSucc_injective n)
  have hlast : Fin.last n ∉ P := by
    simp only [P, List.mem_map, not_exists, not_and]
    intro u _ hu
    exact Fin.castSucc_ne_last u hu
  let q := SimpleGraph.Walk.ofSupport P hne hch
  have hmemP : ∀ v ∈ P, H.Adj v (Fin.last n) := by
    intro v hv
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
    exact apex_adj_last u
  have h1 : H.Adj (Fin.last n) (P.head hne) := (hmemP _ (List.head_mem hne)).symm
  have h2 : H.Adj (P.getLast hne) (Fin.last n) := hmemP _ (List.getLast_mem hne)
  let c : H.Walk (Fin.last n) (Fin.last n) := .cons h1 (q.concat h2)
  have hsupp : (q.concat h2).support = P ++ [Fin.last n] := by
    rw [SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_ofSupport]
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    constructor
    · rw [SimpleGraph.Walk.isPath_def, hsupp, List.nodup_append]
      refine ⟨hPnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      rintro rfl
      exact hlast ha
    · intro he
      rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at he
      rcases he with he | he
      · have := SimpleGraph.Walk.fst_mem_support_of_mem_edges q he
        rw [SimpleGraph.Walk.support_ofSupport] at this
        exact hlast this
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨h3, -⟩ | ⟨-, h3⟩
        · exact hlast (h3 ▸ List.getLast_mem hne)
        · exact head_ne_getLast hPnd (by omega) hne h3
  refine ⟨Fin.last n, c, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨hc, ?_⟩⟩
  simp only [c, q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat,
    SimpleGraph.Walk.length_ofSupport, hPl, Fintype.card_fin]
  omega

-- Every Hamiltonian cycle of the apex graph opens into a Hamiltonian path at the apex.
private theorem feasible_of_apex_isHamiltonian {n : ℕ} {E : List (ℕ × ℕ)} (hn : 2 ≤ n)
    (h : (apexGraph n E).IsHamiltonian) : HamiltonianPathUndirectedFeasible (n, E) := by
  set H := apexGraph n E
  obtain ⟨a, p, hp⟩ := h (by simp; omega)
  obtain ⟨c, hc⟩ : ∃ c : H.Walk (Fin.last n) (Fin.last n), c.IsHamiltonianCycle :=
    ⟨_, hp.rotate (hp.mem_support _)⟩
  cases c with
  | nil => exact absurd hc.isCycle SimpleGraph.Walk.not_isCycle_nil
  | @cons _ w _ hw q =>
    have hq : q.IsPath := ((SimpleGraph.Walk.cons_isCycle_iff q hw).mp hc.isCycle).1
    have hlen : q.length = n := by
      have := hc.length_eq
      simp only [SimpleGraph.Walk.length_cons, Fintype.card_fin] at this
      omega
    set L := q.support.dropLast with hL
    have hsupp : q.support = L ++ [Fin.last n] := by
      rw [hL]
      conv_lhs => rw [← List.dropLast_append_getLast q.support_ne_nil]
      rw [SimpleGraph.Walk.getLast_support]
    have hnd : (L ++ [Fin.last n]).Nodup := hsupp ▸ hq.support_nodup
    have hLnd : L.Nodup := (List.nodup_append.mp hnd).1
    have hLlast : Fin.last n ∉ L := by
      intro hm
      exact (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_singleton_self _) rfl
    have hLlen : L.length = n := by
      have := congrArg List.length hsupp
      rw [SimpleGraph.Walk.length_support, List.length_append, List.length_singleton] at this
      omega
    have hLch : L.IsChain H.Adj := by
      have := q.isChain_adj_support
      rw [hsupp] at this
      exact (List.isChain_append.mp this).1
    have hLmem : ∀ v : Fin (n + 1), v ≠ Fin.last n → v ∈ L := by
      intro v hv
      have hm := hc.mem_support v
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, hsupp, List.mem_append,
        List.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact absurd hm hv
      · exact hm
      · exact absurd hm hv
    have hval : ∀ v ∈ L, v.val < n := fun v hv =>
      Fin.val_lt_last (fun h => hLlast (h ▸ hv))
    let f : Fin (n + 1) → Fin n := fun v => ⟨v.val % n, Nat.mod_lt _ (by omega)⟩
    have hf : ∀ v ∈ L, (f v).castSucc = v := by
      intro v hv
      ext
      simp [f, Nat.mod_eq_of_lt (hval v hv)]
    refine ⟨L.map f, ?_, by simp [hLlen], ?_, ?_⟩
    · refine hLnd.map_on ?_
      intro v hv w hw hvw
      rw [← hf v hv, ← hf w hw, hvw]
    · intro u
      have hu := hLmem u.castSucc (Fin.castSucc_ne_last u)
      refine List.mem_map.mpr ⟨_, hu, ?_⟩
      ext
      simp [f, Nat.mod_eq_of_lt u.isLt]
    · intro j hj
      simp only [List.length_map] at hj
      simp only [List.getElem_map]
      have hadj := List.isChain_iff_getElem.mp hLch j hj
      have e1 := hf _ (List.getElem_mem (show j < L.length by omega))
      have e2 := hf _ (List.getElem_mem hj)
      rw [← e1, ← e2] at hadj
      exact (apex_adj_castSucc _ _).mp hadj

-- Adding the apex edges keeps an edge list well formed, and exactly the well-formed lists stay
-- well formed.
private theorem wellFormed_apex_iff {n : ℕ} {E : List (ℕ × ℕ)} (hn : 0 < n) :
    WellFormed (n + 1, E ++ apexEdges n n) ↔ HamiltonianPathUndirected.WellFormed (n, E) := by
  simp only [WellFormed, HamiltonianPathUndirected.WellFormed]
  have hA : (apexEdges n n).Nodup := (List.nodup_range).map fun a b h => by simpa using h
  constructor
  · rintro ⟨-, hnd, he⟩
    have hdisj := (List.nodup_append.mp hnd).2.2
    refine ⟨hn, (List.nodup_append.mp hnd).1, fun e hE => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := he e (List.mem_append_left _ hE)
    simp only [List.mem_append, not_or, mem_apexEdges] at h4
    have h1' : e.1 < n := by
      by_contra hc
      exact h4.2 ⟨by omega, by omega⟩
    have h2' : e.2 < n := by
      by_contra hc
      exact hdisj e hE e (mem_apexEdges.mpr ⟨h1', by omega⟩) rfl
    exact ⟨h1', h2', h3, h4.1⟩
  · rintro ⟨-, hnd, he⟩
    refine ⟨by omega, List.nodup_append.mpr ⟨hnd, hA, ?_⟩, ?_⟩
    · intro a ha b hb hab
      subst hab
      have := (he a ha).2.1
      have := (mem_apexEdges.mp hb).2
      omega
    · intro e hE
      rcases List.mem_append.mp hE with hE | hE
      · obtain ⟨h1, h2, h3, h4⟩ := he e hE
        refine ⟨by omega, by omega, h3, ?_⟩
        simp only [List.mem_append, not_or, mem_apexEdges]
        exact ⟨h4, by omega⟩
      · obtain ⟨h1, h2⟩ := mem_apexEdges.mp hE
        refine ⟨by omega, by omega, by omega, ?_⟩
        simp only [List.mem_append, not_or, mem_apexEdges]
        refine ⟨fun h => ?_, by omega⟩
        have := (he _ h).1
        simp at this
        omega

-- With more than twice as many vertices as edges, some vertex has no edge, so a graph on at
-- least two vertices has no Hamiltonian path.
private theorem not_feasible_of_few_edges {n : ℕ} {E : List (ℕ × ℕ)} (hn : 2 ≤ n)
    (hE : 2 * E.length < n) : ¬ HamiltonianPathUndirectedFeasible (n, E) := by
  rintro ⟨path, -, hl, hall, hadj⟩
  let S : Finset ℕ := (E.flatMap fun e => [e.1, e.2]).toFinset
  have hS : S.card < (Finset.range n).card := by
    rw [Finset.card_range]
    calc S.card ≤ (E.flatMap fun e => [e.1, e.2]).length := List.toFinset_card_le _
      _ = 2 * E.length := by
        induction E with
        | nil => rfl
        | cons e E ih => simp [List.flatMap_cons]; ring
      _ < n := hE
  obtain ⟨v, hv, hvS⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
  rw [Finset.mem_range] at hv
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem (hall ⟨v, hv⟩)
  have hcov : ∀ w : Fin n, (HamiltonianPathUndirected.Graph (n, E)).Adj ⟨v, hv⟩ w → False := by
    intro w hw
    simp only [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj] at hw
    apply hvS
    simp only [S, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rcases hw.2 with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  by_cases hj1 : j + 1 < path.length
  · exact hcov _ (hjv ▸ hadj j hj1)
  · have hj0 : 0 < j := by omega
    have := hadj (j - 1) (by omega)
    have e : path[j - 1 + 1]'(by omega) = path[j] := by simp only [show j - 1 + 1 = j by omega]
    rw [e, hjv] at this
    exact hcov _ this.symm

/-! ### The reduction on bit strings -/

open MetaMathlibExt.BitstringEncoding Computability MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)

private abbrev Bits := List Bool

-- The vertex count of an encoded instance, read from its first frame.
private def count (x : Bits) : ℕ := decodeNat (firstFrame x)

-- The encoded apex edge `(i, n)` when `i < n`.
private def apexBody (x : Bits) (i : ℕ) : Bits :=
  if i < count x then delimit (delimit (encodeNat i) ++ encodeNat (count x)) else []

-- The apex instance, with the edge list copied and the apex edges appended.
private def apexBits (x : Bits) : Bits :=
  delimit (encodeNat (count x + 1)) ++
    (afterFrame x ++ (List.range (x.length + x.length)).flatMap (apexBody x))

private def noBits : Bits := bitEncode ((0, []) : HamiltonianCycleUndirectedInstance)

private def triBits : Bits :=
  bitEncode ((3, [(0, 1)] ++ apexEdges 2 2) : HamiltonianCycleUndirectedInstance)

private def reduce (x : Bits) : Bits :=
  if (bitDecode (α := HamiltonianCycleUndirectedInstance) x).isSome then
    if decide (x.length + x.length < count x) then noBits
    else if decide (count x = 1) then (if (afterFrame x).isEmpty then triBits else noBits)
    else apexBits x
  else noBits

private theorem polyId : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode

private theorem polyDouble :
    IsPolyTime fun x : Bits => List.replicate (x.length + x.length) false := by
  have h : (fun x : Bits => List.replicate (x.length + x.length) false) =
      scan (fun (_ : Unit) _ => ((), [false, false])) (fun _ => []) () := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih =>
      simp only [scan, ← ih, List.length_cons]
      rw [show x.length + 1 + (x.length + 1) = (x.length + x.length) + 1 + 1 by omega,
        List.replicate_succ, List.replicate_succ]
      rfl
  rw [h]
  exact polyScan _ _ _

-- The binary encoding of a unary length.
private theorem polyLenNat {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => encodeNat (f s).length := by
  have h := (hf.comp polyFramedLength).comp polyFirstFrame
  convert h using 2 with s
  simpa using (firstFrame_delimit (encodeNat (f s).length) []).symm

private theorem polyCountNat {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => encodeNat (count (f s)) := by
  have h := polyEncodeAdd (hf.comp polyFirstFrame) (polyConst [])
  convert h using 2 with s
  simp [count]
  rfl

private theorem polyApexBits : IsPolyTime apexBits := by
  have hn : IsPolyTime fun s => encodeNat (count s + 1) := by
    have h := polyEncodeAdd polyFirstFrame (polyConst [true])
    convert h using 2 with s
    simp [count]
    rfl
  have hb : IsPolyTime fun s => apexBody (afterFrame s) (firstFrame s).length := by
    have hi := polyLenNat polyFirstFrame
    have hc := polyCountNat polyAfterFrame
    have ht := polyNatLt hi (polyAfterFrame.comp polyFirstFrame)
    have h := polyIte ht ((polyPack hi hc).comp polyDelimit) (polyConst [])
    convert h using 2 with s
    simp only [apexBody, count, Function.comp_apply, decode_encodeNat]
    congr 1
    simp
  exact polyPack hn (polyAppend polyAfterFrame (polyFlatMapRange polyDouble hb))

private theorem polyReduce : IsPolyTime reduce := by
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) _ polyId
  have h2 : IsPolyTime fun s : Bits => encodeNat (s.length + s.length) := by
    have h := polyEncodeAdd (polyLenNat polyId) (polyLenNat polyId)
    convert h using 2 with s
    simp
  have t1 := polyNatLt h2 polyFirstFrame
  have t2 := polyNatEq polyFirstFrame (polyConst [true])
  have h := polyIte hd (polyIte t1 (polyConst noBits) (polyIte t2
    (polyIte (polyAfterFrame.comp polyIsEmpty) (polyConst triBits) (polyConst noBits))
    polyApexBits)) (polyConst noBits)
  convert h using 2 with s
  simp only [reduce, count, Function.comp_def, decode_encodeNat]
  rfl

/-! ### Correctness on every bit string -/

private theorem decodeNat_of_decode {p : Bits} {N : ℕ} (h : bitDecode (α := ℕ) p = some N) :
    decodeNat p = N :=
  Option.some.inj h

private theorem blocks_of_decode {r : Bits} {E : List (ℕ × ℕ)}
    (h : bitDecode (α := List (ℕ × ℕ)) r = some E) :
    ∃ bs : List Bits, r = (bs.map delimit).flatten ∧ bs.mapM bitDecode = some E := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some E at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, blocks_decode_sound hb, hm⟩

private theorem flatMap_apexBody_min (x : Bits) (m : ℕ) :
    (List.range m).flatMap (apexBody x) = (List.range (min m (count x))).flatMap
      fun i => delimit (delimit (encodeNat i) ++ encodeNat (count x)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    rcases Nat.lt_or_ge m (count x) with h | h
    · rw [show min (m + 1) (count x) = min m (count x) + 1 by omega, List.range_succ,
        List.flatMap_append, show min m (count x) = m by omega]
      simp [apexBody, h]
    · rw [show min (m + 1) (count x) = min m (count x) by omega]
      simp [apexBody, show ¬ m < count x by omega]

private theorem encode_apexEdges (n : ℕ) :
    bitEncode (apexEdges n n) =
      (List.range n).flatMap fun i => delimit (delimit (encodeNat i) ++ encodeNat n) := by
  change (((apexEdges n n).map bitEncode).map delimit).flatten = _
  simp only [apexEdges, List.map_map, List.flatMap]
  rfl

private theorem decode_apexBits {x : Bits} {N : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x = some (N, E))
    (hN : N ≤ x.length + x.length) :
    bitDecode (α := HamiltonianCycleUndirectedInstance) (apexBits x) =
      some (N + 1, E ++ apexEdges N N) := by
  obtain ⟨p, r, hxe, hp, hr⟩ := decoded_pair_parts hx
  have hc : count x = N := by
    rw [count, hxe, firstFrame_delimit]
    exact decodeNat_of_decode hp
  have ha : afterFrame x = r := by rw [hxe, afterFrame_delimit]
  obtain ⟨bs, hrb, hm⟩ := blocks_of_decode hr
  have hfl : (List.range (x.length + x.length)).flatMap (apexBody x) =
      bitEncode (apexEdges N N) := by
    rw [flatMap_apexBody_min, encode_apexEdges, hc, Nat.min_eq_right hN]
  have hw : afterFrame x ++ (List.range (x.length + x.length)).flatMap (apexBody x) =
      ((bs ++ (apexEdges N N).map bitEncode).map delimit).flatten := by
    rw [ha, hfl, hrb, List.map_append, List.flatten_append]
    rfl
  have hdw : bitDecode (α := List (ℕ × ℕ))
      (afterFrame x ++ (List.range (x.length + x.length)).flatMap (apexBody x)) =
        some (E ++ apexEdges N N) := by
    rw [hw]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hm,
      mapM_bitDecode_map_bitEncode]
    rfl
  unfold apexBits
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hdw, hc]
  change (bitDecode (α := ℕ) (bitEncode (N + 1))).bind _ = _
  rw [bitDecode_bitEncode]
  rfl

private theorem flatten_delimit_eq_nil {bs : List Bits} (h : (bs.map delimit).flatten = []) :
    bs = [] := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    have := congrArg List.length h
    simp [length_delimit] at this

private theorem cycleDec_noBits : hamiltonianCycleUndirectedDec noBits = false := by
  simp [hamiltonianCycleUndirectedDec, noBits, WellFormed]

private theorem cycleDec_triBits : hamiltonianCycleUndirectedDec triBits = true := by
  have hw : HamiltonianPathUndirected.WellFormed (2, [(0, 1)]) := by
    unfold HamiltonianPathUndirected.WellFormed; decide
  have hf : HamiltonianPathUndirectedFeasible (2, [(0, 1)]) := by
    refine ⟨[0, 1], by decide, rfl, fun v => by fin_cases v <;> simp, ?_⟩
    intro j hj
    have : j = 0 := by simp at hj; omega
    subst this
    simp [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph]
  simp only [hamiltonianCycleUndirectedDec, triBits, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨(wellFormed_apex_iff (by norm_num)).mpr hw, le_refl _, apex_isHamiltonian le_rfl hf⟩

open Classical in
private theorem pathDec_eq_cycleDec_reduce (x : Bits) :
    HamiltonianPathUndirected.hamiltonianPathUndirectedDec x =
      hamiltonianCycleUndirectedDec (reduce x) := by
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none =>
    have hr : reduce x = noBits := by simp [reduce, hx]
    rw [hr, cycleDec_noBits]
    simp [HamiltonianPathUndirected.hamiltonianPathUndirectedDec, hx]
  | some i =>
    obtain ⟨N, E⟩ := i
    obtain ⟨p, r, hxe, hp, hrE⟩ := decoded_pair_parts hx
    have hc : count x = N := by
      rw [count, hxe, firstFrame_delimit]
      exact decodeNat_of_decode hp
    have ha : afterFrame x = r := by rw [hxe, afterFrame_delimit]
    have hEx : E.length ≤ x.length := decoded_snd_list_length_le hx
    have hpath : HamiltonianPathUndirected.hamiltonianPathUndirectedDec x =
        decide (HamiltonianPathUndirected.WellFormed (N, E) ∧
          HamiltonianPathUndirectedFeasible (N, E)) := by
      simp [HamiltonianPathUndirected.hamiltonianPathUndirectedDec, hx]
    rw [hpath]
    by_cases h1 : x.length + x.length < N
    · have hr : reduce x = noBits := by simp [reduce, hx, hc, h1]
      rw [hr, cycleDec_noBits, decide_eq_false_iff_not]
      rintro ⟨-, hf⟩
      have hx0 : 0 < x.length := by
        rcases x with _ | ⟨b, x⟩
        · have h0 : bitDecode (α := HamiltonianCycleUndirectedInstance) [] = none := rfl
          simp [h0] at hx
        · simp
      exact not_feasible_of_few_edges (by omega) (by omega) hf
    by_cases h2 : N = 1
    · subst h2
      obtain ⟨bs, hrb, hm⟩ := blocks_of_decode hrE
      by_cases hr0 : r = []
      · have hb : bs = [] := flatten_delimit_eq_nil (hrb ▸ hr0)
        subst hb
        have hE : E = [] := by simpa using hm.symm
        subst hE
        have hr : reduce x = triBits := by simp [reduce, hx, hc, h1, ha, hr0]
        rw [hr, cycleDec_triBits, decide_eq_true_eq]
        refine ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, [0], by simp, rfl,
          fun v => by simp [Subsingleton.elim v 0], fun j hj => by simp at hj⟩
      · have hr : reduce x = noBits := by
          simp [reduce, hx, hc, h1, ha, List.isEmpty_iff, hr0]
        rw [hr, cycleDec_noBits, decide_eq_false_iff_not]
        rintro ⟨⟨-, -, he⟩, -⟩
        have hE : E ≠ [] := by
          rintro rfl
          have : bs = [] := List.eq_nil_of_length_eq_zero
            (length_eq_of_mapM_eq_some bitDecode hm).symm
          exact hr0 (by rw [hrb, this]; rfl)
        obtain ⟨e, he'⟩ := List.exists_mem_of_ne_nil E hE
        have := he e he'
        omega
    · have hr : reduce x = apexBits x := by simp [reduce, hx, hc, h1, h2]
      rw [hr]
      simp only [hamiltonianCycleUndirectedDec, decode_apexBits hx (by omega)]
      rcases Nat.lt_or_ge N 2 with h3 | h3
      · have h0 : N = 0 := by omega
        subst h0
        simp [HamiltonianPathUndirected.WellFormed, HamiltonianCycleUndirectedFeasible]
      · rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
          wellFormed_apex_iff (by omega)]
        constructor
        · rintro ⟨hw, hf⟩
          exact ⟨hw, by omega, apex_isHamiltonian h3 hf⟩
        · rintro ⟨hw, -, hh⟩
          exact ⟨hw, feasible_of_apex_isHamiltonian h3 hh⟩

/-! ### The reductions -/

/-- **HAMILTONIAN PATH (UNDIRECTED) reduces to HAMILTONIAN CYCLE (UNDIRECTED).** There is a
polynomial-time map on bit strings that sends every bit string accepted by HAMILTONIAN PATH
(UNDIRECTED) to one accepted by HAMILTONIAN CYCLE (UNDIRECTED), and every other bit string,
undecodable and malformed ones included, to one that HAMILTONIAN CYCLE (UNDIRECTED) rejects.

Source: derived here (a new vertex adjacent to every vertex). -/
public theorem hamiltonianPathUndirected_polyManyOneRed_hamiltonianCycleUndirected :
    Cslib.Complexity.PolyManyOneRed
      HamiltonianPathUndirected.hamiltonianPathUndirectedDec hamiltonianCycleUndirectedDec :=
  ⟨reduce, polyReduce, pathDec_eq_cycleDec_reduce⟩

/-- **SAT reduces to HAMILTONIAN CYCLE (UNDIRECTED).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), HAMILTONIAN CIRCUIT; R. M. Karp, "Reducibility among combinatorial
problems" (1972). -/
public theorem satDec_polyManyOneRed_hamiltonianCycleUndirected :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCycleUndirectedDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected
    hamiltonianPathUndirected_polyManyOneRed_hamiltonianCycleUndirected

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
