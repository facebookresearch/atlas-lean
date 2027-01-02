/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.IntegrityPreservingCutMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Unit-weight STEINER TREE on bipartite graphs belongs to NP

The certificate lists the endpoint pairs in input order, their colours, the selected pairs
and a table of vertices with depths. The verifier checks a two-colouring of the entire graph,
unit weights, and a budget on the number of selected pairs. The vertex table must cover the
terminals, have strictly increasing keys below the vertex count, and include a root such that
every other listed vertex has a listed neighbour of smaller depth along a selected edge.

Each yes-instance of bit length `m` has an accepted certificate of at most `213 * (m + 1)²`
bits. The verifier rejects undecodable inputs and certificates.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeBipartite

open SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- Well-formedness of an instance: it is a well-formed STEINER TREE IN GRAPHS instance, every
edge has weight `1`, its graph is bipartite, it has at least one vertex, and `K` is positive. -/
@[expose] public def WellFormed (i : SteinerTreeInstance) : Prop :=
  SteinerTree.WellFormed i ∧ (∀ e ∈ i.2.1, e.2.2 = 1) ∧
    (SteinerTree.Graph i i.2.1).IsBipartite ∧ 0 < i.1 ∧ 0 < i.2.2.2

open Classical in
/-- STEINER TREE IN GRAPHS with unit weights on bipartite graphs as a decision problem over
bitstrings. -/
@[expose] public noncomputable def steinerTreeBipartiteDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SteinerTreeInstance) x with
  | some i => decide (WellFormed i ∧ SteinerTreeFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open IntegrityPreservingCut (Bits Rows side side_iff connected_of_side make_side rows_bound
  sideRaw sideRaw_eq polySide keys)
open GraphColoring.Verification (ok gcCheck isPolyTime_gcCheck encoded_pairs_length)
open MaximumLeafSpanningTree (inListRaw pairEqRaw_eq)
open BanksWinner (nodupRaw nodupRaw_nat polyNodupRaw)

private abbrev Certificate := Rows × Rows × Rows × Rows

private def unitEdge (p : ℕ × ℕ) : ℕ × ℕ × ℕ := (p.1, p.2, 1)

private def check (i : SteinerTreeInstance) (c : Certificate) : Bool :=
  let (E, C, T, R) := c
  decide (E.map unitEdge = i.2.1) && ok i.1 2 E C && decide i.2.2.1.Nodup &&
    decide (0 < i.1) && decide (0 < i.2.2.2) && decide (T ⊆ E) &&
    decide (T.length ≤ i.2.2.2) && side i.1 T i.2.2.1 R

private theorem graph_unit (i : SteinerTreeInstance) (E : Rows) :
    SteinerTree.Graph i (E.map unitEdge) = edgeGraph i.1 E := by
  rw [SteinerTree.Graph, List.map_map]
  change edgeGraph i.1 (E.map id) = _
  rw [List.map_id]

private theorem cost_unit (T : Rows) :
    ((T.map unitEdge).map fun e => e.2.2).sum = T.length := by
  simp [List.map_map, Function.comp_def, unitEdge, List.map_const', List.sum_replicate]

private theorem unit_inj : Function.Injective unitEdge := by
  intro p q h
  exact congrArg (fun e : ℕ × ℕ × ℕ => (e.1, e.2.1)) h

/-! ### Soundness -/

private theorem sound {i : SteinerTreeInstance} {c : Certificate} (h : check i c = true) :
    WellFormed i ∧ SteinerTreeFeasible i := by
  obtain ⟨n, L, U, K⟩ := i
  obtain ⟨E, C, T, R⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨rfl, hg, hu, hn, hk, hs, hl, hr⟩ := h
  obtain ⟨⟨hd, he⟩, hb⟩ := GraphColoring.Verification.sound hg
  obtain ⟨⟨-, bound⟩, cover, -⟩ := side_iff.mp hr
  have valid : ∀ u ∈ U, u < n := fun u h => bound u (cover h)
  constructor
  · refine ⟨⟨hd.map unit_inj, ?_, ?_, hu, valid⟩, ?_, ?_, hn, hk⟩
    · intro e hem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hem
      exact ⟨(he p hp).1, (he p hp).2.1, (he p hp).2.2.1, Nat.zero_lt_one⟩
    · intro e hem f hfm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hfm
      rintro (h | h)
      · exact congrArg unitEdge (Prod.ext h.1 h.2)
      · exact ((he p hp).2.2.2 ((show q = (p.2, p.1) from Prod.ext h.2.symm h.1.symm) ▸ hq)).elim
    · exact List.forall_mem_map.mpr fun _ _ => rfl
    · rw [graph_unit]
      exact hb
  · let F := E.filter fun p => decide (p ∈ T)
    have mem (p) : p ∈ F ↔ p ∈ T := by
      simp only [F, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨hs h, h⟩⟩
    have sub : F.Sublist E := List.filter_sublist
    refine ⟨F.map unitEdge, sub.map _, ?_, valid, ?_⟩
    · rw [cost_unit]
      have hsub : F ⊆ T := fun {p} => (mem p).mp
      exact (List.subperm_of_subset (sub.nodup hd) hsub).length_le.trans hl
    · let S := Finset.univ.filter fun v : Fin n => v.val ∈ keys R
      have hS (v : Fin n) : v ∈ S ↔ v.val ∈ keys R := by simp [S]
      have hc := connected_of_side hr hS
      have eq : edgeGraph n F = edgeGraph n T := by
        ext u v
        simp only [edgeGraph, SimpleGraph.fromRel_adj, mem]
      intro a ha ha' b hb hb'
      rw [graph_unit, eq]
      exact (hc.preconnected ⟨⟨a, ha'⟩, (hS _).mpr (cover ha)⟩
        ⟨⟨b, hb'⟩, (hS _).mpr (cover hb)⟩).map (SimpleGraph.Embedding.induce _).toHom

/-! ### Completeness and the bit bound -/

private theorem short {x : List Bool} {n K : ℕ} {E C T R : Rows} {U : List ℕ}
    (hx : bitDecode x = some (n, E.map unitEdge, U, K))
    (he : ∀ p ∈ E, p.1 < n ∧ p.2 < n) (lc : C.length = E.length)
    (bc : ∀ p ∈ C, p.1 < 2 * E.length ∧ p.2 < 2 * E.length) (ht : T.Sublist E)
    (hr : side n T U R = true) (br : ∀ p ∈ R, p.1 < n ∧ p.2 < R.length) :
    (bitEncode (E, C, T, R)).length ≤ 213 * (x.length + 1) ^ 2 := by
  have le : E.length ≤ x.length := by simpa using decoded_middle_list_length_le hx
  have sn : n.size ≤ x.length + 1 := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := MinimumEquivalentDigraph.size_decodeNat_le p
    rw [Option.some.inj hp] at h
    simp only [List.length_append, length_delimit]
    omega
  have lt := ht.length_le
  have lr := rows_bound hr
  -- Each of the four tables has at most `B` rows and each field uses at most `B` bits.
  -- The first three tables are framed, so the total bound is seven table bounds plus three bits.
  let B := 2 * (x.length + 1)
  have small (v : ℕ) (hv : v < n ∨ v < B) : v.size ≤ B := by
    rcases hv with h | h
    · exact (Nat.size_le_size h.le).trans (by unfold B; omega)
    · exact Nat.size_le.mpr (h.trans Nat.lt_two_pow_self)
  have bound (A : Rows) (ha : A.length ≤ B)
      (hp : ∀ p ∈ A, (p.1 < n ∨ p.1 < B) ∧ (p.2 < n ∨ p.2 < B)) :
      (bitEncode A).length ≤ 30 * (x.length + 1) ^ 2 := by
    rw [encoded_pairs_length]
    refine (List.sum_le_length_nsmul _ (6 * B + 3) ?_).trans ?_
    · intro u hu
      obtain ⟨p, h, rfl⟩ := List.mem_map.mp hu
      have h₁ := small _ (hp p h).1
      have h₂ := small _ (hp p h).2
      omega
    · rw [List.length_map, smul_eq_mul]
      apply (Nat.mul_le_mul_right _ ha).trans
      unfold B
      nlinarith
  have edges (p) (h : p ∈ E) : (p.1 < n ∨ p.1 < B) ∧ (p.2 < n ∨ p.2 < B) :=
    ⟨.inl (he p h).1, .inl (he p h).2⟩
  have e := bound E (by unfold B; omega) edges
  have t := bound T (by unfold B; omega) fun p h => edges p (ht.subset h)
  have c := bound C (by unfold B; omega) fun p h => by
    obtain ⟨ha, hb⟩ := bc p h
    exact ⟨.inr (by unfold B; omega), .inr (by unfold B; omega)⟩
  have r := bound R (by unfold B; omega) fun p h =>
    ⟨.inl (br p h).1, .inr ((br p h).2.trans_le (by unfold B; omega))⟩
  change (delimit (bitEncode E) ++ (delimit (bitEncode C) ++
    (delimit (bitEncode T) ++ bitEncode R))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

private theorem complete {x : List Bool} {i : SteinerTreeInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : SteinerTreeFeasible i) :
    ∃ c : Certificate, check i c = true ∧ (bitEncode c).length ≤ 213 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨n, L, U, K⟩ := i
  have hl : ∃ E : Rows, E.map unitEdge = L := by
    refine ⟨L.map fun e => (e.1, e.2.1), ?_⟩
    rw [List.map_map]
    refine Eq.trans ?_ (List.map_id L)
    apply List.map_congr_left
    intro e h
    exact Prod.ext rfl (Prod.ext rfl (hw.2.1 e h).symm)
  obtain ⟨E, rfl⟩ := hl
  obtain ⟨⟨hd, he, hu, nd, ht⟩, -, hb, hn, hk⟩ := hw
  have hg : GraphColoring.WellFormed (n, E, 2) := by
    refine ⟨(List.nodup_map_iff unit_inj).mp hd, fun p hp => ?_⟩
    obtain ⟨a, b, d, -⟩ := he _ (List.mem_map_of_mem hp)
    refine ⟨a, b, d, fun h => d ?_⟩
    have eq := hu _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem h) (.inr ⟨rfl, rfl⟩)
    exact congrArg Prod.fst eq
  rw [graph_unit] at hb
  obtain ⟨C, hc, lc, bc⟩ := GraphColoring.Verification.complete hg hb
  obtain ⟨W, hW, cost, -, reach⟩ := hf
  obtain ⟨T, hs, rfl⟩ := List.sublist_map_iff.mp hW
  rw [cost_unit] at cost
  have component : ∃ D : (edgeGraph n T).ConnectedComponent,
      ∀ v : Fin n, v.val ∈ U → v ∈ D.supp := by
    by_cases h : ∃ a, a ∈ U
    · obtain ⟨a, ha⟩ := h
      refine ⟨(edgeGraph n T).connectedComponentMk ⟨a, ht a ha⟩, fun v hv => ?_⟩
      apply SimpleGraph.ConnectedComponent.sound
      simpa only [graph_unit] using reach v.val hv v.isLt a ha (ht a ha)
    · exact ⟨(edgeGraph n T).connectedComponentMk ⟨0, hn⟩, fun v hv => (h ⟨_, hv⟩).elim⟩
  obtain ⟨D, hD⟩ := component
  have conn : ((edgeGraph n T).induce (D.supp.toFinset : Set (Fin n))).Connected := by
    rw [Set.coe_toFinset]
    exact D.connected_toSimpleGraph
  obtain ⟨R, hr, -, -, br⟩ := make_side (E := T) conn ht
    (fun v h => Set.mem_toFinset.mpr (hD v h))
  refine ⟨(E, C, T, R), ?_, short hx (fun p h => ⟨(hg.2 p h).1, (hg.2 p h).2.1⟩)
    lc bc hs hr br⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact ⟨trivial, hc, nd, hn, hk, hs.subset, cost, hr⟩

/-! ### Polynomial-time verification of raw bit strings -/

-- Match an ordered pair with the corresponding unit-weight triple.
private def matchesUnit (_ p e : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame e)) &&
    (decide (decodeNat (afterFrame p) = decodeNat (firstFrame (afterFrame e))) &&
      decide (decodeNat (encodeNat 1) = decodeNat (afterFrame (afterFrame e))))

private def raw (x w : Bits) : Bool :=
  let N := firstFrame x
  let L := firstFrame (afterFrame x)
  let U := firstFrame (afterFrame (afterFrame x))
  let K := afterFrame (afterFrame (afterFrame x))
  let E := firstFrame w
  let C := firstFrame (afterFrame w)
  let T := firstFrame (afterFrame (afterFrame w))
  let R := afterFrame (afterFrame (afterFrame w))
  all2 matchesUnit [] E L && gcCheck (delimit N ++ (delimit E ++ bitEncode (2 : ℕ))) C &&
    nodupRaw true U && decide (decodeNat [] < decodeNat N) && decide (decodeNat [] < decodeNat K) &&
    allF inListRaw E T && !frameLt K T && sideRaw N T U R

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := SteinerTreeInstance) q.1).any fun i =>
    (bitDecode (α := Certificate) q.2).any (check i)

private theorem raw_eq {x w : Bits} {i : SteinerTreeInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : raw x w = check i c := by
  obtain ⟨hn, hluk⟩ := decode_pair_fields hx
  obtain ⟨hl, huk⟩ := decode_pair_fields hluk
  obtain ⟨hu, hk⟩ := decode_pair_fields huk
  obtain ⟨he, hctr⟩ := decode_pair_fields hw
  obtain ⟨hc, htr⟩ := decode_pair_fields hctr
  obtain ⟨ht, hr⟩ := decode_pair_fields htr
  have hm := all2_decode (P := matchesUnit) (c := []) (Q := fun a b => decide (unitEdge a = b))
    he hl (by
    intro p e a b hp hb
    obtain ⟨ha₁, ha₂⟩ := decode_pair_fields hp
    obtain ⟨hb₁, hb₂₃⟩ := decode_pair_fields hb
    obtain ⟨hb₂, hb₃⟩ := decode_pair_fields hb₂₃
    simp only [matchesUnit, unitEdge, Option.some.inj ha₁, Option.some.inj ha₂,
      Option.some.inj hb₁, Option.some.inj hb₂, Option.some.inj hb₃, decode_encodeNat,
      Prod.ext_iff, Bool.decide_and])
  have hs := allF_decode (P := inListRaw) (c := firstFrame w)
    (Q := fun p => c.1.any fun q => decide (p = q)) ht fun _ _ h =>
      anyF_decode he fun _ _ he' => pairEqRaw_eq h he'
  have edges : all2 matchesUnit [] (firstFrame w) (firstFrame (afterFrame x)) = true ↔
      c.1.map unitEdge = i.2.1 := by
    rw [hm, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨len, rows⟩
      apply List.ext_getElem (by simp [len])
      intro j h₁ h₂
      have hj : j < (c.1.zip i.2.1).length := by simp [len, h₂]
      simpa [List.getElem_zip] using rows _ (List.getElem_mem hj)
    · intro h
      rw [← h]
      simp [List.forall_mem_iff_getElem, List.getElem_zip]
  have selected : allF inListRaw (firstFrame w) (firstFrame (afterFrame (afterFrame w))) = true ↔
      c.2.2.1 ⊆ c.1 := by
    rw [hs, List.all_eq_true]
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · intro h p hp
      obtain ⟨_, ha, rfl⟩ := h p hp
      exact ha
    · exact fun h p hp => ⟨p, h hp, rfl⟩
  rw [Bool.eq_iff_iff]
  simp only [raw, check, Bool.and_eq_true, edges, gcCheck,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hn, he, hc, bitDecode_bitEncode, Option.map_some, nodupRaw_nat hu,
    selected, sideRaw_eq hn ht hu hr, frameLt_decode ht, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq, Option.some.inj hn, Option.some.inj hk,
    show decodeNat [] = 0 from rfl]

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem polyVerify : IsPolyTime verify := by
  have m := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod m m)
  have triples := polyDecodable_list (polyDecodable_prod m (polyDecodable_prod m m))
  have inst : PolyDecodable SteinerTreeInstance := polyDecodable_prod m
    (polyDecodable_prod triples (polyDecodable_prod (polyDecodable_list m) m))
  have cert : PolyDecodable Certificate := polyDecodable_prod pairs
    (polyDecodable_prod pairs (polyDecodable_prod pairs pairs))
  have f := polyFirstFrame
  have g := polyAfterFrame
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := f.comp unpack
  have hw := g.comp unpack
  have n := hx.comp f
  have u := ((hx.comp g).comp g).comp f
  have k := ((hx.comp g).comp g).comp g
  have e := hw.comp f
  have t := ((hw.comp g).comp g).comp f
  have r := ((hw.comp g).comp g).comp g
  have p := g.comp f
  have a := g.comp g
  have matchRow : IsPolyTime fun s => matchesUnit (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyNatEq (p.comp f) (a.comp f)) (combine Bool.and
      (polyNatEq (p.comp g) ((a.comp g).comp f))
      (polyNatEq (polyConst (encodeNat 1)) ((a.comp g).comp g)))
  have graph := (StreamScan.polyPair (polyPack n (polyPack e (polyConst (bitEncode (2 : ℕ)))))
    ((hw.comp g).comp f)).comp isPolyTime_gcCheck
  have input := combine Bool.and (combine Bool.and (combine Bool.and
    (polyAll2 matchRow (polyConst []) e ((hx.comp g).comp f)) graph) (polyNodupRaw true u))
    (polyNatLt (polyConst []) n)
  have sub : IsPolyTime fun s => inListRaw (firstFrame s) (afterFrame s) := by
    unfold inListRaw
    refine polyAnyF ?_ g f
    exact combine Bool.and (polyNatEq (f.comp f) p) (polyNatEq (f.comp g) a)
  have selected := combine Bool.and (combine Bool.and (combine Bool.and input
    (polyNatLt (polyConst []) k)) (polyAllF sub e t)) (polyNotB (polyFrameLt k t))
  have run := combine Bool.and (combine Bool.and (inst _ hx) (cert _ hw))
    (combine Bool.and selected (polySide n t u r))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw run ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]
  change ((bitDecode (α := SteinerTreeInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome && raw x w) = _
  cases hi : bitDecode (α := SteinerTreeInstance) x with
  | none => simp [verify, hi]
  | some i =>
    cases hc : bitDecode (α := Certificate) w with
    | none => simp [verify, hi, hc]
    | some c => simpa [verify, hi, hc] using raw_eq hi hc

/-- **STEINER TREE IN GRAPHS with unit weights on bipartite graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem steinerTreeBipartite_mem_NP :
    steinerTreeBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 213 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  unfold steinerTreeBipartiteDec
  cases hx : bitDecode (α := SteinerTreeInstance) x with
  | none => simp [verify, hx]
  | some i =>
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, h, hc⟩ := complete hx hw hf
      refine ⟨bitEncode c, by simpa using hc, ?_⟩
      simp [verify, hx, h]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hx, hw] at hv
      | some c => exact sound (c := c) (by simpa [verify, hx, hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeBipartite
