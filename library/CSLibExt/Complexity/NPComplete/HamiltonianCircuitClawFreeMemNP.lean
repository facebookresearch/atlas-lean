/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitClawFreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# HAMILTONIAN CIRCUIT for claw-free graphs belongs to NP

The witness gives the vertices twice: in increasing order and in circuit order. We check that
both lists have length `n`, that the first increases strictly up to the sentinel `n`, and that
every entry of the first occurs in the second. Thus both enumerate `Fin n` exactly once. This
lets us check the closing edge as well as successive edges, and search for an induced claw by
four nested loops over certificate entries, without ever looping up to a binary input number.
For a yes-instance every vertex occurs on an edge, so even the explicit vertex lists are short.

To check the simple edge list, use the graph coloring verifier with each vertex as its own
color. The edge list itself supplies those color pairs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitClawFree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open HamiltonianCycleUndirected (Graph HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible)
open MaximumLeafSpanningTree (ascending ascending_iff gcInst)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- `Bits`, `Edges`, `adjacent`, `adjacent_eq`, `linked`, `linked_iff`, `vertices_le` and
-- `polyAdjacent` are public, without pages, for reuse in
-- `CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitMemNP`.
public abbrev Bits := List Bool
public abbrev Edges := List (ℕ × ℕ)
private abbrev Certificate := List ℕ × List ℕ

/-! ### Checking edges -/

open GraphColoring.Verification in
private theorem selfColor_iff {n : ℕ} {es : Edges} :
    ok n n es es = true ↔ GraphColoring.WellFormed (n, es, n) := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hnd, hw⟩
  have hr := recs_map es id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, allPairs_iff, List.pairwise_map, id_eq]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, fun e he => ?_⟩, ?_⟩
  · obtain ⟨hu, hv, huv, -⟩ := hw e he
    exact (single_iff ..).2 ⟨hu, hv, hu, hv, huv, huv⟩
  · refine hnd.imp_of_mem fun {e f} he hf hne => (pairOk_iff ..).2 ?_
    exact ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hw e he).2.2.2
      (by rw [show (e.2, e.1) = f from Prod.ext h.2 h.1]; exact hf), id, id, id, id⟩

private def matchesEdge (p e : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame e))

public def adjacent (E u v : Bits) : Bool :=
  !decide (decodeNat u = decodeNat v) &&
    (anyF matchesEdge (delimit u ++ v) E || anyF matchesEdge (delimit v ++ u) E)

private theorem hasEdge_iff {E u v : Bits} {es : Edges} {a b : ℕ}
    (he : bitDecode E = some es) (ha : decodeNat u = a) (hb : decodeNat v = b) :
    anyF matchesEdge (delimit u ++ v) E = true ↔ (a, b) ∈ es := by
  rw [anyF_decode (Q := fun e => decide ((a, b) = e)) he]
  · simp [List.any_eq_true]
  · intro e p hp
    obtain ⟨hu, hv⟩ := decode_pair_fields hp
    simp only [matchesEdge, firstFrame_delimit, afterFrame_delimit, ha, hb, Option.some.inj hu,
      Option.some.inj hv, Prod.ext_iff, Bool.decide_and]

public def linked (es : Edges) (a b : ℕ) : Bool :=
  decide (a ≠ b ∧ ((a, b) ∈ es ∨ (b, a) ∈ es))

public theorem adjacent_eq {E u v : Bits} {es : Edges} {a b : ℕ}
    (he : bitDecode E = some es) (ha : decodeNat u = a) (hb : decodeNat v = b) :
    adjacent E u v = linked es a b := by
  rw [Bool.eq_iff_iff]
  simp only [adjacent, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true, hasEdge_iff he ha hb, hasEdge_iff he hb ha,
    ha, hb, linked, decide_eq_true_eq]

public theorem linked_iff {n : ℕ} {es : Edges} {a b : Fin n} :
    linked es a.val b.val = true ↔ (Graph (n, es)).Adj a b := by
  simp only [linked, decide_eq_true_eq, ne_eq, Fin.val_inj]
  rfl

/-! ### Looking for a claw -/

/-- Try a vertex from the leading list, pushing it just after that list in the context. -/
private def seek (P : Bits → Bool) (s : Bits) : Bool :=
  anyF (fun t v => P (delimit (firstFrame t) ++ (delimit v ++ afterFrame t))) s (firstFrame s)

private theorem seek_eq {V : Bits} {vs : List ℕ} (hv : bitDecode V = some vs)
    {P : Bits → Bool} {t : Bits} {Q : ℕ → Bool}
    (h : ∀ v a, decodeNat v = a → P (delimit V ++ (delimit v ++ t)) = Q a) :
    seek P (delimit V ++ t) = vs.any Q := by
  rw [seek, firstFrame_delimit]
  refine anyF_decode hv fun v a ha => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, h v a (Option.some.inj ha)]

private def claw (E c a b d : Bits) : Bool :=
  !decide (decodeNat a = decodeNat b) && !decide (decodeNat a = decodeNat d) &&
    !decide (decodeNat b = decodeNat d) && adjacent E c a && adjacent E c b && adjacent E c d &&
    !adjacent E a b && !adjacent E a d && !adjacent E b d

private def topClaw (s : Bits) : Bool :=
  let t := afterFrame s
  let u := afterFrame t
  let v := afterFrame u
  let w := afterFrame v
  claw (afterFrame w) (firstFrame w) (firstFrame v) (firstFrame u) (firstFrame t)

private def noClaw (E V : Bits) : Bool :=
  !seek (seek (seek (seek topClaw))) (delimit V ++ E)

private def formsClaw (es : Edges) (c a b d : ℕ) : Bool :=
  !decide (a = b) && !decide (a = d) && !decide (b = d) &&
    linked es c a && linked es c b && linked es c d &&
    !linked es a b && !linked es a d && !linked es b d

private theorem findClaw_eq {V E : Bits} {es : Edges} {vs : List ℕ}
    (he : bitDecode E = some es) (hv : bitDecode V = some vs) :
    noClaw E V =
      !(vs.any fun c => vs.any fun a => vs.any fun b => vs.any (formsClaw es c a b)) := by
  unfold noClaw
  apply congrArg Bool.not
  refine seek_eq hv fun C c hc => seek_eq hv fun A a ha => seek_eq hv fun B b hb =>
    seek_eq hv fun D d hd => ?_
  simp only [topClaw, firstFrame_delimit, afterFrame_delimit, claw, formsClaw, ha, hb, hd,
    adjacent_eq he hc ha, adjacent_eq he hc hb, adjacent_eq he hc hd, adjacent_eq he ha hb,
    adjacent_eq he ha hd, adjacent_eq he hb hd]

private theorem noClaw_iff {n : ℕ} {E V : Bits} {es : Edges} {vs : List (Fin n)}
    (he : bitDecode E = some es) (hv : bitDecode V = some (vs.map Fin.val))
    (hall : ∀ v, v ∈ vs) : noClaw E V = true ↔ (Graph (n, es)).IsClawFree := by
  have h : ∀ P : ℕ → Bool, (vs.map Fin.val).any P = true ↔ ∃ v : Fin n, P v.val = true := by
    intro P
    simp [List.any_eq_true, hall]
  rw [findClaw_eq he hv, Bool.not_eq_true', ← Bool.not_eq_true]
  simp only [h, formsClaw, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    decide_eq_true_eq, Fin.val_inj, linked_iff, SimpleGraph.IsClawFree]
  apply not_congr
  refine exists_congr fun c => exists_congr fun a => exists_congr fun b => exists_congr fun d => ?_
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hab, had⟩, hbd⟩, ca⟩, cb⟩, cd⟩, ab⟩, ad⟩, bd⟩
    exact ⟨ca.ne, cb.ne, cd.ne, hab, had, hbd, ca, cb, cd, ab, ad, bd⟩
  · rintro ⟨-, -, -, hab, had, hbd, ca, cb, cd, ab, ad, bd⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hab, had⟩, hbd⟩, ca⟩, cb⟩, cd⟩, ab⟩, ad⟩, bd⟩

/-! ### Verifying the vertex order -/

open Cslib.Complexity.PolynomialEncoding in
/-- Compare each vertex with the next and the last with the sentinel. The payloads need not
be canonical encodings, so shift the original frames before decoding them. -/
private theorem all2Next {X S C : Bits} {xs : List ℕ} {s : ℕ}
    {P : Bits → Bits → Bits → Bool} {Q : ℕ → ℕ → Bool}
    (hx : bitDecode X = some xs) (hs : bitDecode S = some s)
    (h : ∀ x y a b, decodeNat x = a → decodeNat y = b → P C x y = Q a b) :
    all2 P C X (afterFrame X ++ delimit S) = (decide (xs.length = (xs.tail ++ [s]).length) &&
      (xs.zip (xs.tail ++ [s])).all fun p => Q p.1 p.2) := by
  refine all2_decode hx ?_ fun x y a b ha hb => h x y a b (Option.some.inj ha) (Option.some.inj hb)
  rw [decode_list_nat] at hx ⊢
  obtain ⟨blocks, hb, rfl⟩ := Option.map_eq_some_iff.mp hx
  rw [blocks_decode_sound hb]
  have shift : afterFrame (blocks.map delimit).flatten ++ delimit S =
      ((blocks.tail ++ [S]).map delimit).flatten := by cases blocks <;> simp
  rw [shift, undelimitBlocks_flatten_delimit]
  simp [Option.some.inj hs]

private def covers (N L V : Bits) : Bool :=
  frameCountEq N L && frameCountEq N V &&
    all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] L (afterFrame L ++ delimit N) &&
    allF (fun t a => anyF (fun x y => decide (decodeNat x = decodeNat y)) a t) V L

private theorem covers_iff {N L V : Bits} {n : ℕ} {l vs : List ℕ}
    (hn : bitDecode N = some n) (hl : bitDecode L = some l) (hv : bitDecode V = some vs) :
    covers N L V = true ↔ l.length = n ∧ vs.length = n ∧ ascending id l n = true ∧ l ⊆ vs := by
  have hsub : ∀ a : Bits, anyF (fun x y => decide (decodeNat x = decodeNat y)) a V =
      decide (decodeNat a ∈ vs) := by
    intro a
    rw [anyF_decode (Q := fun b => decide (decodeNat a = b)) hv]
    · rw [Bool.eq_iff_iff]
      simp [List.any_eq_true]
    · intro b i hi
      rw [Option.some.inj hi]
  unfold covers
  rw [frameCountEq_decode hl, frameCountEq_decode hv, Option.some.inj hn,
    all2Next (Q := fun a b => decide (a < b)) hl hn (fun _ _ _ _ ha hb => by rw [ha, hb]),
    allF_decode (Q := fun a => decide (a ∈ vs)) hl
      (fun a _ ha => by rw [hsub a, Option.some.inj ha])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ascending, id_eq,
    List.subset_def, and_assoc]

private theorem perm_of_covers {N L V : Bits} {n : ℕ} {l vs : List ℕ}
    (hn : bitDecode N = some n) (hl : bitDecode L = some l) (hv : bitDecode V = some vs)
    (hc : covers N L V = true) : vs.Perm (List.range n) := by
  obtain ⟨h₁, h₂, ha, hs⟩ := (covers_iff hn hl hv).1 hc
  obtain ⟨-, hp, hb⟩ := ascending_iff.1 ha
  rw [List.map_id] at hp
  have hd : l.Nodup := hp.imp ne_of_lt
  exact ((List.subperm_of_subset hd hs).perm_of_length_le (by omega)).symm.trans
    ((List.subperm_of_subset hd fun a ha => List.mem_range.2 (hb a ha)).perm_of_length_le
      (by simp [h₁]))

private def tour (E V : Bits) : Bool :=
  all2 adjacent E V (afterFrame V ++ delimit (frameAt [] V))

private theorem tour_iff {n : ℕ} {E V : Bits} {es : Edges} {vs : List (Fin n)}
    (he : bitDecode E = some es) (hv : bitDecode V = some (vs.map Fin.val)) (hne : vs ≠ []) :
    tour E V = true ↔ (vs ++ [vs.head hne]).IsChain (Graph (n, es)).Adj := by
  obtain _ | ⟨v, vs⟩ := vs
  · contradiction
  have hfirst : bitDecode (α := ℕ) (frameAt [] V) = some v.val :=
    frameAt_decode hv (j := []) (by change 0 < _; simp)
  unfold tour
  rw [all2Next (Q := linked es) hv hfirst (fun _ _ _ _ ha hb => adjacent_eq he ha hb)]
  have h := List.isChain_cons_append_singleton_iff_forall₂
    (R := fun x y => linked es x y = true) (a := v.val) (l := vs.map Fin.val) (b := v.val)
  rw [List.forall₂_iff_zip] at h
  have hh : ((v :: vs ++ [v]).map Fin.val).IsChain (fun x y => linked es x y = true) ↔
      (v :: vs ++ [v]).IsChain (Graph (n, es)).Adj := by
    rw [List.isChain_map]
    simp only [linked_iff]
  rw [List.map_append, List.map_cons, List.map_singleton, h] at hh
  simpa only [List.map_cons, List.tail_cons, List.head_cons, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Prod.forall] using hh

/-! ### Correctness of the verifier -/

private def fields (N E L V : Bits) : Bool :=
  decide (decodeNat (bitEncode (2 : ℕ)) < decodeNat N) &&
    GraphColoring.Verification.gcCheck (gcInst N E) E && covers N L V && tour E V && noClaw E V

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := HamiltonianCycleUndirectedInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    fields (firstFrame q.1) (afterFrame q.1) (firstFrame q.2) (afterFrame q.2)

private theorem verify_iff {x w : Bits} {n : ℕ} {es : Edges} {l vs : List ℕ}
    (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some (l, vs)) :
    verify (x, w) = true ↔ 3 ≤ n ∧ GraphColoring.WellFormed (n, es, n) ∧
      covers (firstFrame x) (firstFrame w) (afterFrame w) = true ∧
      tour (afterFrame x) (afterFrame w) = true ∧ noClaw (afterFrame x) (afterFrame w) = true := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have htwo : decodeNat (bitEncode (2 : ℕ)) = 2 := rfl
  have hself : GraphColoring.Verification.gcCheck (gcInst (firstFrame x) (afterFrame x))
      (afterFrame x) = GraphColoring.Verification.ok n n es es := by
    simp only [GraphColoring.Verification.gcCheck, gcInst, List.append_assoc,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields, htwo, Option.some.inj hn,
    hself, Bool.and_eq_true, decide_eq_true_eq, selfColor_iff, and_assoc]
  rfl

private theorem check_sound {x w : Bits} {n : ℕ} {es : Edges} {l vs : List ℕ}
    (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some (l, vs))
    (h : verify (x, w) = true) :
    WellFormed (n, es) ∧ HamiltonianCycleUndirectedFeasible (n, es) := by
  obtain ⟨hn, hgc, hc, ht, hcl⟩ := (verify_iff hx hw).1 h
  obtain ⟨hN, he⟩ := decode_pair_fields hx
  obtain ⟨hl, hv⟩ := decode_pair_fields hw
  have hp := perm_of_covers hN hl hv hc
  let vs' : List (Fin n) := vs.attach.map fun a => ⟨a.val, List.mem_range.1 (hp.mem_iff.1 a.2)⟩
  have hmap : vs'.map Fin.val = vs := by simp [vs', Function.comp_def]
  have hv' : bitDecode (afterFrame w) = some (vs'.map Fin.val) := by rwa [hmap]
  have hall : ∀ i : Fin n, i ∈ vs' := fun i => by
    rw [← List.mem_map_of_injective Fin.val_injective, hmap, hp.mem_iff]
    exact List.mem_range.2 i.isLt
  have hlen : vs'.length = n := by simpa [vs'] using hp.length_eq
  have hne : vs' ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨⟨⟨by change 0 < n; omega, hgc⟩, (noClaw_iff he hv' hall).1 hcl⟩, hn, ?_⟩
  have chain := (tour_iff he hv' hne).1 ht
  let p := SimpleGraph.Walk.ofSupport vs' hne chain.left_of_append
  have hham : p.IsHamiltonian := by
    intro i
    rw [show p.support = vs' from SimpleGraph.Walk.support_ofSupport ..,
      ← List.count_map_of_injective vs' Fin.val Fin.val_injective i, hmap, hp.count_eq,
      List.count_range, ite_eq_left i.isLt]
  apply hham.isHamiltonian_of_adj
  · exact (chain.rel_getLast_head_of_append hne (List.cons_ne_nil _ _)).symm
  · rw [hham.length_eq, Fintype.card_fin]
    omega

-- Every vertex is an endpoint. This bound is in terms of the actual edge list, not the
-- binary vertex count.
public theorem vertices_le {n : ℕ} {es : Edges} (hn : 3 ≤ n)
    (hg : (Graph (n, es)).IsHamiltonian) : n ≤ 2 * es.length := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  let ends := es.flatMap fun e => [e.1, e.2]
  have hs : List.range n ⊆ ends := by
    intro i hi
    let v : Fin n := ⟨i, List.mem_range.1 hi⟩
    obtain ⟨u, hu⟩ := hg.connected.preconnected.exists_adj_of_nontrivial v
    change v ≠ u ∧ ((i, u.val) ∈ es ∨ (u.val, i) ∈ es) at hu
    rcases hu.2 with h | h
    · exact List.mem_flatMap.2 ⟨_, h, by simp⟩
    · exact List.mem_flatMap.2 ⟨_, h, by simp⟩
  simpa [ends, List.length_flatMap, Nat.mul_comm] using
    (List.subperm_of_subset List.nodup_range hs).length_le

private theorem check_complete {x : Bits} {n : ℕ} {es : Edges}
    (hx : bitDecode x = some (n, es)) (hw : WellFormed (n, es))
    (hf : HamiltonianCycleUndirectedFeasible (n, es)) :
    ∃ w : Bits, w.length ≤ 31 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨hn, hg⟩ := hf
  change 3 ≤ n at hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨a, b, p, hab, hp, -⟩ := SimpleGraph.isHamiltonian_iff_exists_adj_and_isHamiltonian.1 hg
  let vs := p.support.map Fin.val
  have hlen : vs.length = n := by simp [vs, hp.length_support]
  have hb : ∀ i ∈ vs, i < n := by
    intro i hi
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hi
    exact v.isLt
  let w := bitEncode (List.range n, vs)
  have hw' : bitDecode w = some (List.range n, vs) := bitDecode_bitEncode _
  refine ⟨w, ?_, (verify_iff hx hw').2 ⟨hn, hw.1.2, ?_⟩⟩
  · have he := Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
    have hbound := vertices_le hn hg
    have h₁ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
      (List.range n) n (by simp) (fun _ h => List.mem_range.1 h)
    have h₂ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le vs n hlen.le hb
    change (delimit (bitEncode (List.range n)) ++ bitEncode vs).length ≤ _
    rw [List.length_append, length_delimit]
    have : n ≤ 2 * x.length := by omega
    nlinarith
  · obtain ⟨hN, he⟩ := decode_pair_fields hx
    obtain ⟨hl, hv⟩ := decode_pair_fields hw'
    refine ⟨(covers_iff hN hl hv).2 ⟨List.length_range, hlen, ?_, ?_⟩,
      (tour_iff he hv p.support_ne_nil).2 ?_, (noClaw_iff he hv hp.mem_support).2 hw.2⟩
    · refine ascending_iff.2 ⟨List.ne_nil_of_length_pos (by simp; omega), ?_, ?_⟩
      · simpa using (List.pairwise_lt_range (n := n))
      · exact fun _ h => List.mem_range.1 h
    · intro i hi
      exact List.mem_map.2 ⟨⟨i, List.mem_range.1 hi⟩, hp.mem_support _, rfl⟩
    · refine List.isChain_append.2 ⟨p.isChain_adj_support, .singleton _, ?_⟩
      simp [List.getLast?_eq_some_getLast p.support_ne_nil, hab.symm]

/-! ### Polynomial time on bit strings -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

public theorem polyAdjacent {E u v : Bits → Bits} (he : IsPolyTime E) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => adjacent (E s) (u s) (v s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hm : IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  exact combine Bool.and (polyNotB (polyNatEq hu hv))
    (combine Bool.or (polyAnyF hm (polyPack hu hv) he) (polyAnyF hm (polyPack hv hu) he))

private theorem polySeek {P : Bits → Bool}
    (hp : ∀ {s : Bits → Bits}, IsPolyTime s → IsPolyTime fun x => P (s x))
    {s : Bits → Bits} (hs : IsPolyTime s) : IsPolyTime fun x => seek P (s x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact polyAnyF (P := fun t v => P (delimit (firstFrame t) ++ (delimit v ++ afterFrame t)))
    (hp (polyPack (f.comp f) (polyPack a (f.comp a)))) hs (hs.comp f)

private theorem polyTopClaw {s : Bits → Bits} (hs : IsPolyTime s) :
    IsPolyTime fun x => topClaw (s x) := by
  have ht := hs.comp polyAfterFrame
  have hu := ht.comp polyAfterFrame
  have hv := hu.comp polyAfterFrame
  have hw := hv.comp polyAfterFrame
  have he := hw.comp polyAfterFrame
  have hc := hw.comp polyFirstFrame
  have ha := hv.comp polyFirstFrame
  have hb := hu.comp polyFirstFrame
  have hd := ht.comp polyFirstFrame
  have h₁ := combine Bool.and (polyNotB (polyNatEq ha hb)) (polyNotB (polyNatEq ha hd))
  have h₂ := combine Bool.and h₁ (polyNotB (polyNatEq hb hd))
  have h₃ := combine Bool.and h₂ (polyAdjacent he hc ha)
  have h₄ := combine Bool.and h₃ (polyAdjacent he hc hb)
  have h₅ := combine Bool.and h₄ (polyAdjacent he hc hd)
  have h₆ := combine Bool.and h₅ (polyNotB (polyAdjacent he ha hb))
  have h₇ := combine Bool.and h₆ (polyNotB (polyAdjacent he ha hd))
  exact combine Bool.and h₇ (polyNotB (polyAdjacent he hb hd))

private theorem polyCovers {N L V : Bits → Bits} (hn : IsPolyTime N) (hl : IsPolyTime L)
    (hv : IsPolyTime V) : IsPolyTime fun s => covers (N s) (L s) (V s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hlen := combine Bool.and (polyFrameCountEq hn hl) (polyFrameCountEq hn hv)
  have hlt := polyAll2 (P := fun _ x y => decide (decodeNat x < decodeNat y))
    (polyNatLt (a.comp f) (a.comp a)) (polyConst []) hl
    (polyAppend (hl.comp a) (hn.comp polyDelimit))
  have hmem := polyAnyF (P := fun x y => decide (decodeNat x = decodeNat y)) (polyNatEq f a) a f
  exact combine Bool.and (combine Bool.and hlen hlt)
    (polyAllF (P := fun t v => anyF (fun x y => decide (decodeNat x = decodeNat y)) v t)
      hmem hv hl)

private theorem polyFields {N E L V : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hl : IsPolyTime L) (hv : IsPolyTime V) :
    IsPolyTime fun s => fields (N s) (E s) (L s) (V s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hgc : IsPolyTime fun s => GraphColoring.Verification.gcCheck (gcInst (N s) (E s)) (E s) :=
    (polyPair (polyAppend (polyAppend (hn.comp polyDelimit) (he.comp polyDelimit)) hn) he).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have ht := polyAll2 (P := adjacent) (polyAdjacent f (a.comp f) (a.comp a)) he hv
    (polyAppend (hv.comp a) ((polyFrameAt (polyConst []) hv).comp polyDelimit))
  have hc : IsPolyTime fun s => noClaw (E s) (V s) :=
    polyNotB (polySeek (polySeek (polySeek (polySeek polyTopClaw))) (polyPack hv he))
  have hm := combine Bool.and (polyNatLt (polyConst (bitEncode (2 : ℕ))) hn) hgc
  exact combine Bool.and (combine Bool.and (combine Bool.and hm (polyCovers hn hl hv)) ht) hc

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hlist := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable HamiltonianCycleUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hc : PolyDecodable Certificate := polyDecodable_prod hlist hlist
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyFields (hx.comp polyFirstFrame) (hx.comp polyAfterFrame)
      (hw.comp polyFirstFrame) (hw.comp polyAfterFrame))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hpair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **HAMILTONIAN CIRCUIT for claw-free graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitClawFree_mem_NP :
    hamiltonianCircuitClawFreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 31 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none => simp [hamiltonianCircuitClawFreeDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [hamiltonianCircuitClawFreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hbound, hcheck⟩ := check_complete hx hw hf
      exact ⟨w, by simpa using hbound, hcheck⟩
    · rintro ⟨w, -, hcheck⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hcheck
      | some c => exact check_sound hx hw hcheck

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitClawFree
