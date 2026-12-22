/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RainbowConnectionTwoDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# RAINBOW CONNECTION NUMBER AT MOST 2 belongs to NP

A certificate lists the vertices in increasing order and the red edges. An edge not listed as
red is blue. To validate the edge list, the verifier reuses GRAPH COLORING with each vertex as
its own color. It checks that the vertex enumeration is nonempty, has the right length and
increases strictly up to the vertex count. For each pair of distinct nonadjacent vertices it
looks for a common neighbor with two different incident colors. With only two colors, these
checks suffice and imply connectivity. Only the certificate, not the binary vertex count,
drives the vertex loops. Connectivity bounds the number of vertices by twice the number of
edges plus one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RainbowConnectionTwo

open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise gcInst natLtRaw)
open GraphColoring.Verification (ok gcCheck)

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- With two colors, only the empty path, an edge, or two differently colored edges can
witness rainbow connectivity. -/
private theorem rainbow_iff {n : ℕ} {G : SimpleGraph (Fin n)} (c : G.EdgeLabeling (Fin 2)) :
    IsRainbowConnected c ↔ ∀ u v, u = v ∨ G.Adj u v ∨
      ∃ z, ∃ h : G.Adj u z, ∃ k : G.Adj z v, c.get u z h ≠ c.get z v k := by
  constructor
  · intro hc u v
    obtain ⟨p, -, hd⟩ := hc u v
    have hl := hd.length_le_card
    rw [List.length_map, SimpleGraph.Walk.length_darts, Fintype.card_fin] at hl
    cases p with
    | nil => exact Or.inl rfl
    | cons h p =>
      cases p with
      | nil => exact Or.inr (Or.inl h)
      | cons k p =>
        cases p with
        | nil =>
          refine Or.inr (Or.inr ⟨_, h, k, ?_⟩)
          change [c.get _ _ h, c.get _ _ k].Nodup at hd
          simpa using hd
        | cons _ _ => simp at hl
  · intro hc u v
    by_cases he : u = v
    · subst v
      exact ⟨.nil, .nil, by simp⟩
    rcases (hc u v).resolve_left he with h | ⟨z, h, k, hne⟩
    · exact ⟨.cons h .nil, .mk' (by simp [h.ne]), by simp⟩
    · refine ⟨.cons h (.cons k .nil), .mk' (by simp [he, h.ne, k.ne]), ?_⟩
      change [c.get _ _ h, c.get _ _ k].Nodup
      simpa using hne

private abbrev Edges := List (ℕ × ℕ)
private abbrev Certificate := List ℕ × Edges

/-- Undirected membership, for the graph and for the red color class. -/
private def hasEdge (E : Edges) (a b : ℕ) : Bool := E.contains (a, b) || E.contains (b, a)

private theorem hasEdge_iff {E : Edges} {a b : ℕ} :
    hasEdge E a b = true ↔ (a, b) ∈ E ∨ (b, a) ∈ E := by
  simp [hasEdge]

private def paths (E R : Edges) (U : List ℕ) : Bool :=
  U.all fun a => U.all fun b => decide (a = b) || hasEdge E a b ||
    U.any fun z => hasEdge E a z && hasEdge E z b && (hasEdge R a z ^^ hasEdge R z b)

private def check (i : RainbowConnectionTwoInstance) (w : Certificate) : Bool :=
  ok i.1 i.1 i.2 i.2 && decide (w.1.length = i.1) && ascending id w.1 i.1 &&
    paths i.2 w.2 w.1

open GraphColoring.Verification in
/-- The edge list itself gives the endpoint colors of the identity vertex coloring. -/
private theorem identity_ok {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, n)) :
    ok n n E E = true := by
  have hrec : recs E E = E.map (fun e => (e.1, e.2, e.1, e.2)) := by
    simpa using recs_map E id
  simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, hrec,
    List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em _⟩, fun e he => ?_⟩, ?_⟩
  · obtain ⟨ha, hb, hn, -⟩ := hw.2 e he
    exact ⟨ha, hb, ha, hb, hn, hn⟩
  · refine hw.1.imp_of_mem fun {e f} he hf hne => ?_
    rw [pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), ?_, id, id, id, id⟩
    rintro ⟨h₁, h₂⟩
    exact (hw.2 e he).2.2.2 (show (e.2, e.1) ∈ E from (Prod.ext h₂ h₁ :
      (e.2, e.1) = f).symm ▸ hf)

private def coloring (i : RainbowConnectionTwoInstance) (R : Edges) :
    (Graph i).EdgeLabeling (Fin 2) :=
  SimpleGraph.EdgeLabeling.mk (fun u v _ => if hasEdge R u v then 1 else 0)
    (fun _ _ _ => by unfold hasEdge; rw [Bool.or_comm])

private theorem xor_iff (a b : Bool) :
    (a ^^ b) = true ↔ (if a then 1 else 0 : Fin 2) ≠ (if b then 1 else 0 : Fin 2) := by
  cases a <;> cases b <;> decide

private theorem paths_iff {n : ℕ} {E R : Edges} {U : List ℕ}
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (hU : ∀ a, a ∈ U ↔ a < n) :
    paths E R U = true ↔ IsRainbowConnected (coloring (n, E) R) := by
  have hadj (a b : Fin n) : hasEdge E a b = true ↔ (Graph (n, E)).Adj a b := by
    rw [hasEdge_iff]
    change _ ↔ a ≠ b ∧ _
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    rintro rfl
    exact hne _ (h.elim id id) rfl
  simp only [paths, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, xor_iff, hU, rainbow_iff]
  constructor
  · intro hp a b
    rcases hp a a.isLt b b.isLt with (h | h) | ⟨z, hz, ⟨h, k⟩, hd⟩
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl ((hadj a b).mp h))
    · exact Or.inr (Or.inr ⟨⟨z, hz⟩, (hadj _ _).mp h, (hadj _ _).mp k, hd⟩)
  · intro hc a ha b hb
    rcases hc ⟨a, ha⟩ ⟨b, hb⟩ with h | h | ⟨z, h, k, hd⟩
    · exact Or.inl (Or.inl (congrArg Fin.val h))
    · exact Or.inl (Or.inr ((hadj _ _).mpr h))
    · exact Or.inr ⟨z, z.isLt, ⟨(hadj _ _).mpr h, (hadj _ _).mpr k⟩, hd⟩

private theorem check_sound {i : RainbowConnectionTwoInstance} {w : Certificate}
    (h : check i w = true) : WellFormed i ∧ RainbowConnectionTwoFeasible i := by
  obtain ⟨n, E⟩ := i
  obtain ⟨U, R⟩ := w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, ascending_iff, List.map_id] at h
  obtain ⟨⟨⟨hg, hl⟩, hne, hu, hb⟩, hp⟩ := h
  have hw := (GraphColoring.Verification.sound hg).1
  have hU (a : ℕ) : a ∈ U ↔ a < n := ⟨hb a, mem_of_pairwise hu hb hl⟩
  have hc := (paths_iff (fun e h => (hw.2 e h).2.2.1) hU).mp hp
  have hn := List.length_pos_iff.mpr hne
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (hl ▸ hn)
  refine ⟨⟨hw, ⟨?_⟩⟩, _, hc⟩
  intro u v
  obtain ⟨p, -⟩ := hc u v
  exact ⟨p⟩

/-- Every labeling is represented by a sublist of the input, regardless of edge orientation. -/
private theorem exists_red {n : ℕ} {E : Edges} (c : (Graph (n, E)).EdgeLabeling (Fin 2)) :
    ∃ R : Edges, R.Sublist E ∧ coloring (n, E) R = c := by
  classical
  let red (e : ℕ × ℕ) := decide (∃ u v : Fin n, (u.val, v.val) = e ∧
    ∃ h : (Graph (n, E)).Adj u v, c.get u v h = 1)
  refine ⟨E.filter red, List.filter_sublist, SimpleGraph.EdgeLabeling.ext_get ?_⟩
  intro u v h
  have hr (a b : Fin n) (hab : (Graph (n, E)).Adj a b) :
      (a.val, b.val) ∈ E.filter red ↔ (a.val, b.val) ∈ E ∧ c.get a b hab = 1 := by
    simp only [List.mem_filter, red, decide_eq_true_eq, Prod.mk.injEq, ← Fin.ext_iff]
    constructor
    · rintro ⟨he, _, _, ⟨rfl, rfl⟩, _, hc⟩
      exact ⟨he, hc⟩
    · rintro ⟨he, hc⟩
      exact ⟨he, a, b, ⟨rfl, rfl⟩, hab, hc⟩
  have hh : hasEdge (E.filter red) u v = true ↔ c.get u v h = 1 := by
    rw [hasEdge_iff, hr u v h, hr v u h.symm, SimpleGraph.EdgeLabeling.get_comm u v h.symm,
      ← or_and_right]
    exact and_iff_right h.2
  change (if hasEdge (E.filter red) u v then 1 else 0 : Fin 2) = c.get u v h
  split
  · exact (hh.mp ‹_›).symm
  · have : c.get u v h ≠ 1 := mt hh.mpr ‹_›
    omega

/-- A walk to a fixed vertex starts with a listed edge unless it is empty. -/
private theorem vertices_le {n : ℕ} {E : Edges} (hc : (Graph (n, E)).Connected) :
    n ≤ 2 * E.length + 1 := by
  obtain ⟨r⟩ := hc.nonempty
  have hsub : List.range n ⊆ r.val :: (E.map Prod.fst ++ E.map Prod.snd) := by
    intro a ha
    let u : Fin n := ⟨a, List.mem_range.mp ha⟩
    have aux (v : Fin n) (p : (Graph (n, E)).Walk u v) :
        a ∈ v.val :: (E.map Prod.fst ++ E.map Prod.snd) := by
      cases p with
      | nil => exact List.mem_cons_self
      | cons h _ =>
        apply List.mem_cons_of_mem
        apply List.mem_append.mpr
        rcases h.2 with he | he
        · exact Or.inl (List.mem_map.mpr ⟨_, he, rfl⟩)
        · exact Or.inr (List.mem_map.mpr ⟨_, he, rfl⟩)
    exact aux r (hc u r).some
  simpa [two_mul] using (List.subperm_of_subset List.nodup_range hsub).length_le

private theorem check_complete {x : List Bool} {n : ℕ} {E : Edges}
    (hx : bitDecode x = some (n, E)) (hw : WellFormed (n, E))
    (hf : RainbowConnectionTwoFeasible (n, E)) :
    ∃ w : Certificate, check (n, E) w = true ∧ (bitEncode w).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨⟨hE, he⟩, hc⟩ := hw
  obtain ⟨c, hcol⟩ := hf
  obtain ⟨R, hR, rfl⟩ := exists_red c
  refine ⟨(List.range n, R), ?_, ?_⟩
  · have hn : 0 < n := Fin.pos_iff_nonempty.mpr hc.nonempty
    have hp := (paths_iff (fun e h => (he e h).2.2.1) (fun _ => List.mem_range)).mpr hcol
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, ascending_iff, List.map_id]
    exact ⟨⟨⟨identity_ok ⟨hE, he⟩, List.length_range⟩,
      List.length_pos_iff.mp (by simpa using hn), List.pairwise_lt_range,
      fun _ h => List.mem_range.mp h⟩, hp⟩
  · have hlen := decoded_snd_list_length_le hx
    have hn := vertices_le hc
    have hl := hR.length_le
    have hu := bounded_nat_list_encode_length_le (List.range n) n (by simp)
      (fun _ h => List.mem_range.mp h)
    have hr := GraphColoring.Verification.witness_length_le R n fun e h =>
      ⟨(he e (hR.subset h)).1, (he e (hR.subset h)).2.1⟩
    change (delimit (bitEncode (List.range n)) ++ bitEncode R).length ≤ _
    rw [List.length_append, length_delimit]
    have hu' : n * (2 * n + 1) ≤ (2 * x.length + 1) * (2 * (2 * x.length + 1) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hr' : R.length * (6 * n + 3) ≤ x.length * (6 * (2 * x.length + 1) + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith

/-! ### Raw checks over framed lists -/

-- Match an undirected edge in one pass over the list, in either orientation.
private def matchesEdge (p e : List Bool) : Bool :=
  let a := decodeNat (firstFrame p)
  let b := decodeNat (afterFrame p)
  let u := decodeNat (firstFrame e)
  let v := decodeNat (afterFrame e)
  decide (a = u) && decide (b = v) || decide (b = u) && decide (a = v)

private def edgeRaw (E a b : List Bool) : Bool := anyF matchesEdge (delimit a ++ b) E

-- A potential middle vertex `z`; the context packs `(a, b, E, R)`.
private def bridgeRaw (ctx z : List Bool) : Bool :=
  let a := firstFrame ctx
  let b := firstFrame (afterFrame ctx)
  let E := firstFrame (afterFrame (afterFrame ctx))
  let R := afterFrame (afterFrame (afterFrame ctx))
  edgeRaw E a z && edgeRaw E z b && (edgeRaw R a z ^^ edgeRaw R z b)

-- Check the pair `a, b`; the context packs `(a, U, E, R)`.
private def pairRaw (ctx b : List Bool) : Bool :=
  let a := firstFrame ctx
  let U := firstFrame (afterFrame ctx)
  let ER := afterFrame (afterFrame ctx)
  decide (decodeNat a = decodeNat b) || edgeRaw (firstFrame ER) a b ||
    anyF bridgeRaw (delimit a ++ (delimit b ++ ER)) U

-- Check every pair starting at `a`; the context packs `(U, E, R)`.
private def rowRaw (ctx a : List Bool) : Bool :=
  allF pairRaw (delimit a ++ ctx) (firstFrame ctx)

private def checkRaw (x w : List Bool) : Bool :=
  let U := firstFrame w
  let E := afterFrame x
  let N := firstFrame x
  gcCheck (gcInst N E) E && frameCountEq N U &&
    all2 natLtRaw [] U (afterFrame U ++ delimit N) &&
    allF rowRaw (delimit U ++ (delimit E ++ afterFrame w)) U

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := RainbowConnectionTwoInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem edgeRaw_eq {er : List Bool} {E : Edges} (hE : bitDecode er = some E)
    (a b : List Bool) : edgeRaw er a b = hasEdge E (decodeNat a) (decodeNat b) := by
  let test (e : ℕ × ℕ) := decide ((decodeNat a, decodeNat b) = e) ||
    decide ((decodeNat b, decodeNat a) = e)
  have htest : edgeRaw er a b = E.any test := by
    refine anyF_decode hE fun q e hq => ?_
    obtain ⟨u, v⟩ := e
    obtain ⟨hu, hv⟩ := decode_pair_fields hq
    simp only [matchesEdge, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu,
      Option.some.inj hv, test, Prod.mk.injEq, Bool.decide_and]
  rw [htest, Bool.eq_iff_iff, hasEdge_iff]
  simp only [List.any_eq_true, test, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, rfl | rfl⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩

/-- Compare consecutive frames and the final sentinel by their decoded values. -/
private theorem increasing_eq {ur N : List Bool} {U : List ℕ} (hU : bitDecode ur = some U) :
    all2 natLtRaw [] ur (afterFrame ur ++ delimit N) = ascending id U (decodeNat N) := by
  rw [decode_list_nat] at hU
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hU
  rw [blocks_decode_sound hb]
  have htail : afterFrame (bs.map delimit).flatten ++ delimit N =
      ((bs.tail ++ [N]).map delimit).flatten := by
    cases bs <;> simp [afterFrame_delimit]
  rw [htail, all2_frames]
  change ascending decodeNat bs N = _
  rw [Bool.eq_iff_iff, ascending_iff, ascending_iff]
  simp

/-- Reuse the edge payload as its own list of endpoint colors, without normalizing it. -/
private theorem identity_raw {N er : List Bool} {E : Edges} (hE : bitDecode er = some E) :
    gcCheck (gcInst N er) er = ok (decodeNat N) (decodeNat N) E E := by
  simp only [gcCheck, gcInst, List.append_assoc,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, GraphColoring.Verification.Top.decode_nat, hE, Option.map_some]

/-- The nested loops on the original encodings check the decoded graph, including when the
same vertex has different bit representations in different fields. -/
private theorem verify_eq {x w : List Bool} {n : ℕ} {E R : Edges} {U : List ℕ}
    (hx : bitDecode x = some (n, E)) (hw : bitDecode w = some (U, R)) :
    verify (x, w) = check (n, E) (U, R) := by
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  obtain ⟨hU, hR⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, check,
    identity_raw hE, frameCountEq_decode hU, increasing_eq hU, Option.some.inj hN, paths]
  congr 1
  rw [allF_decode hU]
  intro a u ha
  simp only [rowRaw, firstFrame_delimit]
  rw [allF_decode hU]
  intro b v hb
  simp only [pairRaw, firstFrame_delimit, afterFrame_delimit, edgeRaw_eq hE,
    Option.some.inj ha, Option.some.inj hb]
  congr 1
  rw [anyF_decode hU]
  intro z t hz
  simp only [bridgeRaw, firstFrame_delimit, afterFrame_delimit, edgeRaw_eq hE, edgeRaw_eq hR,
    Option.some.inj ha, Option.some.inj hb, Option.some.inj hz]

private theorem polyEdgeRaw {E a b : List Bool → List Bool} (hE : IsPolyTime E)
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s => edgeRaw (E s) (a s) (b s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hm : IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (F.comp F) (A.comp F)) (polyNatEq (F.comp A) (A.comp A)))
      (combine Bool.and (polyNatEq (F.comp A) (A.comp F)) (polyNatEq (F.comp F) (A.comp A)))
  exact polyAnyF hm (polyPack ha hb) hE

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have ha := F.comp F
  have hb := (F.comp A).comp F
  have hER := (F.comp A).comp A
  have hE := hER.comp F
  have hR := hER.comp A
  have bridge : IsPolyTime fun s => bridgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyEdgeRaw hE ha A) (polyEdgeRaw hE A hb))
      (combine Bool.xor (polyEdgeRaw hR ha A) (polyEdgeRaw hR A hb))
  have pair : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNatEq ha A) (polyEdgeRaw hE ha A))
      (polyAnyF bridge (polyPack ha (polyPack A hER)) hb)
  have row : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    polyAllF pair (polyPack A F) (F.comp F)
  have hU := hW.comp F
  have hN := hX.comp F
  have hEdges := hX.comp A
  have hInst := StreamScan.polyAppend (StreamScan.polyAppend
    (hN.comp StreamScan.polyDelimit) (hEdges.comp StreamScan.polyDelimit)) hN
  have hg := (StreamScan.polyPair hInst hEdges).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hlt : IsPolyTime fun s => natLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatLt (A.comp F) (A.comp A)
  have hinc := polyAll2 hlt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])
    hU (StreamScan.polyAppend (hU.comp A) (hN.comp StreamScan.polyDelimit))
  exact combine Bool.and (combine Bool.and (combine Bool.and hg (polyFrameCountEq hN hU)) hinc)
    (polyAllF row (polyPack hU (polyPack hEdges (hW.comp A))) hU)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hEdges : PolyDecodable Edges :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi := polyDecodable_prod polyDecodable_nat hEdges
  have hw := polyDecodable_prod (polyDecodable_list polyDecodable_nat) hEdges
  have h := combine Bool.and (combine Bool.and (hi _ hX) (hw _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **RAINBOW CONNECTION NUMBER AT MOST 2 belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem rainbowConnectionTwo_mem_NP :
    rainbowConnectionTwoDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := RainbowConnectionTwoInstance) x with
  | none => simp [rainbowConnectionTwoDec, hx, verify]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [rainbowConnectionTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨⟨U, R⟩, h, hl⟩ := check_complete hx hw hf
      refine ⟨bitEncode (U, R), by simpa using hl, ?_⟩
      rwa [verify_eq hx (bitDecode_bitEncode _)]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨U, R⟩ := c
        rw [verify_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.RainbowConnectionTwo
