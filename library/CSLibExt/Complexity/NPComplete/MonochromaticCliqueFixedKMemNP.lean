/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonochromaticCliqueFixedKDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MONOCHROMATIC K_k belongs to NP

The certificate lists red edges. We intersect its graph with the input graph and take the
remaining input edges as blue. A witness can keep just the frames of the red edges in the
original input, even when the binary encodings of the endpoints are not canonical.

The number of vertices is in binary, so we search only the endpoints of listed edges. Every
vertex of a clique of size at least two occurs there. Each of the fixed number of nested loops
tries both ends of every edge, checking adjacency to all previously chosen vertices in one
color. The GRAPH COLORING verifier checks well-formedness using the identity vertex coloring.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonochromaticCliqueFixedK

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MonochromaticTriangle (MonochromaticTriangleInstance Graph WellFormed)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

/-! ### The two color classes -/

private def colorClass {n : ℕ} (red : Bool) (G R : SimpleGraph (Fin n)) :=
  if red then G ⊓ R else G \ R

-- The context `c` holds the input edge list and the proposed red list.
private def sameEdge (p e : Bits) : Bool :=
  (decide (decodeNat (firstFrame p) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame e))) ||
  (decide (decodeNat (firstFrame p) = decodeNat (afterFrame e)) &&
    decide (decodeNat (afterFrame p) = decodeNat (firstFrame e)))

private def adjacent (E u v : Bits) : Bool :=
  !decide (decodeNat u = decodeNat v) && anyF sameEdge (delimit u ++ v) E

private def colorAdj (red : Bool) (c u v : Bits) : Bool :=
  adjacent (firstFrame c) u v && (adjacent (afterFrame c) u v == red)

private theorem adjacent_iff {n : ℕ} {E u v : Bits} {es : Edges} {a b : Fin n}
    (hE : bitDecode E = some es) (hu : decodeNat u = a.val) (hv : decodeNat v = b.val) :
    adjacent E u v = true ↔ (edgeGraph n es).Adj a b := by
  have h : anyF sameEdge (delimit u ++ v) E =
      es.any fun e => decide ((a.val, b.val) = e) || decide ((b.val, a.val) = e) := by
    refine anyF_decode hE fun e p he => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields he
    simp only [sameEdge, firstFrame_delimit, afterFrame_delimit, hu, hv, Option.some.inj h₁,
      Option.some.inj h₂, Prod.ext_iff, Bool.decide_and]
    rw [Bool.and_comm (decide (a.val = p.2))]
  simp only [adjacent, h, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hu, hv,
    List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, edgeGraph, SimpleGraph.fromRel_adj,
    Fin.val_inj]
  constructor
  · rintro ⟨hne, e, he, rfl | rfl⟩
    · exact ⟨hne, Or.inl he⟩
    · exact ⟨hne, Or.inr he⟩
  · rintro ⟨hne, he | he⟩
    · exact ⟨hne, _, he, Or.inl rfl⟩
    · exact ⟨hne, _, he, Or.inr rfl⟩

private theorem colorAdj_iff {n : ℕ} {E R u v : Bits} {es rs : Edges} {a b : Fin n}
    (red : Bool) (hE : bitDecode E = some es) (hR : bitDecode R = some rs)
    (hu : decodeNat u = a.val) (hv : decodeNat v = b.val) :
    colorAdj red (delimit E ++ R) u v = true ↔
      (colorClass red (edgeGraph n es) (edgeGraph n rs)).Adj a b := by
  cases red <;> simp [colorAdj, colorClass, ← Bool.not_eq_true, adjacent_iff hE hu hv,
    adjacent_iff hR hu hv]

/-! ### Searching over endpoints -/

private def Supported {n : ℕ} (es : Edges) (u : Fin n) : Prop :=
  ∃ e ∈ es, e.1 = u.val ∨ e.2 = u.val

private def tryEnds (f : Bits → Bits → Bool) (c E : Bits) : Bool :=
  anyF (fun d e => f d (firstFrame e) || f d (afterFrame e)) c E

private theorem tryEnds_iff {n : ℕ} {E : Bits} {es : Edges} (hE : bitDecode E = some es)
    (hw : WellFormed (n, es)) (f : Bits → Bits → Bool) (c : Bits) (P : Fin n → Prop)
    (hf : ∀ u (a : Fin n), decodeNat u = a.val → (f c u = true ↔ P a)) :
    tryEnds f c E = true ↔ ∃ a, Supported es a ∧ P a := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hE
  have hrel := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [tryEnds, anyF, hb]
  clear hb hE hm
  induction hrel with
  | nil => simp [Supported]
  | @cons e p bs ps hp _ ih =>
    obtain ⟨hu, hv⟩ := decode_pair_fields hp
    obtain ⟨ha, hb, -⟩ := hw.2 p (by simp)
    let a : Fin n := ⟨p.1, ha⟩
    let b : Fin n := ⟨p.2, hb⟩
    have ht : WellFormed (n, ps) := by
      refine ⟨(List.nodup_cons.mp hw.1).2, fun q hq => ?_⟩
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hw.2 q (List.mem_cons_of_mem _ hq)
      exact ⟨h₁, h₂, h₃, fun h => h₄ (List.mem_cons_of_mem _ h)⟩
    have ih' : (bs.any fun e => f c (firstFrame e) || f c (afterFrame e)) = true ↔
        ∃ a, Supported ps a ∧ P a := ih ht
    rw [List.any_cons, Bool.or_eq_true, Bool.or_eq_true, hf _ a (Option.some.inj hu),
      hf _ b (Option.some.inj hv), ih']
    constructor
    · rintro ((h | h) | ⟨v, ⟨q, hq, h⟩, hv⟩)
      · exact ⟨a, ⟨p, by simp, Or.inl rfl⟩, h⟩
      · exact ⟨b, ⟨p, by simp, Or.inr rfl⟩, h⟩
      · exact ⟨v, ⟨q, List.mem_cons_of_mem _ hq, h⟩, hv⟩
    · rintro ⟨v, ⟨q, hq, h⟩, hPv⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · rcases h with h | h
        · exact Or.inl (Or.inl ((show a = v from Fin.ext h).symm ▸ hPv))
        · exact Or.inl (Or.inr ((show b = v from Fin.ext h).symm ▸ hPv))
      · exact Or.inr ⟨v, ⟨q, hq, h⟩, hPv⟩

-- `L` consists of the frames of the vertices already chosen.
private def joinsAll (red : Bool) (c u L : Bits) : Bool :=
  allF (fun d v => colorAdj red (firstFrame d) (afterFrame d) v) (delimit c ++ u) L

private def searchClique (red : Bool) : ℕ → Bits → Bits → Bool
  | 0, _, _ => true
  | k + 1, c, L => tryEnds (fun d u =>
      joinsAll red (firstFrame d) u (afterFrame d) &&
        searchClique red k (firstFrame d) (delimit u ++ afterFrame d))
      (delimit c ++ L) (firstFrame c)

private theorem joinsAll_iff {n : ℕ} {E R u : Bits} {es rs : Edges} {a : Fin n}
    (red : Bool) (hE : bitDecode E = some es) (hR : bitDecode R = some rs)
    (hu : decodeNat u = a.val) {bs : List Bits} {vs : List (Fin n)}
    (hl : List.Forall₂ (fun b (v : Fin n) => decodeNat b = v.val) bs vs) :
    joinsAll red (delimit E ++ R) u (bs.map delimit).flatten = true ↔
      ∀ v ∈ vs, (colorClass red (edgeGraph n es) (edgeGraph n rs)).Adj a v := by
  simp only [joinsAll, allF, undelimitBlocks_flatten_delimit, firstFrame_delimit,
    afterFrame_delimit]
  induction hl with
  | nil => simp
  | cons hb _ ih =>
    rw [List.all_cons, Bool.and_eq_true, colorAdj_iff red hE hR hu hb, ih, List.forall_mem_cons]

-- An extension is a clique on supported vertices, all adjacent to every vertex already chosen.
-- Irreflexivity prevents the search from picking any of the old vertices again.
private def Extensions {n : ℕ} (es : Edges) (H : SimpleGraph (Fin n)) (k : ℕ)
    (vs : List (Fin n)) : Prop :=
  ∃ t, H.IsNClique k t ∧ ∀ a ∈ t, Supported es a ∧ ∀ v ∈ vs, H.Adj a v

private theorem extensions_succ {n : ℕ} (es : Edges) (H : SimpleGraph (Fin n)) (k : ℕ)
    (vs : List (Fin n)) : Extensions es H (k + 1) vs ↔
      ∃ a, Supported es a ∧ (∀ v ∈ vs, H.Adj a v) ∧ Extensions es H k (a :: vs) := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (ht.card_eq ▸ Nat.succ_pos k : 0 < t.card)
    refine ⟨a, (h a ha).1, (h a ha).2, t.erase a, ht.erase_of_mem ha, ?_⟩
    intro b hb
    obtain ⟨hne, hbt⟩ := Finset.mem_erase.mp hb
    exact ⟨(h b hbt).1, List.forall_mem_cons.mpr
      ⟨ht.isClique hbt ha hne, (h b hbt).2⟩⟩
  · rintro ⟨a, ha, hadj, t, ht, h⟩
    refine ⟨insert a t, ht.insert (fun b hb => ((h b hb).2 a (by simp)).symm), ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hbt
    · exact ⟨ha, hadj⟩
    · exact ⟨(h b hbt).1, fun v hv => (h b hbt).2 v (List.mem_cons_of_mem _ hv)⟩

private theorem searchClique_iff {n : ℕ} {E R : Bits} {es rs : Edges}
    (red : Bool) (hE : bitDecode E = some es) (hR : bitDecode R = some rs)
    (hw : WellFormed (n, es)) (k : ℕ) {bs : List Bits} {vs : List (Fin n)}
    (hl : List.Forall₂ (fun b (v : Fin n) => decodeNat b = v.val) bs vs) :
    searchClique red k (delimit E ++ R) (bs.map delimit).flatten = true ↔
      Extensions es (colorClass red (edgeGraph n es) (edgeGraph n rs)) k vs := by
  induction k generalizing bs vs with
  | zero => simp [searchClique, Extensions]
  | succ k ih =>
    rw [searchClique, firstFrame_delimit, extensions_succ]
    refine tryEnds_iff hE hw _ _ _ fun u a hu => ?_
    simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true]
    rw [joinsAll_iff red hE hR hu hl]
    exact and_congr_right fun _ => ih (List.Forall₂.cons hu hl)

private theorem noClique_iff {n k : ℕ} {E R : Bits} {es rs : Edges}
    (red : Bool) (hE : bitDecode E = some es) (hR : bitDecode R = some rs)
    (hw : WellFormed (n, es)) (hk : 2 ≤ k) :
    (!searchClique red k (delimit E ++ R) []) = true ↔
      (colorClass red (edgeGraph n es) (edgeGraph n rs)).CliqueFree k := by
  let H := colorClass red (edgeGraph n es) (edgeGraph n rs)
  have hle : H ≤ edgeGraph n es := by
    cases red <;> simp [H, colorClass, sdiff_le]
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  change (¬searchClique red k (delimit E ++ R) (([] : List Bits).map delimit).flatten = true) ↔ _
  rw [searchClique_iff red hE hR hw k List.Forall₂.nil]
  constructor
  · intro h t ht
    apply h
    refine ⟨t, ht, fun a ha => ⟨?_, by simp⟩⟩
    obtain ⟨b, hb, hne⟩ := Finset.exists_mem_ne (show 1 < t.card by rw [ht.card_eq]; omega) a
    have hab := hle (ht.isClique ha hb hne.symm)
    rw [edgeGraph, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  · rintro h ⟨t, ht, -⟩
    exact h t ht

/-! ### Well-formedness and verification -/

open GraphColoring.Verification in
private theorem identity_coloring_iff (n : ℕ) (es : Edges) :
    ok n n es es = true ↔ WellFormed (n, es) := by
  refine ⟨fun h => (sound h).1, fun hw => ?_⟩
  have hr := recs_map es id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em _⟩, fun e he => ?_⟩, ?_⟩
  · obtain ⟨ha, hb, hne, -⟩ := hw.2 e he
    exact (single_iff _ _ _).mpr ⟨ha, hb, ha, hb, hne, hne⟩
  · refine hw.1.imp_of_mem fun {e f} he hf hne => (pairOk_iff _ _).mpr ?_
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
    exact (hw.2 e he).2.2.2 ((show f = (e.2, e.1) from Prod.ext h.2.symm h.1.symm) ▸ hf)

private def validGraph (N E : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E

private theorem validGraph_iff {N E : Bits} {n : ℕ} {es : Edges}
    (hN : bitDecode N = some n) (hE : bitDecode E = some es) :
    validGraph N E = true ↔ WellFormed (n, es) := by
  have h : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit N ++ (delimit E ++ N)) = some (n, es, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hN, hE, Option.map_some]
  rw [validGraph, GraphColoring.Verification.gcCheck, h, hE]
  exact identity_coloring_iff n es

private def verify (k : ℕ) (q : Bits × Bits) : Bool :=
  let E := afterFrame q.1
  let c := delimit E ++ q.2
  (bitDecode (α := MonochromaticTriangleInstance) q.1).isSome &&
    (bitDecode (α := Edges) q.2).isSome && validGraph (firstFrame q.1) E &&
    !searchClique true k c [] && !searchClique false k c []

private theorem verify_iff {x w : Bits} {n k : ℕ} {es rs : Edges}
    (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some rs) (hk : 2 ≤ k) :
    verify k (x, w) = true ↔ WellFormed (n, es) ∧
      (edgeGraph n es ⊓ edgeGraph n rs).CliqueFree k ∧
      (edgeGraph n es \ edgeGraph n rs).CliqueFree k := by
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  simp only [verify, hx, hw, Bool.and_eq_true, Option.isSome_some, true_and,
    validGraph_iff hN hE, and_assoc]
  refine and_congr_right fun h => ?_
  rw [noClique_iff true hE hw h hk, noClique_iff false hE hw h hk]
  simp [colorClass]

/-! ### A red list no longer than the input -/

-- Keep the original frame of each retained edge, rather than re-encoding its endpoints.
private theorem filter_frames {E : Bits} {es : Edges} (hE : bitDecode E = some es)
    (p : ℕ × ℕ → Bool) : ∃ w : Bits, w.length ≤ E.length ∧ bitDecode w = some (es.filter p) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hE
  rw [blocks_decode_sound hb]
  have hr := List.mapM_eq_some_iff_forall₂.mp hm
  clear hE hb hm
  suffices ∃ cs : List Bits, (cs.map delimit).flatten.length ≤ (bs.map delimit).flatten.length ∧
      List.Forall₂ (fun b e => bitDecode b = some e) cs (es.filter p) by
    obtain ⟨cs, hl, hc⟩ := this
    refine ⟨(cs.map delimit).flatten, hl, ?_⟩
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr hc
  induction hr with
  | nil => exact ⟨[], le_rfl, .nil⟩
  | @cons b e bs es he _ ih =>
    obtain ⟨cs, hl, hc⟩ := ih
    by_cases h : p e = true
    · refine ⟨b :: cs, by simpa using hl, ?_⟩
      rw [List.filter_cons_of_pos h]
      exact .cons he hc
    · refine ⟨cs, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, List.length_append]
        omega
      · rwa [List.filter_cons_of_neg h]

private theorem red_certificate {x : Bits} {n : ℕ} {es : Edges} (hx : bitDecode x = some (n, es))
    {H : SimpleGraph (Fin n)} (hH : H ≤ edgeGraph n es) :
    ∃ (w : Bits) (rs : Edges),
      w.length ≤ x.length ∧ bitDecode w = some rs ∧ edgeGraph n rs = H := by
  classical
  let p : ℕ × ℕ → Bool := fun e => decide (∃ a b : Fin n, a.val = e.1 ∧ b.val = e.2 ∧ H.Adj a b)
  have hp (a b : Fin n) : p (a.val, b.val) = true ↔ H.Adj a b := by
    simp [p, Fin.val_inj]
  obtain ⟨w, hl, hw⟩ := filter_frames (decode_pair_fields hx).2 p
  refine ⟨w, _, hl.trans (length_afterFrame_le x), hw, ?_⟩
  ext a b
  simp only [edgeGraph, SimpleGraph.fromRel_adj, List.mem_filter, hp]
  constructor
  · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    have he := hH h
    rw [edgeGraph, SimpleGraph.fromRel_adj] at he
    exact ⟨he.1, he.2.imp (fun e => ⟨e, h⟩) (fun e => ⟨e, h.symm⟩)⟩

/-! ### Polynomial time on raw encodings -/

private theorem polyAdjacent {E U V : Bits → Bits}
    (hE : IsPolyTime E) (hU : IsPolyTime U) (hV : IsPolyTime V) :
    IsPolyTime fun s => adjacent (E s) (U s) (V s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF)) (polyNatEq (hF.comp hA) (hA.comp hA)))
      (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hA)) (polyNatEq (hF.comp hA) (hA.comp hF)))
  exact combine Bool.and (polyNotB (polyNatEq hU hV)) (polyAnyF h (polyPack hU hV) hE)

private theorem polyJoinsAll (red : Bool) {C U L : Bits → Bits}
    (hC : IsPolyTime C) (hU : IsPolyTime U) (hL : IsPolyTime L) :
    IsPolyTime fun s => joinsAll red (C s) (U s) (L s) := by
  refine polyAllF (P := fun d v => colorAdj red (firstFrame d) (afterFrame d) v) ?_
    (polyPack hC hU) hL
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h₁ := polyAdjacent ((hF.comp hF).comp hF) (hF.comp hA) hA
  have h₂ := polyAdjacent ((hF.comp hF).comp hA) (hF.comp hA) hA
  exact combine Bool.and h₁ (combine (fun b _ => b == red) h₂ h₂)

private theorem polyTryEnds {f : Bits → Bits → Bool}
    (hf : ∀ {D U : Bits → Bits}, IsPolyTime D → IsPolyTime U →
      IsPolyTime fun s => f (D s) (U s)) {C E : Bits → Bits} (hC : IsPolyTime C)
    (hE : IsPolyTime E) : IsPolyTime fun s => tryEnds f (C s) (E s) := by
  refine polyAnyF (P := fun d e => f d (firstFrame e) || f d (afterFrame e)) ?_ hC hE
  exact combine Bool.or (hf polyFirstFrame (polyAfterFrame.comp polyFirstFrame))
    (hf polyFirstFrame (polyAfterFrame.comp polyAfterFrame))

private theorem polySearchClique (red : Bool) (k : ℕ) {C L : Bits → Bits}
    (hC : IsPolyTime C) (hL : IsPolyTime L) :
    IsPolyTime fun s => searchClique red k (C s) (L s) := by
  induction k generalizing C L with
  | zero => exact polyHead (polyConst [true])
  | succ k ih =>
    simp only [searchClique]
    refine polyTryEnds ?_ (polyPack hC hL) (hC.comp polyFirstFrame)
    intro D U hD hU
    have hF := hD.comp polyFirstFrame
    have hA := hD.comp polyAfterFrame
    exact combine Bool.and (polyJoinsAll red hF hU hA) (ih hF (polyPack hU hA))

private theorem polyVerify (k : ℕ) : IsPolyTime (verify k) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hN := hx.comp polyFirstFrame
  have hE := hx.comp polyAfterFrame
  have hc := polyPack hE hw
  have hlist := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hx' := polyDecodable_prod polyDecodable_nat hlist _ hx
  have hw' := hlist _ hw
  have hv := (StreamScan.polyPair (polyPack hN (polyPack hE hN)) hE).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hr := polyNotB (polySearchClique true k hc (polyConst []))
  have hb := polyNotB (polySearchClique false k hc (polyConst []))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hx' hw') hv)
    hr) hb
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, validGraph]

/-- **MONOCHROMATIC K_k belongs to NP for every fixed `k ≥ 4`.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem monochromaticCliqueFixedK_mem_NP (k : ℕ) (_hk : 4 ≤ k) :
    monochromaticCliqueFixedKDec k ∈ Cslib.Complexity.NP := by
  classical
  have hk : 2 ≤ k := le_trans (by decide : 2 ≤ 4) _hk
  refine ⟨Polynomial.X, verify k, polyVerify k, fun x => ?_⟩
  cases hx : bitDecode (α := MonochromaticTriangleInstance) x with
  | none => simp [monochromaticCliqueFixedKDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [monochromaticCliqueFixedKDec, hx, decide_eq_true_eq, Polynomial.eval_X]
    constructor
    · rintro ⟨hwf, H, hH, hr, hb⟩
      obtain ⟨w, rs, hl, hw, he⟩ := red_certificate hx hH
      refine ⟨w, hl, (verify_iff hx hw hk).mpr ?_⟩
      change H ≤ edgeGraph n es at hH
      rw [he, inf_of_le_right hH]
      exact ⟨hwf, hr, hb⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Edges) w with
      | none => simp [verify, hw] at hv
      | some rs =>
        obtain ⟨hwf, hr, hb⟩ := (verify_iff hx hw hk).mp hv
        refine ⟨hwf, edgeGraph n es ⊓ edgeGraph n rs, inf_le_left, hr, ?_⟩
        have he : edgeGraph n es \ (edgeGraph n es ⊓ edgeGraph n rs) =
            edgeGraph n es \ edgeGraph n rs := sdiff_eq_sdiff_iff_inf_eq_inf.mpr (by simp)
        exact he.symm ▸ hb

end MetaMathlibExt.Complexity.NPComplete.MonochromaticCliqueFixedK
