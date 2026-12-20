/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SClubDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort

/-!
# s-CLUB belongs to NP

The certificate is the increasing list of all vertices of the club. The verifier checks each
pair by searching for a walk of length at most `s`, trying only vertices in the list as the
next vertex. For fixed `s` these are a fixed number of nested loops over frames. We check the
edge list with the GRAPH COLORING verifier, using each endpoint as its own color.

The count `n` is binary, so even a list of `n` bits need not be short. Fixing one club vertex,
every other vertex starts a nonempty walk to it, hence occurs in the edge list. This bounds
the number of certificate entries by twice the number of edges plus one.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SClub

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (ascending ascending_iff gcInst natLtRaw natLtRaw_eq)

/-! ### The check on decoded data -/

-- A walk from `u` to `v` of at most the indicated length, with next vertices chosen from `L`.
private def withinSteps (E : List (ℕ × ℕ)) (L : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, u, v => decide (u = v)
  | d + 1, u, v => decide (u = v) || L.any fun z =>
      !decide (u = z) && (decide ((u, z) ∈ E) || decide ((z, u) ∈ E)) && withinSteps E L d z v

private theorem withinSteps_iff {i : SClubInstance} {S : Finset (Fin i.1)} {L : List ℕ}
    (hL : ∀ a, a ∈ L ↔ ∃ u : S, u.val.val = a) (d : ℕ) (u v : S) :
    withinSteps i.2.1 L d u.val.val v.val.val = true ↔
      ∃ p : ((Graph i).induce (S : Set (Fin i.1))).Walk u v, p.length ≤ d := by
  induction d generalizing u with
  | zero =>
    rw [withinSteps, decide_eq_true_eq]
    constructor
    · intro h
      have : u = v := Subtype.ext (Fin.ext h)
      subst u
      exact ⟨.nil, le_rfl⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  | succ d ih =>
    simp only [withinSteps, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨a, ha, ⟨hne, he⟩, hr⟩)
      · have : u = v := Subtype.ext (Fin.ext h)
        subst u
        exact ⟨.nil, Nat.zero_le _⟩
      · obtain ⟨z, rfl⟩ := (hL a).mp ha
        obtain ⟨p, hp⟩ := (ih z).mp hr
        have hadj : (Graph i).Adj u.val z.val := ⟨fun h => hne (congrArg Fin.val h), he⟩
        exact ⟨.cons (SimpleGraph.induce_adj.mpr hadj) p, Nat.succ_le_succ hp⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl rfl
      | @cons _ z _ h p =>
        have hadj := SimpleGraph.induce_adj.mp h
        exact Or.inr ⟨z.val.val, (hL _).mpr ⟨z, rfl⟩,
          ⟨fun he => hadj.ne (Fin.ext he), hadj.2⟩, (ih z).mpr ⟨p, Nat.le_of_succ_le_succ hp⟩⟩

private theorem diameter_iff {i : SClubInstance} {S : Finset (Fin i.1)} {L : List ℕ}
    (hL : ∀ a, a ∈ L ↔ ∃ u : S, u.val.val = a) (s : ℕ) :
    (∀ a ∈ L, ∀ b ∈ L, withinSteps i.2.1 L s a b = true) ↔
      ((Graph i).induce (S : Set (Fin i.1))).ediam ≤ (s : ℕ∞) := by
  rw [SimpleGraph.ediam_le_iff]
  constructor
  · intro h u v
    obtain ⟨p, hp⟩ := (withinSteps_iff hL s u v).mp
      (h _ ((hL _).mpr ⟨u, rfl⟩) _ ((hL _).mpr ⟨v, rfl⟩))
    exact p.edist_le.trans (ENat.natCast_le_natCast.mpr hp)
  · intro h a ha b hb
    obtain ⟨u, rfl⟩ := (hL a).mp ha
    obtain ⟨v, rfl⟩ := (hL b).mp hb
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top s) (h u v))
    exact (withinSteps_iff hL s u v).mpr ⟨p, ENat.natCast_le_natCast.mp (hp.le.trans (h u v))⟩

open GraphColoring.Verification in
private theorem identityColoring {n : ℕ} {E : List (ℕ × ℕ)}
    (h : GraphColoring.WellFormed (n, E, n)) : ok n n E E = true := by
  have hr := recs_map E id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_map, List.all_eq_true, Function.comp_apply, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em _⟩, fun e he => ?_⟩, ?_⟩
  · obtain ⟨hu, hv, hne, -⟩ := h.2 e he
    exact (single_iff _ _ _).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine h.1.imp_of_mem fun {e f} he hf hne => (pairOk_iff _ _).mpr
      ⟨fun eq => hne (Prod.ext eq.1 eq.2), ?_, id, id, id, id⟩
    intro eq
    apply (h.2 e he).2.2.2
    rwa [show (e.2, e.1) = f from Prod.ext eq.2 eq.1]

private def check (s : ℕ) (i : SClubInstance) (L : List ℕ) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 i.2.1 && decide (0 < i.2.2) &&
    ascending id L i.1 && (decide (i.2.2 < L.length) || decide (L.length = i.2.2)) &&
    L.all fun a => L.all (withinSteps i.2.1 L s a)

private theorem check_iff {s : ℕ} {i : SClubInstance} {L : List ℕ} :
    check s i L = true ↔ WellFormed i ∧ L.Pairwise (· < ·) ∧ (∀ a ∈ L, a < i.1) ∧
      i.2.2 ≤ L.length ∧ ∀ a ∈ L, ∀ b ∈ L, withinSteps i.2.1 L s a b = true := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ascending_iff,
    List.map_id, id_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨hg, hk⟩, -, hp, hn⟩, hl⟩, hd⟩
    exact ⟨⟨(GraphColoring.Verification.sound hg).1, hk⟩, hp, hn, by omega, hd⟩
  · rintro ⟨⟨hw, hk⟩, hp, hn, hl, hd⟩
    exact ⟨⟨⟨⟨identityColoring hw, hk⟩, List.ne_nil_of_length_pos (hk.trans hl), hp, hn⟩,
      by omega⟩, hd⟩

private theorem check_sound {s : ℕ} {i : SClubInstance} {L : List ℕ} (h : check s i L = true) :
    WellFormed i ∧ SClubFeasible s i := by
  obtain ⟨hw, hp, hn, hl, hd⟩ := check_iff.mp h
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∈ L
  have hL : ∀ a, a ∈ L ↔ ∃ u : S, u.val.val = a := by
    intro a
    constructor
    · intro ha
      exact ⟨⟨⟨a, hn a ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact (Finset.mem_filter.mp u.property).2
  refine ⟨hw, S, ?_, (diameter_iff hL s).mp hd⟩
  have he : S.map Fin.valEmbedding = L.toFinset := by
    ext a
    simp only [Finset.mem_map, Fin.valEmbedding_apply, List.mem_toFinset, hL, Subtype.exists,
      exists_prop]
  rwa [← Finset.card_map Fin.valEmbedding, he, List.toFinset_card_of_nodup (hp.imp ne_of_lt)]

-- All vertices except possibly one occur as edge endpoints, even for a very sparse graph.
private theorem short_list {d : ℕ} {i : SClubInstance} {L : List ℕ}
    (h : check (d + 1) i L = true) : L.length ≤ 2 * i.2.1.length + 1 := by
  obtain ⟨hw, hp, -, hl, hd⟩ := check_iff.mp h
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil L (List.ne_nil_of_length_pos (hw.2.trans hl))
  have hsub : L ⊆ r :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd) := by
    intro a ha
    have hwalk := hd a ha r hr
    simp only [withinSteps, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hwalk
    rw [List.mem_cons, List.mem_append]
    rcases hwalk with he | ⟨z, -, ⟨-, he | he⟩, -⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl (List.mem_map_of_mem (f := Prod.fst) he))
    · exact Or.inr (Or.inr (List.mem_map_of_mem (f := Prod.snd) he))
  simpa [two_mul] using (List.subperm_of_subset (hp.imp ne_of_lt) hsub).length_le

private theorem check_complete {d : ℕ} {x : List Bool} {i : SClubInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : SClubFeasible (d + 1) i) :
    ∃ L : List ℕ, check (d + 1) i L = true ∧ (bitEncode L).length ≤ 6 * (x.length + 1) ^ 2 := by
  obtain ⟨S, hk, hd⟩ := hf
  let L := (S.map Fin.valEmbedding).sort (· ≤ ·)
  have hL : ∀ a, a ∈ L ↔ ∃ u : S, u.val.val = a := by
    intro a
    simp only [L, Finset.mem_sort, Finset.mem_map, Fin.valEmbedding_apply, Subtype.exists,
      exists_prop]
  have hn : ∀ a ∈ L, a < i.1 := by
    intro a ha
    obtain ⟨u, rfl⟩ := (hL a).mp ha
    exact u.val.isLt
  have hc : check (d + 1) i L = true := by
    refine check_iff.mpr ⟨hw, ?_, hn, by simpa [L] using hk, (diameter_iff hL _).mpr hd⟩
    exact (Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _) |>.imp fun h =>
      lt_of_le_of_ne h.1 h.2
  refine ⟨L, hc, ?_⟩
  have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hsize : i.1.size ≤ x.length + 1 := by
    have hN := (decode_pair_fields hx).1
    rw [← Option.some.inj hN, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (by
      have := length_frames x
      omega)
  have hb := list_nat_encode_length_le L (x.length + 1) fun a ha =>
    (Nat.size_le_size (hn a ha).le).trans hsize
  apply hb.trans
  have hl := short_list hc
  nlinarith

/-! ### Reading the certificate on bit strings -/

-- Test the ordered pair `(u, v)` against the edge frames, comparing decoded values.
private def hasArc (E u v : List Bool) : Bool :=
  anyF (fun c e => decide ((decodeNat (firstFrame c), decodeNat (afterFrame c)) =
    (decodeNat (firstFrame e), decodeNat (afterFrame e)))) (delimit u ++ v) E

private theorem hasArc_eq {E : List Bool} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (u v : List Bool) : hasArc E u v = decide ((decodeNat u, decodeNat v) ∈ es) := by
  have h : (es.any fun e => decide ((decodeNat u, decodeNat v) = e)) =
      decide ((decodeNat u, decodeNat v) ∈ es) := by
    rw [Bool.eq_iff_iff]
    simp [List.any_eq_true]
  rw [← h]
  refine anyF_decode hE fun e a he => ?_
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁, Option.some.inj h₂]

-- `p` contains the edge and vertex lists. Each nested search also carries the two endpoints.
private def walkRaw : ℕ → List Bool → List Bool → List Bool → Bool
  | 0, _, u, v => decide (decodeNat u = decodeNat v)
  | d + 1, p, u, v => decide (decodeNat u = decodeNat v) ||
      anyF (fun c z =>
        let a := firstFrame (afterFrame c)
        let E := firstFrame (firstFrame c)
        !decide (decodeNat a = decodeNat z) && (hasArc E a z || hasArc E z a) &&
          walkRaw d (firstFrame c) z (afterFrame (afterFrame c)))
        (delimit p ++ (delimit u ++ v)) (afterFrame p)

private theorem walkRaw_eq {E W : List Bool} {es : List (ℕ × ℕ)} {L : List ℕ}
    (hE : bitDecode E = some es) (hW : bitDecode W = some L) (d : ℕ) (u v : List Bool) :
    walkRaw d (delimit E ++ W) u v = withinSteps es L d (decodeNat u) (decodeNat v) := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    simp only [walkRaw, withinSteps, afterFrame_delimit]
    congr 1
    refine anyF_decode hW fun z a hz => ?_
    simp only [firstFrame_delimit, afterFrame_delimit, hasArc_eq hE, ih, Option.some.inj hz]

private def allPairsRaw (s : ℕ) (E W : List Bool) : Bool :=
  allF (fun p u => allF (fun c v => walkRaw s (firstFrame c) (afterFrame c) v)
    (delimit p ++ u) (afterFrame p)) (delimit E ++ W) W

private theorem allPairsRaw_eq {E W : List Bool} {es : List (ℕ × ℕ)} {L : List ℕ}
    (hE : bitDecode E = some es) (hW : bitDecode W = some L) (s : ℕ) :
    allPairsRaw s E W = L.all fun a => L.all (withinSteps es L s a) := by
  refine allF_decode hW fun u a hu => ?_
  rw [afterFrame_delimit]
  refine allF_decode hW fun v b hv => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, walkRaw_eq hE hW,
    Option.some.inj hu, Option.some.inj hv]

-- Compare consecutive vertex frames, ending with the exclusive upper bound `n`.
private theorem sortedFrames {N W : List Bool} {n : ℕ} {L : List ℕ}
    (hN : bitDecode N = some n) (hW : bitDecode W = some L) :
    all2 natLtRaw [] W (afterFrame W ++ delimit N) = ascending id L n := by
  have hshift : bitDecode (α := List ℕ) (afterFrame W ++ delimit N) = some (L.tail ++ [n]) := by
    rw [decode_list_nat] at hW ⊢
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hW
    have he : afterFrame W ++ delimit N = ((bs.tail ++ [N]).map delimit).flatten := by
      rw [blocks_decode_sound hb]
      cases bs <;> simp [afterFrame_delimit]
    rw [he, undelimitBlocks_flatten_delimit, Option.map_some]
    simp [List.map_tail, Option.some.inj hN]
  exact all2_decode hW hshift (Q := fun a b => decide (a < b)) fun _ _ _ _ hu hv =>
    natLtRaw_eq [] hu hv

private def checkFields (s : ℕ) (N E K W : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) E && !K.isEmpty &&
    all2 natLtRaw [] W (afterFrame W ++ delimit N) && (frameLt K W || frameCountEq K W) &&
    allPairsRaw s E W

private def verify (s : ℕ) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SClubInstance) q.1).isSome && (bitDecode (α := List ℕ) q.2).isSome &&
    checkFields s (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1)) q.2

private theorem verify_eq {x w : List Bool} {i : SClubInstance} {L : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some L) (s : ℕ) :
    verify s (x, w) = check s i L := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  have hpos : (!(afterFrame (afterFrame x)).isEmpty) = decide (0 < k) := by
    rw [← Option.some.inj hk, Bool.eq_iff_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq, Nat.pos_iff_ne_zero]
    exact (not_congr (decodeNat_eq_zero_iff _)).symm
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (gcInst (firstFrame x) (firstFrame (afterFrame x))) = some (n, es, n) := by
    simp only [gcInst, List.append_assoc,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkFields, check,
    GraphColoring.Verification.gcCheck, hg, he, hpos, sortedFrames hn hw, frameLt_decode hw,
    frameCountEq_decode hw, Option.some.inj hk, allPairsRaw_eq he hw]

/-! ### Polynomial time for each fixed depth -/

open StreamScan (polyPair polyDelimit polyAppend)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyHasArc {E U V : List Bool → List Bool}
    (hE : IsPolyTime E) (hU : IsPolyTime U) (hV : IsPolyTime V) :
    IsPolyTime fun t => hasArc (E t) (U t) (V t) := by
  unfold hasArc
  refine polyAnyF ?_ (polyPack hU hV) hE
  simp only [Prod.mk.injEq, Bool.decide_and]
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF))
    (polyNatEq (hF.comp hA) (hA.comp hA))

private theorem polyWalkRaw (d : ℕ) {P U V : List Bool → List Bool}
    (hP : IsPolyTime P) (hU : IsPolyTime U) (hV : IsPolyTime V) :
    IsPolyTime fun t => walkRaw d (P t) (U t) (V t) := by
  induction d generalizing P U V with
  | zero => simpa only [walkRaw] using polyNatEq hU hV
  | succ d ih =>
    have hF := polyFirstFrame
    have hA := polyAfterFrame
    simp only [walkRaw]
    refine combine Bool.or (polyNatEq hU hV) (polyAnyF ?_
      (polyPack hP (polyPack hU hV)) (hP.comp hA))
    have hp := hF.comp hF
    have he := hp.comp hF
    have hu := (hF.comp hA).comp hF
    exact combine Bool.and (combine Bool.and (polyNotB (polyNatEq hu hA))
      (combine Bool.or (polyHasArc he hu hA) (polyHasArc he hA hu)))
      (ih hp hA ((hF.comp hA).comp hA))

private theorem polyAllPairsRaw (s : ℕ) {E W : List Bool → List Bool}
    (hE : IsPolyTime E) (hW : IsPolyTime W) :
    IsPolyTime fun t => allPairsRaw s (E t) (W t) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  unfold allPairsRaw
  refine polyAllF ?_ (polyPack hE hW) hW
  refine polyAllF ?_ (polyPack hF hA) (hF.comp hA)
  exact polyWalkRaw s (hF.comp hF) (hF.comp hA) hA

private theorem polyCheckFields (s : ℕ) {N E K W : List Bool → List Bool}
    (hN : IsPolyTime N) (hE : IsPolyTime E) (hK : IsPolyTime K) (hW : IsPolyTime W) :
    IsPolyTime fun t => checkFields s (N t) (E t) (K t) (W t) := by
  have hg : IsPolyTime fun t => GraphColoring.Verification.gcCheck (gcInst (N t) (E t)) (E t) :=
    (polyPair (polyAppend (polyAppend (hN.comp polyDelimit) (hE.comp polyDelimit)) hN) hE).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have hlt : IsPolyTime fun t => natLtRaw (firstFrame t) (firstFrame (afterFrame t))
      (afterFrame (afterFrame t)) :=
    polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  have hsorted := polyAll2 hlt (polyConst []) hW
    (polyAppend (hW.comp polyAfterFrame) (hN.comp polyDelimit))
  have hlen := combine Bool.or (polyFrameLt hK hW) (polyFrameCountEq hK hW)
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hg (polyNotB (hK.comp polyIsEmpty))) hsorted) hlen) (polyAllPairsRaw s hE hW)

private theorem polyVerify (s : ℕ) : IsPolyTime (verify s) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable SClubInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hp) polyDecodable_nat)
  have ht := hx.comp polyAfterFrame
  have hc := polyCheckFields s (hx.comp polyFirstFrame) (ht.comp polyFirstFrame)
    (ht.comp polyAfterFrame) hw
  have h := combine Bool.and (combine Bool.and (hi _ hx)
    (polyDecodable_list polyDecodable_nat _ hw)) hc
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **s-CLUB belongs to NP for every fixed `s ≥ 2`.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem sClub_mem_NP (s : ℕ) (hs : 2 ≤ s) :
    sClubDec s ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  refine ⟨Polynomial.C 6 * (Polynomial.X + 1) ^ 2, verify (d + 1), polyVerify _, fun x => ?_⟩
  cases hx : bitDecode (α := SClubInstance) x with
  | none => simp [sClubDec, verify, hx]
  | some i =>
    simp only [sClubDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨L, hc, hb⟩ := check_complete hx hw hf
      exact ⟨bitEncode L, by simpa using hb, (verify_eq hx (bitDecode_bitEncode L) _).trans hc⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at h
      | some L =>
        rw [verify_eq hx hw] at h
        exact check_sound h

end MetaMathlibExt.Complexity.NPComplete.SClub
