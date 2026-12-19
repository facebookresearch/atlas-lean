/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphSquareRootDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# GRAPH SQUARE ROOT belongs to NP

Every edge of a square root is an edge of the input graph. The witness therefore lists
only edges from the input, in both directions. Check symmetry, inclusion, closure of paths
of length two with distinct endpoints into the input, and coverage of every input edge.
No loop ranges over the binary-encoded number of vertices. For input well-formedness we
use the graph coloring verifier with each vertex as its own color.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Arcs := List (ℕ × ℕ)

open GraphColoring.Verification in
private theorem identity_colors {n : ℕ} {E : Arcs} : ok n n E E = true ↔ WellFormed (n, E) := by
  refine ⟨fun h => (sound h).1, fun hw => ?_⟩
  have hr : recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using recs_map E id
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em _⟩, ?_⟩, ?_⟩
  · intro r h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨hu, hv, hne, -⟩ := hw.2 e he
    exact (single_iff _ _ _).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hw.1.imp_of_mem fun {e f} he hf hne => (pairOk_iff _ _).mpr ?_
    refine ⟨fun h => hne (Prod.ext h.1 h.2), ?_, id, id, id, id⟩
    intro h
    apply (hw.2 f hf).2.2.2
    exact (show e = (f.2, f.1) from Prod.ext h.1 h.2) ▸ he

private def linked (E : Arcs) (a b : ℕ) := E.contains (a, b) || E.contains (b, a)

private def joins (E : Arcs) (p q : ℕ × ℕ) :=
  !decide (p.2 = q.1) || decide (p.1 = q.2) || linked E p.1 q.2

private def covers (F : Arcs) (e p : ℕ × ℕ) :=
  decide (e.1 = p.1) && (decide (p.2 = e.2) || F.contains (p.2, e.2))

private def check (E F : Arcs) : Bool :=
  F.all (fun p => linked E p.1 p.2 && F.contains (p.2, p.1) && F.all (joins E p)) &&
    E.all (fun e => F.any (covers F e))

private theorem sound {n : ℕ} {E F : Arcs} (hw : WellFormed (n, E))
    (hc : check E F = true) : GraphSquareRootFeasible (n, E) := by
  simp only [check, joins, linked, covers, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true, List.any_eq_true] at hc
  have bounds {a b : ℕ} (h : (a, b) ∈ F) : a < n ∧ b < n ∧ a ≠ b := by
    rcases (hc.1 _ h).1.1 with he | he
    · obtain ⟨ha, hb, hne, -⟩ := hw.2 _ he
      exact ⟨ha, hb, hne⟩
    · obtain ⟨hb, ha, hne, -⟩ := hw.2 _ he
      exact ⟨ha, hb, hne.symm⟩
  let H := Cslib.Complexity.Karp.edgeGraph n F
  have adj (u v : Fin n) : H.Adj u v ↔ (u.val, v.val) ∈ F := by
    change (u ≠ v ∧ ((u.val, v.val) ∈ F ∨ (v.val, u.val) ∈ F)) ↔ _
    exact ⟨fun h => h.2.elim id fun hr => (hc.1 _ hr).1.2,
      fun h => ⟨fun he => (bounds h).2.2 (congrArg Fin.val he), Or.inl h⟩⟩
  have cover (u v : Fin n) (hne : u ≠ v) (he : (u.val, v.val) ∈ E) : H.square.Adj u v := by
    obtain ⟨⟨a, b⟩, hp, ha, hb⟩ := hc.2 _ he
    change u.val = a at ha
    subst a
    refine ⟨hne, ?_⟩
    rcases hb with hb | hb
    · change b = v.val at hb
      subst b
      exact Or.inl ((adj u v).2 hp)
    · let w : Fin n := ⟨b, (bounds hp).2.1⟩
      exact Or.inr ⟨w, (adj u w).2 hp, (adj w v).2 hb⟩
  refine ⟨H, ?_⟩
  ext u v
  change H.square.Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E)
  constructor
  · rintro ⟨hne, h | ⟨w, h₁, h₂⟩⟩
    · exact ⟨hne, (hc.1 _ ((adj u v).1 h)).1.1⟩
    · have h := (hc.1 _ ((adj u w).1 h₁)).2 _ ((adj w v).1 h₂)
      exact ⟨hne, h.resolve_left fun bad =>
        bad.elim (fun hn => hn rfl) (fun he => hne (Fin.ext he))⟩
  · rintro ⟨hne, he | he⟩
    · exact cover u v hne he
    · exact (cover v u hne.symm he).symm

private theorem complete {n : ℕ} {E : Arcs} (hw : WellFormed (n, E))
    (hf : GraphSquareRootFeasible (n, E)) :
    ∃ F : Arcs, F.Sublist (E ++ E.map Prod.swap) ∧ check E F = true := by
  classical
  obtain ⟨H, hH⟩ := hf
  let F := (E ++ E.map Prod.swap).filter fun p =>
    decide (∃ u v : Fin n, u.val = p.1 ∧ v.val = p.2 ∧ H.Adj u v)
  have input (u v : Fin n) : H.square.Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) := by rw [hH]; rfl
  have mem {u v : Fin n} (h : H.Adj u v) : (u.val, v.val) ∈ F := by
    refine List.mem_filter.mpr ⟨List.mem_append.mpr ?_, decide_eq_true ⟨u, v, rfl, rfl, h⟩⟩
    exact ((input u v).mp ⟨h.ne, Or.inl h⟩).2.imp_right fun hr =>
      List.mem_map.mpr ⟨(v.val, u.val), hr, rfl⟩
  have of_mem {p} (hp : p ∈ F) : ∃ u v : Fin n, p = (u.val, v.val) ∧ H.Adj u v := by
    obtain ⟨u, v, hu, hv, h⟩ := of_decide_eq_true (List.mem_filter.mp hp).2
    exact ⟨u, v, Prod.ext hu.symm hv.symm, h⟩
  refine ⟨F, List.filter_sublist, ?_⟩
  simp only [check, joins, linked, covers, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true, List.any_eq_true]
  constructor
  · intro p hp
    obtain ⟨u, v, rfl, huv⟩ := of_mem hp
    refine ⟨⟨((input u v).mp ⟨huv.ne, Or.inl huv⟩).2, mem huv.symm⟩, ?_⟩
    intro q hq
    obtain ⟨w, z, rfl, hwz⟩ := of_mem hq
    by_cases h : v = w
    · subst w
      by_cases hz : u = z
      · exact Or.inl (Or.inr (congrArg Fin.val hz))
      · exact Or.inr ((input u z).mp ⟨hz, Or.inr ⟨v, huv, hwz⟩⟩).2
    · exact Or.inl (Or.inl fun he => h (Fin.ext he))
  · intro e he
    obtain ⟨ha, hb, hne, -⟩ := hw.2 e he
    let u : Fin n := ⟨e.1, ha⟩
    let v : Fin n := ⟨e.2, hb⟩
    have h := (input u v).mpr ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    rcases h.2 with h | ⟨w, h₁, h₂⟩
    · exact ⟨_, mem h, rfl, Or.inl rfl⟩
    · exact ⟨_, mem h₁, rfl, Or.inr (mem h₂)⟩

private theorem short {x : List Bool} {n : ℕ} {E F : Arcs}
    (hx : bitDecode x = some (n, E)) (hs : F.Sublist (E ++ E.map Prod.swap)) :
    (bitEncode F).length ≤ 12 * x.length := by
  obtain ⟨N, L, rfl, -, hL⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hp := Cslib.Complexity.PolynomialEncoding.ListNatPair.projection_length_le hL
  let cost (p : ℕ × ℕ) := 4 * p.1.size + 2 * p.2.size + 3
  have bound (es : Arcs) : (es.map cost).sum + ((es.map Prod.swap).map cost).sum ≤
      3 * ((bitEncode (es.map Prod.fst)).length + (bitEncode (es.map Prod.snd)).length) := by
    induction es with
    | nil => exact Nat.zero_le _
    | cons e es ih =>
      have step (a : ℕ) (l : List ℕ) : (bitEncode (a :: l)).length =
          2 * a.size + 1 + (bitEncode l).length := by
        change (delimit (encodeNat a) ++ bitEncode l).length = _
        rw [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
      simp only [List.map_cons, List.sum_cons, step, cost, Prod.fst_swap, Prod.snd_swap] at ih ⊢
      omega
  rw [GraphColoring.Verification.encoded_pairs_length]
  refine (List.Sublist.sum_le_sum (hs.map cost) (fun _ _ => Nat.zero_le _)).trans ?_
  rw [List.map_append, List.sum_append, List.length_append]
  have := bound E
  omega

/-! ### Verification on raw bit strings -/

private abbrev Bits := List Bool

private def ends (p : Bits) := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem ends_eq {p : Bits} {a : ℕ × ℕ} (h : bitDecode p = some a) : ends p = a :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

/-- Search by decoded endpoints: different binary strings can represent the same number. -/
private def arc (L u v : Bits) :=
  anyF (fun k p => decide (ends k = ends p)) (delimit u ++ v) L

private theorem arc_eq {L : Bits} {E : Arcs} (h : bitDecode L = some E) (u v : Bits) :
    arc L u v = E.contains (decodeNat u, decodeNat v) := by
  unfold arc
  rw [anyF_decode (Q := fun a => decide ((decodeNat u, decodeNat v) = a)) h (by
    intro p a hp
    rw [ends_eq hp]
    simp only [ends, firstFrame_delimit, afterFrame_delimit])]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
  simp

private def link (L u v : Bits) := arc L u v || arc L v u

private theorem link_eq {L : Bits} {E : Arcs} (h : bitDecode L = some E) (u v : Bits) :
    link L u v = linked E (decodeNat u) (decodeNat v) := by simp only [link, arc_eq h, linked]

private def joinRaw (c q : Bits) :=
  !decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (firstFrame q)) ||
    decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (afterFrame q)) ||
    link (firstFrame c) (firstFrame (afterFrame c)) (afterFrame q)

private def row (c p : Bits) :=
  link (firstFrame c) (firstFrame p) (afterFrame p) &&
    arc (afterFrame c) (afterFrame p) (firstFrame p) &&
    allF joinRaw (delimit (firstFrame c) ++ p) (afterFrame c)

private def coverRaw (c p : Bits) :=
  decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (firstFrame p)) &&
    (decide (decodeNat (afterFrame p) = decodeNat (afterFrame (afterFrame c))) ||
      arc (firstFrame c) (afterFrame p) (afterFrame (afterFrame c)))

private def coverRow (W e : Bits) := anyF coverRaw (delimit W ++ e) W

private def raw (L W : Bits) := allF row (delimit L ++ W) W && allF coverRow W L

private theorem raw_eq {L W : Bits} {E F : Arcs} (hL : bitDecode L = some E)
    (hW : bitDecode W = some F) : raw L W = check E F := by
  unfold raw check
  congr 1
  · refine allF_decode hW fun p a hp => ?_
    obtain ⟨hu, hv⟩ := decode_pair_fields hp
    simp only [row, firstFrame_delimit, afterFrame_delimit, link_eq hL, arc_eq hW,
      Option.some.inj hu, Option.some.inj hv]
    congr 1
    refine allF_decode hW fun q b hq => ?_
    obtain ⟨hs, ht⟩ := decode_pair_fields hq
    simp only [joinRaw, firstFrame_delimit, afterFrame_delimit, link_eq hL,
      Option.some.inj hu, Option.some.inj hv, Option.some.inj hs, Option.some.inj ht, joins]
  · refine allF_decode hL fun e a he => ?_
    obtain ⟨hu, hv⟩ := decode_pair_fields he
    unfold coverRow
    refine anyF_decode hW fun p b hp => ?_
    obtain ⟨hs, ht⟩ := decode_pair_fields hp
    simp only [coverRaw, firstFrame_delimit, afterFrame_delimit, arc_eq hW,
      Option.some.inj hu, Option.some.inj hv, Option.some.inj hs, Option.some.inj ht, covers]

private def valid (N L : Bits) :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit L ++ N)) L

private theorem valid_iff {N L : Bits} {n : ℕ} {E : Arcs} (hN : bitDecode N = some n)
    (hL : bitDecode L = some E) : valid N L = true ↔ WellFormed (n, E) := by
  have h : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit N ++ (delimit L ++ N)) = some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hN, hL, Option.map_some]
  rw [valid, GraphColoring.Verification.gcCheck, h, hL]
  exact identity_colors

private def verify (q : Bits × Bits) :=
  (bitDecode (α := GraphSquareRootInstance) q.1).isSome &&
    (bitDecode (α := Arcs) q.2).isSome && valid (firstFrame q.1) (afterFrame q.1) &&
    raw (afterFrame q.1) q.2

private theorem verify_iff {x w : Bits} {n : ℕ} {E F : Arcs} (hx : bitDecode x = some (n, E))
    (hw : bitDecode w = some F) : verify (x, w) = true ↔ WellFormed (n, E) ∧ check E F = true := by
  obtain ⟨hN, hL⟩ := decode_pair_fields hx
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and, valid_iff hN hL,
    raw_eq hL hw]

private theorem polyArc {L u v : Bits → Bits} (hL : IsPolyTime L) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => arc (L s) (u s) (v s) := by
  unfold arc
  refine polyAnyF ?_ (polyPack hu hv) hL
  simp only [ends, Prod.ext_iff, Bool.decide_and]
  exact combine Bool.and (polyNatEq (polyFirstFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyFirstFrame)) (polyNatEq (polyFirstFrame.comp polyAfterFrame)
      (polyAfterFrame.comp polyAfterFrame))

private theorem polyLink {L u v : Bits → Bits} (hL : IsPolyTime L) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => link (L s) (u s) (v s) :=
  combine Bool.or (polyArc hL hu hv) (polyArc hL hv hu)

private theorem polyRaw {L W : Bits → Bits} (hL : IsPolyTime L) (hW : IsPolyTime W) :
    IsPolyTime fun s => raw (L s) (W s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := (f.comp a).comp f
  have v := (f.comp a).comp a
  have hj : IsPolyTime fun s => joinRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNotB (polyNatEq v (a.comp f))) (polyNatEq u (a.comp a)))
      (polyLink (f.comp f) u (a.comp a))
  have hr : IsPolyTime fun s => row (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyLink (f.comp f) (a.comp f) (a.comp a))
      (polyArc (f.comp a) (a.comp a) (a.comp f))) (polyAllF hj (polyPack (f.comp f) a) (f.comp a))
  have hc : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq u (a.comp f)) (combine Bool.or (polyNatEq (a.comp a) v)
      (polyArc (f.comp f) (a.comp a) v))
  have he : IsPolyTime fun s => coverRow (firstFrame s) (afterFrame s) :=
    polyAnyF hc (polyPack f a) f
  exact combine Bool.and (polyAllF hr (polyPack hL hW) hW) (polyAllF he hW hL)

open Cslib.Complexity.PolynomialEncoding.StreamScan in
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have n := x.comp polyFirstFrame
  have l := x.comp polyAfterFrame
  have dec := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have good := (polyPair (polyPack n (polyPack l n)) l).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have test := combine Bool.and (combine Bool.and (combine Bool.and
    (polyDecodable_prod polyDecodable_nat dec _ x) (dec _ w)) good) (polyRaw l w)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw test ?_
  rintro ⟨s, t⟩
  rw [show bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, valid]

/-- **GRAPH SQUARE ROOT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphSquareRoot_mem_NP :
    graphSquareRootDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 12 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GraphSquareRootInstance) x with
  | none => simp [graphSquareRootDec, hx, verify]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [graphSquareRootDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨F, hs, hc⟩ := complete hw hf
      exact ⟨bitEncode F, by simpa using short hx hs,
        (verify_iff hx (bitDecode_bitEncode F)).mpr ⟨hw, hc⟩⟩
    · rintro ⟨w, -, hv⟩
      cases h : bitDecode (α := Arcs) w with
      | none => simp [verify, h] at hv
      | some F =>
        obtain ⟨hw, hc⟩ := (verify_iff hx h).mp hv
        exact ⟨hw, sound hw hc⟩

end MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot
