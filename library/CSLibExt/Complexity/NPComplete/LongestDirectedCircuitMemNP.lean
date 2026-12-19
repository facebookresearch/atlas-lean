/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LongestDirectedCircuitDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# LONGEST DIRECTED CIRCUIT belongs to NP

A certificate lists the vertices of the circuit, each paired with the weight still to travel
from that vertex, including the closing arc. The verifier reads this list in lockstep with
its tail followed by the starting vertex paired with zero. It looks up each arc in the input
and checks one binary addition per step. The certificate has at most as many entries as there
are arcs, even when the binary vertex count is much larger than the input length.

A finite-state scan extracts canonical keys for the two distinctness checks: the first two
fields of each arc and the first field of each certificate entry. Thus two representations of
the same number cannot conceal a repeated arc or vertex.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LongestDirectedCircuit

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Algorithms.Lean DirectedAdjacency TopologicalSort
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)

private abbrev Arc := ℕ × ℕ × ℕ
private abbrev Entry := ℕ × ℕ
private abbrev Bits := List Bool

private def endpoints (a : Arc) := (a.1, a.2.1)

private def step (E : List Arc) (e f : Entry) : Bool :=
  E.any fun a => decide (a.1 = e.1) && decide (a.2.1 = f.1) && decide (a.2.2 + f.2 = e.2)

private def links (E : List Arc) (r : ℕ) (e : Entry) (C : List Entry) : Bool :=
  ((e :: C).zip (C ++ [(r, 0)])).all fun p => step E p.1 p.2

private theorem links_cons {E : List Arc} {r : ℕ} {e f : Entry} {C : List Entry} :
    links E r e (f :: C) = true ↔ step E e f = true ∧ links E r f C = true := by
  simp [links]

private theorem links_nil {E : List Arc} {r : ℕ} {e : Entry} :
    links E r e [] = true ↔ step E e (r, 0) = true := by
  simp [links]

private theorem step_iff {E : List Arc} {e f : Entry} : step E e f = true ↔
    ∃ w, (e.1, f.1, w) ∈ E ∧ w + f.2 = e.2 := by
  simp only [step, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u, v, w⟩, h, ⟨rfl, rfl⟩, hw⟩
    exact ⟨w, h, hw⟩
  · rintro ⟨w, h, hw⟩
    exact ⟨_, h, ⟨rfl, rfl⟩, hw⟩

variable {i : LongestDirectedCircuitInstance}

private theorem edge_iff {u v : Fin i.1} :
    (Graph i).Edge u v ↔ ∃ w, (u.val, v.val, w) ∈ i.2.1 := by
  simp [Edge, Graph, List.mem_map]

-- On a well-formed input, the first match used by `arcLength` is the only match.
private theorem weight_eq (hw : WellFormed i) {u v : Fin i.1} {w : ℕ}
    (h : (u.val, v.val, w) ∈ i.2.1) : arcLength i u v = w := by
  unfold arcLength
  cases hf : i.2.1.find? (fun a => decide (a.1 = u.val ∧ a.2.1 = v.val)) with
  | none => exact absurd (by simp) (List.find?_eq_none.mp hf _ h)
  | some a =>
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    have ha := List.inj_on_of_nodup_map hw.1 (List.mem_of_find?_eq_some hf) h
      (Prod.ext hp.1 hp.2)
    rw [ha]; rfl

private theorem read_links (hw : WellFormed i) (r : Fin i.1) {e : Entry} {C : List Entry}
    (h : links i.2.1 r.val e C = true) :
    ∃ (u : Fin i.1) (vs : List (Fin i.1)), e.1 = u.val ∧ C.map Prod.fst = vs.map Fin.val ∧
      (u :: vs ++ [r]).IsChain (Graph i).Edge ∧
      e.2 = pathWeight (arcLength i) (u :: vs ++ [r]) := by
  induction C generalizing e with
  | nil =>
    obtain ⟨w, ha, hs⟩ := step_iff.mp (links_nil.mp h)
    let u : Fin i.1 := ⟨e.1, (hw.2.1 _ ha).1⟩
    refine ⟨u, [], rfl, rfl, ?_, ?_⟩
    · exact List.isChain_cons_cons.mpr ⟨edge_iff.mpr ⟨w, ha⟩, .singleton _⟩
    · change e.2 = arcLength i u r + 0
      rw [weight_eq hw ha]; exact hs.symm
  | cons f C ih =>
    obtain ⟨he, ht⟩ := links_cons.mp h
    obtain ⟨v, vs, hv, hm, hc, hs⟩ := ih ht
    obtain ⟨w, ha, hw'⟩ := step_iff.mp he
    rw [hv] at ha
    let u : Fin i.1 := ⟨e.1, (hw.2.1 _ ha).1⟩
    refine ⟨u, v :: vs, rfl, by simp [hv, hm], ?_, ?_⟩
    · exact List.isChain_cons_cons.mpr ⟨edge_iff.mpr ⟨w, ha⟩, hc⟩
    · change e.2 = arcLength i u v + pathWeight (arcLength i) (v :: vs ++ [r])
      rw [weight_eq hw ha, ← hs, hw']

private theorem write_links (hw : WellFormed i) (r u : Fin i.1) (vs : List (Fin i.1))
    (h : (u :: vs ++ [r]).IsChain (Graph i).Edge) :
    ∃ C : List Entry, C.map Prod.fst = vs.map Fin.val ∧
      links i.2.1 r.val (u.val, pathWeight (arcLength i) (u :: vs ++ [r])) C = true := by
  induction vs generalizing u with
  | nil =>
    obtain ⟨w, ha⟩ := edge_iff.mp (List.isChain_cons_cons.mp h).1
    refine ⟨[], rfl, links_nil.mpr (step_iff.mpr ⟨w, ha, ?_⟩)⟩
    change w + 0 = arcLength i u r + 0
    rw [weight_eq hw ha]
  | cons v vs ih =>
    obtain ⟨hu, ht⟩ := List.isChain_cons_cons.mp h
    obtain ⟨w, ha⟩ := edge_iff.mp hu
    obtain ⟨C, hm, hc⟩ := ih v ht
    refine ⟨(v.val, pathWeight (arcLength i) (v :: vs ++ [r])) :: C, by simp [hm],
      links_cons.mpr ⟨step_iff.mpr ⟨w, ha, ?_⟩, hc⟩⟩
    rw [← weight_eq hw (u := u) (v := v) ha]
    rfl

private def valid (i : LongestDirectedCircuitInstance) : List Entry → Prop
  | [] => False
  | e :: C => ((e :: C).map Prod.fst).Nodup ∧ i.2.2 ≤ e.2 ∧ links i.2.1 e.1 e C = true

private theorem valid_iff (hw : WellFormed i) :
    (∃ C, valid i C) ↔ LongestDirectedCircuitFeasible i := by
  constructor
  · rintro ⟨_ | ⟨⟨a, s⟩, C⟩, h⟩
    · exact False.elim h
    obtain ⟨hnd, hk, hl⟩ := h
    have ha : a < i.1 := by
      cases C with
      | nil => exact (hw.2.1 _ (step_iff.mp (links_nil.mp hl)).choose_spec.1).1
      | cons f C => exact (hw.2.1 _ (step_iff.mp (links_cons.mp hl).1).choose_spec.1).1
    let r : Fin i.1 := ⟨a, ha⟩
    obtain ⟨u, vs, hu, hm, hc, hs⟩ := read_links hw r hl
    have : u = r := Fin.ext hu.symm
    subst u
    refine ⟨r :: vs, (directedCycleIn_iff ..).mpr ⟨by simp, ?_, hc.left_of_append,
      hc.rel_getLast_head_of_append (by simp) (by simp), fun v _ => List.mem_finRange v⟩, ?_⟩
    · apply List.Nodup.of_map Fin.val
      rw [List.map_cons, ← hm]
      exact hnd
    · exact hk.trans hs.le
  · rintro ⟨c, hc, hk⟩
    obtain ⟨hne, hnd, hchain, hclose, -⟩ := (directedCycleIn_iff ..).mp hc
    obtain ⟨r, vs, rfl⟩ := List.exists_cons_of_ne_nil hne
    have h : ((r :: vs) ++ [r]).IsChain (Graph i).Edge := by
      apply List.isChain_append.mpr
      refine ⟨hchain, .singleton _, ?_⟩
      simpa [List.getLast?_eq_some_getLast hne] using hclose
    obtain ⟨C, hm, hl⟩ := write_links hw r r vs h
    refine ⟨(r.val, pathWeight (arcLength i) (r :: vs ++ [r])) :: C, ?_, hk, hl⟩
    rw [List.map_cons, hm]
    exact hnd.map Fin.val_injective

/-! ### Certificate length -/

-- Every entry uses an arc source. Its remaining weight is bounded by the number of
-- entries times a bound on one arc length.
private theorem links_bound {E : List Arc} {r m : ℕ} (hb : ∀ a ∈ E, a.2.2 ≤ m)
    {e : Entry} {C : List Entry} (h : links E r e C = true) :
    ∀ f ∈ e :: C, f.1 ∈ E.map Prod.fst ∧ f.2 ≤ (e :: C).length * m := by
  induction C generalizing e with
  | nil =>
    obtain ⟨w, ha, hs⟩ := step_iff.mp (links_nil.mp h)
    simp only [List.mem_singleton, forall_eq, List.length_singleton, one_mul]
    exact ⟨List.mem_map_of_mem ha, hs ▸ hb _ ha⟩
  | cons f C ih =>
    obtain ⟨he, ht⟩ := links_cons.mp h
    obtain ⟨w, ha, hs⟩ := step_iff.mp he
    rw [List.length_cons, Nat.succ_mul]
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · have hw : w ≤ m := hb _ ha
      have := (ih ht f List.mem_cons_self).2
      exact ⟨List.mem_map_of_mem ha, by omega⟩
    · exact ⟨(ih ht g hg).1, (ih ht g hg).2.trans (Nat.le_add_right _ _)⟩

private theorem size_decodeNat_le (x : Bits) : (decodeNat x).size ≤ x.length + 1 := by
  simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
    length_normalizeNat_le x

private theorem entry_bound (m : ℕ) (C : List Entry) (h : ∀ e ∈ C, (bitEncode e).length ≤ m) :
    (bitEncode C).length ≤ C.length * (2 * m + 1) := by
  change ((C.map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (2 * m + 1) ?_).trans (by simp)
  intro n hn
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hn
  obtain ⟨e, he, rfl⟩ := hn
  rw [length_delimit]
  have := h e he
  omega

private theorem short {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    {C : List Entry} (hc : valid i C) :
    (bitEncode C).length ≤ x.length * (8 * x.length + 7) := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  have hE := (decode_pair_fields hrest).1
  have hn' := size_decodeNat_le (firstFrame x)
  rw [Option.some.inj hn] at hn'
  have hf := length_frames x
  have hf' := length_frames (afterFrame x)
  have hs := sum_le_of_decode (fun a : Arc => a.2.2.size) (by
    rintro b ⟨u, v, w⟩ h
    obtain ⟨p, t, rfl, -, ht⟩ := decoded_pair_parts h
    obtain ⟨q, z, rfl, -, hz⟩ := decoded_pair_parts ht
    have := size_decodeNat_le z
    rw [Option.some.inj hz] at this
    simp only [List.length_append, length_delimit]
    omega) hE
  have hb : ∀ a ∈ E, a.2.2 ≤ 2 ^ x.length := by
    intro a ha
    have := (List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : Arc => a.2.2.size) ha)).trans hs
    exact (Nat.size_le.mp (show a.2.2.size ≤ x.length by omega)).le
  cases C with
  | nil => exact False.elim hc
  | cons e C =>
    obtain ⟨hd, -, hl⟩ := hc
    have hb' := links_bound hb hl
    have hsub : (e :: C).map Prod.fst ⊆ E.map Prod.fst := by
      intro u hu
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
      exact (hb' f hf).1
    have hlen : (e :: C).length ≤ x.length := by
      have := (hd.subperm hsub).length_le
      simp only [List.length_map] at this
      exact this.trans (decoded_middle_list_length_le hx)
    refine (entry_bound (4 * x.length + 3) _ ?_).trans
      (Nat.mul_le_mul hlen (by omega))
    rintro ⟨u, s⟩ hu
    obtain ⟨hsrc, hsum⟩ := hb' _ hu
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hsrc
    have hu' : u < n := lt_of_eq_of_lt he.symm (hw.2.1 a ha).1
    have := Nat.size_le_size hu'.le
    have hsum' : s.size ≤ 2 * x.length := by
      apply Nat.size_le.mpr
      rw [two_mul, pow_add]
      exact lt_of_le_of_lt hsum (Nat.mul_lt_mul_of_pos_right
        (hlen.trans_lt Nat.lt_two_pow_self) (by positivity))
    change (delimit (bitEncode u) ++ bitEncode s).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega

/-! ### Distinct keys on raw frames -/

-- `none` ignores the rest of the entry. An active state records whether a second field
-- follows, whether the next bit is payload, and the most recent payload bit.
private abbrev State := Option (Bool × Bool × Option Bool)

private def start (two : Bool) : State := some (two, false, none)

private def keyStep : State → Bool → State × Bits
  | none, _ => (none, [])
  | some (t, true, _), b => (some (t, false, some b), [true, b])
  | some (t, false, l), true => (some (t, true, l), [])
  | some (t, false, l), false =>
    (if t then start false else none, delimit (if l = some false then [true] else []))

private abbrev keyScan := scan keyStep (fun _ => [])

private theorem keyScan_done (r : Bits) : keyScan none r = [] := by
  induction r <;> simp_all [keyScan, scan, keyStep]

private theorem keyScan_field (t : Bool) (p r : Bits) :
    keyScan (start t) (delimit p ++ r) = delimit (bitEncode (decodeNat p)) ++
      keyScan (if t then start false else none) r := by
  have aux (l : Option Bool) : keyScan (some (t, false, l)) (delimit p ++ r) =
      delimit (p ++ if p.getLast?.or l = some false then [true] else []) ++
        keyScan (if t then start false else none) r := by
    induction p generalizing l with
    | nil => rfl
    | cons b p ih =>
      simp only [keyScan, delimit, List.cons_append, scan, keyStep, List.nil_append,
        List.getLast?_cons, Option.some_or] at ih ⊢
      rw [ih, Option.or_some]
  rw [start, aux, Option.or_none, BinaryNatEncoding.bitEncode_nat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  unfold Cslib.Complexity.FramedCNF.normalizeNat
  split <;> simp

private def distinct (t : Bool) (x : Bits) : Bool :=
  FrameCount.countCheck false (frameMap keyStep (fun _ => []) (start t) x) [true, true]

private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : Bits} {as : List α}
    (hx : bitDecode x = some as) : ∃ ps : List Bits, x = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at hx
  cases h : undelimitBlocks x with
  | none => simp [h] at hx
  | some ps =>
    refine ⟨ps, blocks_decode_sound h, List.mapM_eq_some_iff_forall₂.mp ?_⟩
    simpa [h] using hx

private theorem distinct_iff {α β : Type} [BitstringEncoding α] (t : Bool) (key : α → β)
    (code : β → Bits) (hinj : Function.Injective code)
    (hs : ∀ p a, bitDecode p = some a → keyScan (start t) p = code (key a))
    {x : Bits} {as : List α} (hx : bitDecode x = some as) :
    distinct t x = true ↔ (as.map key).Nodup := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode hx
  have hm : (ps.map fun p => delimit (keyScan (start t) p)) =
      ((as.map key).map code).map delimit := by
    clear hx
    induction hf with
    | nil => rfl
    | cons h _ ih => simp [hs _ _ h, ih]
  unfold distinct
  rw [frameMap_frames, hm, FrameCount.countCheck, undelimitBlocks_flatten_delimit,
    ← List.nodup_map_iff hinj, List.nodup_iff_count_eq_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  have := List.count_pos_iff.mpr hb
  omega

private theorem distinct_arcs {x : Bits} {E : List Arc} (hx : bitDecode x = some E) :
    distinct true x = true ↔ (E.map endpoints).Nodup := by
  apply distinct_iff true endpoints (fun p => bitEncode [p.1, p.2]) _ _ hx
  · intro a b h
    have := congrArg (bitDecode (α := List ℕ)) h
    simpa [Prod.ext_iff] using this
  · rintro p ⟨u, v, w⟩ h
    obtain ⟨a, r, rfl, ha, hr⟩ := decoded_pair_parts h
    obtain ⟨b, z, rfl, hb, -⟩ := decoded_pair_parts hr
    simp only [keyScan_field, ite_true, Bool.false_eq_true, ite_false, keyScan_done,
      Option.some.inj ha, Option.some.inj hb]
    rfl

private theorem distinct_entries {w : Bits} {C : List Entry} (hw : bitDecode w = some C) :
    distinct false w = true ↔ (C.map Prod.fst).Nodup := by
  apply distinct_iff false Prod.fst (fun u => bitEncode [u]) _ _ hw
  · intro a b h
    simpa using congrArg (bitDecode (α := List ℕ)) h
  · rintro p ⟨u, s⟩ h
    obtain ⟨a, r, rfl, ha, -⟩ := decoded_pair_parts h
    simp only [keyScan_field, Bool.false_eq_true, ite_false, keyScan_done, Option.some.inj ha]
    rfl

/-! ### The verifier on bit strings -/

private def arcOk (n a : Bits) : Bool :=
  decide (decodeNat (firstFrame a) < decodeNat n) &&
    decide (decodeNat (firstFrame (afterFrame a)) < decodeNat n) &&
    !decide (decodeNat (firstFrame a) = decodeNat (firstFrame (afterFrame a))) &&
    !(afterFrame (afterFrame a)).isEmpty

private def checkInput (x : Bits) : Bool :=
  distinct true (firstFrame (afterFrame x)) &&
    allF arcOk (firstFrame x) (firstFrame (afterFrame x)) && !(afterFrame (afterFrame x)).isEmpty

-- The context `p` packs two consecutive entries. A matching arc must account for their
-- difference in remaining weight.
private def matchesArc (p a : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame (firstFrame p))) &&
    decide (decodeNat (firstFrame (afterFrame a)) = decodeNat (firstFrame (afterFrame p))) &&
    decide (decodeNat (afterFrame (afterFrame a)) + decodeNat (afterFrame (afterFrame p)) =
      decodeNat (afterFrame (firstFrame p)))

private def stepRaw (E e f : Bits) := anyF matchesArc (delimit e ++ f) E

private def shift (w : Bits) := afterFrame w ++ delimit (delimit (firstFrame (firstFrame w)))

private def checkCert (x w : Bits) : Bool :=
  distinct false w &&
    !decide (decodeNat (afterFrame (firstFrame w)) < decodeNat (afterFrame (afterFrame x))) &&
    all2 stepRaw (firstFrame (afterFrame x)) w (shift w)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := LongestDirectedCircuitInstance) q.1).isSome &&
    (bitDecode (α := List Entry) q.2).isSome && checkInput q.1 && checkCert q.1 q.2

private theorem positive_iff (p : Bits) : (!p.isEmpty) = true ↔ 0 < decodeNat p := by
  rw [Nat.pos_iff_ne_zero, Ne, decodeNat_eq_zero_iff]
  simp

private theorem checkInput_iff {x : Bits} (hx : bitDecode x = some i) :
    checkInput x = true ↔ WellFormed i := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨hE, hk⟩ := decode_pair_fields hr
  have h : allF arcOk (firstFrame x) (firstFrame (afterFrame x)) =
      E.all fun a => decide (a.1 < n ∧ a.2.1 < n ∧ a.1 ≠ a.2.1 ∧ 0 < a.2.2) := by
    refine allF_decode hE ?_
    rintro a ⟨u, v, w⟩ ha
    obtain ⟨hu, ht⟩ := decode_pair_fields ha
    obtain ⟨hv, hw⟩ := decode_pair_fields ht
    rw [Bool.eq_iff_iff]
    simp only [arcOk, Bool.and_eq_true, positive_iff, Option.some.inj hn, Option.some.inj hu,
      Option.some.inj hv, Option.some.inj hw, decide_eq_true_eq, and_assoc, ne_eq]
    simp
  simp only [checkInput, Bool.and_eq_true, distinct_arcs hE, h, positive_iff, Option.some.inj hk,
    List.all_eq_true, decide_eq_true_eq, and_assoc, WellFormed]
  rfl

private theorem stepRaw_eq {z e f : Bits} {E : List Arc} {a b : Entry}
    (hz : bitDecode z = some E) (he : bitDecode e = some a) (hf : bitDecode f = some b) :
    stepRaw z e f = step E a b := by
  obtain ⟨u, s⟩ := a
  obtain ⟨v, t⟩ := b
  obtain ⟨hu, hs⟩ := decode_pair_fields he
  obtain ⟨hv, ht⟩ := decode_pair_fields hf
  refine anyF_decode hz ?_
  rintro q ⟨i, j, w⟩ hq
  obtain ⟨hi, hr⟩ := decode_pair_fields hq
  obtain ⟨hj, hw⟩ := decode_pair_fields hr
  simp only [matchesArc, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu,
    Option.some.inj hv, Option.some.inj hs, Option.some.inj ht, Option.some.inj hi,
    Option.some.inj hj, Option.some.inj hw]

private theorem checkCert_iff {x w : Bits} {C : List Entry} (hx : bitDecode x = some i)
    (hw : bitDecode w = some C) : checkCert x w = true ↔ valid i C := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨hE, hk⟩ := decode_pair_fields (decode_pair_fields hx).2
  obtain ⟨ps, rfl, hps⟩ := frames_of_decode hw
  cases hps with
  | nil =>
    have h : all2 stepRaw (firstFrame (afterFrame x)) [] (shift []) = false := by
      simpa [shift] using all2_frames stepRaw (firstFrame (afterFrame x)) [] [delimit []]
    simp [checkCert, valid, h]
  | @cons p e ps C hp ht =>
    obtain ⟨u, s⟩ := e
    obtain ⟨hu, hs⟩ := decode_pair_fields hp
    have hlast : bitDecode (delimit (firstFrame p)) = some (u, (0 : ℕ)) := by
      rw [← Option.some.inj hu]
      rw [← List.append_nil (delimit (firstFrame p))]
      change (match undelimit (delimit (firstFrame p) ++ []) with
        | none => none
        | some (a, b) => some (decodeNat a, decodeNat b)) = _
      rw [undelimit_delimit]
      rfl
    have hshift : bitDecode (shift ((p :: ps).map delimit).flatten) = some (C ++ [(u, 0)]) := by
      have he : shift ((p :: ps).map delimit).flatten =
          ((ps ++ [delimit (firstFrame p)]).map delimit).flatten := by simp [shift]
      rw [he]
      change (undelimitBlocks _).bind (List.mapM bitDecode) = _
      rw [undelimitBlocks_flatten_delimit, Option.bind_some]
      exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append ht (.cons hlast .nil))
    have hsteps := all2_decode (P := stepRaw) (Q := step E) (c := firstFrame (afterFrame x))
      hw hshift (fun _ _ _ _ he hf => stepRaw_eq hE he hf)
    unfold checkCert
    rw [hsteps, Bool.and_eq_true, Bool.and_eq_true, distinct_entries hw]
    simp [valid, links, Option.some.inj hs, Option.some.inj hk, and_assoc]

/-! ### Polynomial running time -/

private theorem polyDistinct (t : Bool) {g : Bits → Bits} (hg : IsPolyTime g) :
    IsPolyTime fun s => distinct t (g s) :=
  (polyPair (hg.comp (polyFrameMap keyStep (fun _ => []) (start t)))
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)

private theorem polyInput {X : Bits → Bits} (hx : IsPolyTime X) :
    IsPolyTime fun s => checkInput (X s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have U := A.comp F
  have V := (A.comp A).comp F
  have ha : IsPolyTime fun s => arcOk (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt U F) (polyNatLt V F))
      (polyNotB (polyNatEq U V))) (polyNotB (((A.comp A).comp A).comp polyIsEmpty))
  have E := (hx.comp A).comp F
  exact combine Bool.and (combine Bool.and (polyDistinct true E) (polyAllF ha (hx.comp F) E))
    (polyNotB (((hx.comp A).comp A).comp polyIsEmpty))

-- Select both summands in a two-item SUBSET-SUM instance, normalizing all three payloads.
open Cslib.Complexity.Karp in
private theorem polyNatAdd {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) : IsPolyTime fun x =>
      decide (decodeNat (a x) + decodeNat (b x) = decodeNat (c x)) := by
  have hm : IsPolyTime fun x => encodeSS [decodeNat (a x), decodeNat (b x)] (decodeNat (c x)) := by
    simp only [encodeSS, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← normalizeNat_eq_encode_decode]
    have h := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
    exact polyPack (hc.comp h) (polyPack (ha.comp h) ((hb.comp h).comp polyDelimit))
  have mask := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true]
  convert (polyPair hm mask).comp isPolyTime_ssCheck using 2 with x
  rw [Bool.eq_iff_iff]
  simp [SSVerify.ssCheck_encode, SSVerify.pick]

private theorem polyCert {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkCert (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have e := F.comp F
  have f := F.comp A
  have a := A.comp A
  have hm : IsPolyTime fun s => matchesArc (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq (A.comp F) (e.comp F))
      (polyNatEq (a.comp F) (f.comp F))) (polyNatAdd (a.comp A) (f.comp A) (e.comp A))
  have hs : IsPolyTime fun s =>
      stepRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAnyF hm (polyPack (A.comp F) a) F
  have hshift : IsPolyTime fun s => shift (W s) :=
    polyAppend (hw.comp A) (((hw.comp e).comp polyDelimit).comp polyDelimit)
  exact combine Bool.and (combine Bool.and (polyDistinct false hw)
    (polyNotB (polyNatLt (hw.comp f) (hx.comp a))))
    (polyAll2 hs ((hx.comp A).comp F) hw hshift)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp : PolyDecodable Entry := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable LongestDirectedCircuitInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat hp)) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and
    (combine Bool.and (hi _ hx) (polyDecodable_list hp _ hw)) (polyInput hx)) (polyCert hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **LONGEST DIRECTED CIRCUIT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem longestDirectedCircuit_mem_NP :
    longestDirectedCircuitDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 8 * Polynomial.X + Polynomial.C 7), verify,
    polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := LongestDirectedCircuitInstance) x with
  | none => simp [longestDirectedCircuitDec, hx, verify]
  | some i =>
    simp only [longestDirectedCircuitDec, hx, decide_eq_true_eq, verify, Option.isSome_some,
      Bool.true_and, Bool.and_eq_true, checkInput_iff hx, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, hc⟩ := (valid_iff hw).mpr hf
      refine ⟨bitEncode C, short hx hw hc, ⟨?_, hw⟩, ?_⟩
      · simp
      · exact (checkCert_iff hx (bitDecode_bitEncode C)).mpr hc
    · rintro ⟨w, -, ⟨hd, hw⟩, hc⟩
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hd
      exact ⟨hw, (valid_iff hw).mp ⟨C, (checkCert_iff hx hC).mp hc⟩⟩

end MetaMathlibExt.Complexity.NPComplete.LongestDirectedCircuit
