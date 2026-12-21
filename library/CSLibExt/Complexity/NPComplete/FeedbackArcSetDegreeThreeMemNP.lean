/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackArcSetDegreeThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# FEEDBACK ARC SET with total degree at most three belongs to NP

The number of vertices is written in binary. Instead of giving the whole permutation, a
certificate lists exceptional arcs and assigns ranks just to the heads of arcs. For every
nonexceptional arc, some rank of its head must exceed every rank of its tail. Sorting by the
maximum rank (with a separate bottom value for unlisted vertices) recovers an ordering even
when the certificate gives conflicting ranks. Sorting is only used in the soundness proof.

The verifier compares binary numbers in nested loops over frames. It checks distinctness and
total degree by counting canonical arc codes and canonical endpoint codes, respectively, so
noncanonical encodings of the same number cannot evade the bounds.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetDegreeThree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open FeedbackArcSet (FeedbackArcSetInstance FeedbackArcSetFeasible)
open MinimumEquivalentDigraph (arcStep arcFinish closeBits endBits list_frames
  length_encode_list_le size_decodeNat_le)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Certificate := Pairs × Pairs

/-- Arc exceptions `F` and rank records `R` cover all arcs, with at most `K` exceptions. -/
private def Covers (E : Pairs) (K : ℕ) (F R : Pairs) : Prop :=
  F.length ≤ K ∧ ∀ e ∈ E, e ∈ F ∨
    ∃ r ∈ R, r.1 = e.2 ∧ ∀ s ∈ R, s.1 = e.1 → s.2 < r.2

/-- Sorting by one plus the greatest recorded rank (zero for absent vertices) makes every
backward arc exceptional. Distinctness of the input arcs then gives the bound. -/
private theorem sound {n K : ℕ} {E F R : Pairs} (hw : WellFormed (n, E, K))
    (hc : Covers E K F R) : FeedbackArcSetFeasible (n, E, K) := by
  let score (v : ℕ) (r : ℕ × ℕ) := if r.1 = v then r.2 + 1 else 0
  let rank (v : ℕ) := R.toFinset.sup (score v)
  let cmp (a b : ℕ) := decide (rank a ≤ rank b)
  let ord := (List.range n).mergeSort cmp
  have hp : ord.Perm (List.range n) := List.mergeSort_perm _ _
  have hs : ord.Pairwise (fun a b => cmp a b = true) :=
    List.pairwise_mergeSort (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) _
  have hm (v : ℕ) (hv : v < n) : ord.idxOf v < ord.length :=
    List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (List.mem_range.mpr hv))
  refine ⟨ord, hp, le_trans (List.Nodup.subperm (hw.1.1.filter _) ?_).length_le hc.1⟩
  intro e he
  obtain ⟨he, hb⟩ := List.mem_filter.mp he
  rcases hc.2 e he with h | ⟨r, hr, hhead, hrank⟩
  · exact h
  obtain ⟨hu, hv, -⟩ := hw.1.2 e he
  have hle := List.pairwise_iff_getElem.mp hs _ _ (hm _ hv) (hm _ hu) (of_decide_eq_true hb)
  simp only [cmp, List.getElem_idxOf, decide_eq_true_eq] at hle
  have ht : rank e.1 ≤ r.2 := by
    refine Finset.sup_le fun s hs' => ?_
    unfold score
    split
    · exact hrank s (List.mem_toFinset.mp hs') ‹_›
    · exact Nat.zero_le _
  have hh : score e.2 r ≤ rank e.2 := Finset.le_sup (f := score e.2) (List.mem_toFinset.mpr hr)
  simp only [score, hhead, ite_true] at hh
  exact absurd (hh.trans (hle.trans ht)) (Nat.not_succ_le_self _)

/-- One rank per head, and the backward arcs themselves, suffice. -/
private theorem complete {n K : ℕ} {E : Pairs} (hw : WellFormed (n, E, K))
    (hf : FeedbackArcSetFeasible (n, E, K)) :
    ∃ F R : Pairs, Covers E K F R ∧ F.length ≤ E.length ∧ R.length ≤ E.length ∧
      ∀ p ∈ F ++ R, p.1 ≤ n ∧ p.2 ≤ n := by
  obtain ⟨ord, hp, hb⟩ := hf
  let F := E.filter fun e => decide (ord.idxOf e.2 < ord.idxOf e.1)
  let R := E.map fun e => (e.2, ord.idxOf e.2)
  refine ⟨F, R, ⟨hb, fun e he => ?_⟩, List.filter_sublist.length_le, (List.length_map _).le,
    fun p h => ?_⟩
  · by_cases h : ord.idxOf e.2 < ord.idxOf e.1
    · exact Or.inl (List.mem_filter.mpr ⟨he, decide_eq_true h⟩)
    have hu : e.1 ∈ ord := hp.mem_iff.mpr (List.mem_range.mpr (hw.1.2 e he).1)
    have hne := mt (List.idxOf_inj hu).mp (hw.1.2 e he).2.2
    refine Or.inr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl, fun s hs hs' => ?_⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
    change a.2 = e.1 at hs'
    change ord.idxOf a.2 < ord.idxOf e.2
    rw [hs']
    omega
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨hu, hv, -⟩ := hw.1.2 p (List.mem_filter.mp h).1
      exact ⟨hu.le, hv.le⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact ⟨(hw.1.2 e he).2.1.le, List.idxOf_le_length.trans
        (hp.length_eq.trans List.length_range).le⟩

private theorem short {x : List Bool} {n K : ℕ} {E F R : Pairs}
    (hx : bitDecode x = some (n, E, K)) (hF : F.length ≤ E.length) (hR : R.length ≤ E.length)
    (hb : ∀ p ∈ F ++ R, p.1 ≤ n ∧ p.2 ≤ n) :
    (bitEncode (F, R)).length ≤ 32 * (x.length + 1) ^ 2 := by
  have he := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    rw [← (Option.some.inj hp : decodeNat p = n), List.length_append, length_delimit]
    have := size_decodeNat_le p
    omega
  have bound (L : Pairs) (hs : L ⊆ F ++ R) (hl : L.length ≤ E.length) :
      (bitEncode L).length ≤ x.length * (6 * x.length + 3) := by
    refine (length_encode_list_le L (3 * x.length + 1) ?_).trans
      (Nat.mul_le_mul (hl.trans he) (by omega))
    intro p hp
    have h₁ := (Nat.size_le_size (hb p (hs hp)).1).trans hn
    have h₂ := (Nat.size_le_size (hb p (hs hp)).2).trans hn
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hf := bound F (fun _ h => List.mem_append.mpr (.inl h)) hF
  have hr := bound R (fun _ h => List.mem_append.mpr (.inr h)) hR
  change (delimit (bitEncode F) ++ bitEncode R).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-! ### Counting endpoints -/

private abbrev Bits := List Bool

/-- A scan on individual payloads can be applied to all frames in polynomial time. -/
private theorem mapScan {Q : Type} [Finite Q] (step : Q → Bool → Q × Bits)
    (finish : Q → Bits) (q : Q) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ ps : List Bits,
      f (ps.map delimit).flatten = (ps.map fun p => delimit (scan step finish q p)).flatten :=
  ⟨_, FrameMap.polyFrameMap step finish q, FrameMap.frameMap_frames step finish q⟩

private def Degree (E : Pairs) : Prop :=
  ∀ v : ℕ, E.countP (fun e => e.2 = v) + E.countP (fun e => e.1 = v) ≤ 3

local notation "arcCodes" => FrameMap.frameMap arcStep arcFinish (false, false, none)

private theorem polyCanonArcs : IsPolyTime arcCodes := FrameMap.polyFrameMap _ _ _

/-- The arc transducer normalizes both fields of a pair. The pending final bit of either
field depends on the preceding bit only when no more payload bits remain. -/
private theorem normalized_pair {x : Bits} {e : ℕ × ℕ} (hx : bitDecode x = some e) :
    scan arcStep arcFinish (false, false, none) x = bitEncode e := by
  obtain ⟨a, b⟩ := e
  obtain ⟨p, q, rfl, ha, hb⟩ := decoded_pair_parts hx
  let finish (l : Option Bool) (s : Bits) := s ++ endBits (s.getLast?.or l)
  have canon (s : Bits) : finish none s = encodeNat (decodeNat s) := by
    rw [← normalizeNat_eq_encode_decode, normalizeNat]
    simp only [finish, Option.or_none]
    cases s.getLast? with
    | none => simp [endBits]
    | some v => cases v <;> simp [endBits]
  have second (t : Bits) (l : Option Bool) :
      scan arcStep arcFinish (true, false, l) t = finish l t := by
    induction t generalizing l with
    | nil => rfl
    | cons v t ih =>
      change v :: scan arcStep arcFinish (true, false, some v) t = _
      rw [ih]
      cases t <;> rfl
  have first (s : Bits) (l : Option Bool) :
      scan arcStep arcFinish (false, false, l) (delimit s ++ q) =
        delimit (finish l s) ++ finish none q := by
    induction s generalizing l with
    | nil =>
      have h : closeBits l = delimit (endBits l) := by
        cases l with
        | none => rfl
        | some v => cases v <;> rfl
      simp only [delimit, List.cons_append, List.nil_append, scan, arcStep, h, second]
      rfl
    | cons v s ih =>
      have h : finish l (v :: s) = v :: finish (some v) s := by cases s <;> rfl
      simp only [h, delimit, List.cons_append, scan, arcStep, List.nil_append, ih]
  rw [first, canon, canon, (Option.some.inj ha : decodeNat p = a),
    (Option.some.inj hb : decodeNat q = b)]
  rfl

private theorem normalized_frames {x : Bits} {E : Pairs} (hx : bitDecode x = some E) :
    arcCodes x = ((E.map bitEncode).map delimit).flatten := by
  obtain ⟨ps, rfl, hps⟩ := list_frames hx
  rw [FrameMap.frameMap_frames]
  suffices ps.map (scan arcStep arcFinish (false, false, none)) = E.map bitEncode by
    rw [← this, List.map_map, Function.comp_def]
  clear hx
  induction hps with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, normalized_pair h, ih]

/-- Counting canonical codes with a unary threshold tests a multiplicity bound, both for
arcs (threshold two) and vertices (threshold four). -/
private theorem counts {α : Type} [BitstringEncoding α] [BEq α] [LawfulBEq α]
    (L : List α) (u : Bits) (k : ℕ) (hu : u.length = k + 1) :
    FrameCount.countCheck false ((L.map bitEncode).map delimit).flatten u = true ↔
      ∀ v, L.count v ≤ k := by
  have hi : Function.Injective (bitEncode (α := α)) := fun a b h => by
    simpa only [bitDecode_bitEncode, Option.some.injEq] using congrArg (bitDecode (α := α)) h
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hi,
    List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, not_le, hu, Nat.lt_succ_iff]
  exact ⟨fun h v => by
    by_cases hv : v ∈ L
    · exact h v hv
    · simp [List.count_eq_zero_of_not_mem hv], fun h v _ => h v⟩

private theorem count_ends (E : Pairs) :
    FrameCount.countCheck false ((((E.map Prod.snd ++ E.map Prod.fst).map bitEncode).map
      delimit).flatten) [true, true, true, true] = true ↔ Degree E := by
  rw [counts _ _ 3 rfl]
  simp only [Degree, List.count_eq_countP, List.countP_append, List.countP_map]
  rfl

/-- Project both endpoints of each canonical arc and count them in a single list. -/
private theorem degreeTest : ∃ d : Bits → Bool, IsPolyTime d ∧
    ∀ {x : Bits} {E : Pairs}, bitDecode x = some E → (d x = true ↔ Degree E) := by
  have left : ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ ps : List Bits,
      f (ps.map delimit).flatten = (ps.map fun p => delimit (firstFrame p)).flatten := by
    unfold firstFrame
    exact mapScan _ _ _
  have right : ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ ps : List Bits,
      f (ps.map delimit).flatten = (ps.map fun p => delimit (afterFrame p)).flatten := by
    unfold afterFrame
    exact mapScan _ _ _
  obtain ⟨f, pf, hf⟩ := left
  obtain ⟨g, pg, hg⟩ := right
  refine ⟨fun x => FrameCount.countCheck false (g (arcCodes x) ++ f (arcCodes x))
    [true, true, true, true], (polyPair (polyAppend (polyCanonArcs.comp pg)
    (polyCanonArcs.comp pf)) (polyConst _)).comp (FrameCount.isPolyTime_countCheck false), ?_⟩
  intro x E hx
  dsimp only
  rw [normalized_frames hx, hf, hg, ← List.flatten_append]
  have hp (e : ℕ × ℕ) : bitEncode e = delimit (bitEncode e.1) ++ bitEncode e.2 := rfl
  simpa only [List.map_append, List.map_map, Function.comp_def, hp, firstFrame_delimit,
    afterFrame_delimit, List.flatten_append] using count_ends E

/-! ### Comparing ranks on the raw input -/

private def pair (p : Bits) := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem pair_eq {p : Bits} {a : ℕ × ℕ} (hp : bitDecode p = some a) : pair p = a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

-- The context contains the tail and the proposed rank of the head.
private def lower (c s : Bits) : Bool :=
  !decide ((pair s).1 = (pair c).1) || decide ((pair s).2 < (pair c).2)

-- The context contains the rank list and the arc.
private def witness (c r : Bits) : Bool :=
  decide ((pair r).1 = (pair (afterFrame c)).2) &&
    allF lower (delimit (firstFrame (afterFrame c)) ++ afterFrame r) (firstFrame c)

private def matchesArc (e f : Bits) : Bool :=
  decide ((pair f).1 = (pair e).1) && decide ((pair f).2 = (pair e).2)

private def covered (w e : Bits) : Bool :=
  anyF matchesArc e (firstFrame w) || anyF witness (delimit (afterFrame w) ++ e) (afterFrame w)

private theorem witness_eq {t e r : Bits} {R : Pairs} {a b : ℕ × ℕ}
    (ht : bitDecode t = some R) (he : bitDecode e = some a) (hr : bitDecode r = some b) :
    witness (delimit t ++ e) r = (decide (b.1 = a.2) &&
      R.all fun s => !decide (s.1 = a.1) || decide (s.2 < b.2)) := by
  simp only [witness, firstFrame_delimit, afterFrame_delimit, pair_eq hr, pair_eq he]
  congr 1
  apply allF_decode ht
  intro s c hs
  have hc : pair (delimit (firstFrame e) ++ afterFrame r) = (a.1, b.2) := by
    simp only [pair, firstFrame_delimit, afterFrame_delimit]
    rw [Option.some.inj (decode_pair_fields he).1, Option.some.inj (decode_pair_fields hr).2]
  rw [lower, pair_eq hs, hc]

private def passes (F R : Pairs) (a : ℕ × ℕ) : Bool :=
  F.contains a || R.any fun b => decide (b.1 = a.2) &&
    R.all fun s => !decide (s.1 = a.1) || decide (s.2 < b.2)

private theorem covered_eq {w e : Bits} {F R : Pairs} {a : ℕ × ℕ}
    (hw : bitDecode w = some (F, R)) (he : bitDecode e = some a) :
    covered w e = passes F R a := by
  obtain ⟨hF, hR⟩ := decode_pair_fields hw
  rw [covered, passes, anyF_decode hR (fun r b hr => witness_eq hR he hr), ← List.any_beq']
  congr 1
  apply anyF_decode hF
  intro f b hf
  rw [matchesArc, pair_eq hf, pair_eq he, Bool.eq_iff_iff, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq]
  exact Prod.ext_iff.symm

private def valid (N e : Bits) : Bool :=
  decide ((pair e).1 < decodeNat N) &&
    (decide ((pair e).2 < decodeNat N) && !decide ((pair e).1 = (pair e).2))

private def check (d : Bits → Bool) (x w : Bits) : Bool :=
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  (FrameCount.countCheck false (arcCodes E) [true, true] && allF valid (firstFrame x) E) &&
    (d E && (!K.isEmpty && (frameLt K E || frameCountEq K E))) &&
    (!frameLt K (firstFrame w) && allF covered w E)

private theorem check_iff {d : Bits → Bool}
    (hd : ∀ {z : Bits} {L : Pairs}, bitDecode z = some L → (d z = true ↔ Degree L))
    {x w : Bits} {n K : ℕ} {E F R : Pairs} (hx : bitDecode x = some (n, E, K))
    (hw : bitDecode w = some (F, R)) :
    check d x w = true ↔ WellFormed (n, E, K) ∧ Covers E K F R := by
  obtain ⟨hn, hp⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hp
  have hn' : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hk' : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hpos : (!(afterFrame (afterFrame x)).isEmpty) = true ↔ 0 < K := by
    rw [← hk', Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
    simp
  have hv := allF_decode (P := valid) (c := firstFrame x) hE
    (Q := fun e => decide (e.1 < n) && (decide (e.2 < n) && !decide (e.1 = e.2)))
    (fun e a he => by rw [valid, pair_eq he, hn'])
  unfold check
  dsimp only
  have hnd : FrameCount.countCheck false (arcCodes (firstFrame (afterFrame x)))
      [true, true] = decide E.Nodup := by
    rw [normalized_frames hE, Bool.eq_iff_iff, counts _ _ 1 rfl, decide_eq_true_iff,
      List.nodup_iff_count_le_one]
  rw [hnd, hv, frameLt_decode hE, frameCountEq_decode hE,
    frameLt_decode (decode_pair_fields hw).1, hk',
    allF_decode hE (fun e a he => covered_eq hw he)]
  have hle : K < E.length ∨ E.length = K ↔ K ≤ E.length := by omega
  simp only [Bool.and_eq_true, hd hE, hpos, Bool.or_eq_true, decide_eq_true_eq, hle,
    List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, WellFormed,
    FeedbackArcSet.WellFormed, Covers, passes, List.contains_iff_mem, List.any_eq_true,
    ← imp_iff_not_or, Degree, ne_eq, and_assoc]

private def verify (d : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := FeedbackArcSetInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && check d q.1 q.2

/-! ### Polynomial running time -/

private theorem polyCovered : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hl : IsPolyTime fun s => lower (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (a.comp f) (f.comp f))) (polyNatLt (a.comp a) (f.comp a))
  have hw : IsPolyTime fun s => witness (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (a.comp f) ((f.comp a).comp a))
      (polyAllF hl (polyPack ((f.comp a).comp f) (a.comp a)) (f.comp f))
  have hm : IsPolyTime fun s => matchesArc (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (a.comp f) (f.comp f)) (polyNatEq (a.comp a) (f.comp a))
  exact combine Bool.or (polyAnyF hm a (f.comp f)) (polyAnyF hw (polyPack (f.comp a) a) (f.comp a))

private theorem polyCheck {d : Bits → Bool} (hd : IsPolyTime d)
    {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => check d (X s) (W s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hv : IsPolyTime fun s => valid (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (a.comp f) f) (combine Bool.and (polyNatLt (a.comp a) f)
      (polyNotB (polyNatEq (a.comp f) (a.comp a))))
  have he := (hx.comp a).comp f
  have hk := (hx.comp a).comp a
  have hnd := (polyPair (he.comp polyCanonArcs) (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and
    (combine Bool.and hnd (polyAllF hv (hx.comp f) he))
    (combine Bool.and (he.comp hd) (combine Bool.and (polyNotB (hk.comp polyIsEmpty))
      (combine Bool.or (polyFrameLt hk he) (polyFrameCountEq hk he)))))
    (combine Bool.and (polyNotB (polyFrameLt hk (hw.comp f))) (polyAllF polyCovered hw he))

private theorem polyVerify {d : Bits → Bool} (hd : IsPolyTime d) : IsPolyTime (verify d) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp : PolyDecodable Pairs :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp polyDecodable_nat)
  have hc := polyDecodable_prod hp hp
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyCheck hd hx hw)) ?_
  rintro ⟨x, w⟩
  have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **FEEDBACK ARC SET with total degree at most 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackArcSetDegreeThree_mem_NP :
    feedbackArcSetDegreeThreeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨d, hd, hspec⟩ := degreeTest
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify d, polyVerify hd, fun x => ?_⟩
  cases hx : bitDecode (α := FeedbackArcSetInstance) x with
  | none => simp [feedbackArcSetDegreeThreeDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [feedbackArcSetDegreeThreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨F, R, hc, hF, hR, hb⟩ := complete hw hf
      refine ⟨bitEncode (F, R), by simpa using short hx hF hR hb, ?_⟩
      have hh := (check_iff hspec hx (bitDecode_bitEncode (F, R))).mpr ⟨hw, hc⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and, hh]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨F, R⟩ := c
        simp only [verify, Bool.and_eq_true] at hv
        obtain ⟨hi, hc⟩ := (check_iff hspec hx hw).mp hv.2
        exact ⟨hi, sound hi hc⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetDegreeThree
