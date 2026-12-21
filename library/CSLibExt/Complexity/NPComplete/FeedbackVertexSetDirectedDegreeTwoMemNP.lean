/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Combinatorics.Digraph.FiniteDAG
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Order.Fin.Basic

/-!
# Feedback vertex set on digraphs of in- and out-degree at most two belongs to NP

Delete just the arcs **leaving** a chosen vertex. This breaks the same closed walks as
vertex deletion. A topological order of the resulting digraph need only be recorded at
arc tails: for each surviving arc the verifier asks for a rank at its tail strictly below
all recorded ranks at its head. Along a surviving cycle the minimum ranks would increase
strictly back to the starting vertex. Sinks need no rank.

The certificate also supplies canonical copies of the arcs and of their two projections.
The verifier checks them frame by frame against the input before using frame multiplicities
for simplicity and the degree bounds. Thus alternate binary spellings of a vertex do not
split its count. All five lists have short witnesses even for exponentially many isolated
vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Bits := List Bool

/-! ### Sparse ranks -/

private def Covered (D : List ℕ) (R : Edges) (e : ℕ × ℕ) : Prop :=
  e.1 ∈ D ∨ ∃ a ∈ R, a.1 = e.1 ∧ ∀ b ∈ R, b.1 = e.2 → a.2 < b.2

private theorem feasible_of_ranks {i : FeedbackVertexSetDirectedInstance} {D : List ℕ}
    {R : Edges} (hd : D.length ≤ i.2.2) (hr : ∀ e ∈ i.2.1, Covered D R e) :
    FeedbackVertexSetDirectedFeasible i := by
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∈ D
  have mem (v : Fin i.1) : v ∈ S ↔ v.val ∈ D := by simp [S]
  refine ⟨S, ?_, ?_⟩
  · exact (Finset.card_le_card_of_injOn Fin.val
      (fun v hv => List.mem_toFinset.mpr ((mem v).mp hv)) Fin.val_injective.injOn).trans
      ((List.toFinset_card_le D).trans hd)
  intro m f hc
  by_contra! avoid
  have step (j : Fin (m + 1)) : ∃ a ∈ R, a.1 = (f j.castSucc).val ∧
      ∀ b ∈ R, b.1 = (f j.succ).val → a.2 < b.2 :=
    (hr _ (hc.2 j)).resolve_left (fun h => avoid _ ((mem _).mpr h))
  let ranks (v : Fin i.1) : Set ℕ := {r | (v.val, r) ∈ R}
  have present (j : Fin (m + 2)) : (ranks (f j)).Nonempty := by
    have atTail (k : Fin (m + 1)) : (ranks (f k.castSucc)).Nonempty := by
      obtain ⟨a, ha, he, _⟩ := step k
      exact ⟨a.2, by change (_, _) ∈ R; rw [← he]; exact ha⟩
    induction j using Fin.lastCases with
    | last => rw [← hc.1]; exact atTail 0
    | cast k => exact atTail k
  have inc : StrictMono fun j => sInf (ranks (f j)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    obtain ⟨a, ha, he, hlt⟩ := step j
    have hmem : a.2 ∈ ranks (f j.castSucc) := by
      change (_, _) ∈ R
      rw [← he]
      exact ha
    exact (Nat.sInf_le hmem).trans_lt (hlt (_, _) (Nat.sInf_mem (present j.succ)) rfl)
  have h := inc (show (0 : Fin (m + 2)) < Fin.last (m + 1) from
    Fin.mk_lt_mk.mpr (Nat.zero_lt_succ m))
  simp only [hc.1, lt_self_iff_false] at h

private theorem ranks_of_feasible {i : FeedbackVertexSetDirectedInstance} (hw : SimpleArcs i)
    (hf : FeedbackVertexSetDirectedFeasible i) :
    ∃ (D : List ℕ) (R : Edges), D.length ≤ i.2.2 ∧ (∀ e ∈ i.2.1, Covered D R e) ∧
      D.length ≤ i.2.1.length ∧ (∀ v ∈ D, v < i.1) ∧ R.length ≤ i.2.1.length ∧
      ∀ a ∈ R, a.1 < i.1 ∧ a.2 < i.1 := by
  classical
  obtain ⟨S, hs, hit⟩ := hf
  let G : Digraph (Fin i.1) := ⟨fun u v => Arc i u v ∧ u ∉ S⟩
  have dag : G.IsAcyclic := by
    intro u hu
    obtain ⟨v, huv, back⟩ := Relation.TransGen.head'_iff.mp hu
    obtain ⟨l, hl, last⟩ := List.exists_isChain_cons_of_relationReflTransGen back
    let f (j : Fin (l.length + 2)) := (u :: v :: l)[j.val]'j.isLt
    have close : f 0 = f (Fin.last (l.length + 1)) := by
      rw [List.getLast_eq_getElem] at last
      exact last.symm
    have step (j : Fin (l.length + 1)) : G.Adj (f j.castSucc) (f j.succ) :=
      (List.IsChain.cons_cons huv hl).getElem j.val (Nat.succ_lt_succ j.isLt)
    obtain ⟨j, hj⟩ := hit l.length f ⟨close, fun k => (step k).1⟩
    induction j using Fin.lastCases with
    | last => rw [← close] at hj; exact (step 0).2 hj
    | cast k => exact (step k).2 hj
  obtain ⟨σ, hσ⟩ := dag.exists_isTopologicalOrder
  let T := (i.2.1.map Prod.fst).toFinset ∩ S.image Fin.val
  let row (e : ℕ × ℕ) := (e.1, if h : e.1 < i.1 then (σ ⟨e.1, h⟩).val else 0)
  refine ⟨T.toList, i.2.1.map row, ?_, ?_, ?_, ?_, by simp, ?_⟩
  · rw [Finset.length_toList]
    exact (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_image_le.trans hs)
  · intro e he
    obtain ⟨hu, hv, _⟩ := hw.2 e he
    by_cases h : (⟨e.1, hu⟩ : Fin i.1) ∈ S
    · left
      exact Finset.mem_toList.mpr (Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩), Finset.mem_image.mpr ⟨_, h, rfl⟩⟩)
    right
    refine ⟨row e, List.mem_map.mpr ⟨e, he, rfl⟩, rfl, ?_⟩
    intro b hb hbe
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
    change a.1 = e.2 at hbe
    have hlt := hσ (u := ⟨e.1, hu⟩) (v := ⟨e.2, hv⟩) ⟨he, h⟩
    simpa only [row, hbe, hu, hv, ↓reduceDIte] using Fin.lt_def.mp hlt
  · rw [Finset.length_toList]
    exact (Finset.card_le_card Finset.inter_subset_left).trans
      ((List.toFinset_card_le _).trans (by simp))
  · intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_toList.mp hv)).2
    exact u.isLt
  · intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have hu := (hw.2 e he).1
    exact ⟨hu, by simpa [row, hu] using (σ ⟨e.1, hu⟩).isLt⟩

/-! ### Counting arcs, tails and heads by their canonical codes -/

private def keys (key : Bits → Bits) (d : ℕ) (E w : Bits) : Bool :=
  all2 (fun _ p q => decide (key p = q)) [] E w &&
    FrameCount.countCheck false w (List.replicate (d + 1) true)

private theorem keys_iff {α : Type} [BitstringEncoding α] [BEq α] [LawfulBEq α]
    {E : Bits} {es : Edges} (hE : bitDecode E = some es) (key : Bits → Bits)
    (f : ℕ × ℕ → α) (hk : ∀ p e, bitDecode p = some e → key p = bitEncode (f e))
    (d : ℕ) (w : Bits) : keys key d E w = true ↔
      w = bitEncode (es.map f) ∧ ∀ a, (es.map f).count a ≤ d := by
  change (undelimitBlocks E).bind (List.mapM bitDecode) = some es at hE
  obtain ⟨ps, hp, hps⟩ := Option.bind_eq_some_iff.mp hE
  have mapped : ps.map key = (es.map f).map bitEncode := by
    rw [List.map_map, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff]
    exact (List.mapM_eq_some_iff_forall₂.mp hps).imp hk
  have matchKeys : all2 (fun _ p q => decide (key p = q)) [] E w = true ↔
      w = bitEncode (es.map f) := by
    rw [all2, hp]
    cases hw : undelimitBlocks w with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro rfl
      have h := (undelimitBlocks_flatten_delimit ((es.map f).map bitEncode)).symm.trans hw
      cases h
    | some qs =>
      have hm : ps.map key = qs ↔ w = bitEncode (es.map f) := by
        rw [mapped]
        constructor
        · rintro rfl
          exact blocks_decode_sound hw
        · rintro rfl
          exact Option.some.inj
            ((undelimitBlocks_flatten_delimit ((es.map f).map bitEncode)).symm.trans hw)
      conv_rhs =>
        rw [← hm, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
      simp [List.all_eq_true, Prod.forall]
  rw [keys, Bool.and_eq_true, matchKeys]
  refine and_congr_right fun he => ?_
  subst w
  change FrameCount.countCheck false (((es.map f).map bitEncode).map delimit).flatten _ = _ ↔ _
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  have inj : Function.Injective (bitEncode (α := α)) := by
    intro a b hab
    simpa using congrArg (bitDecode (α := α)) hab
  dsimp only
  rw [List.all_map]
  simp only [Function.comp_def, List.count_map_of_injective _ _ inj,
    List.all_eq_true, List.length_replicate, beq_iff_eq, decide_eq_false_iff_not, not_le,
    Nat.lt_succ_iff]
  exact ⟨fun h a => if ha : a ∈ es.map f then h a ha else by
    simp [List.count_eq_zero_of_not_mem ha], fun h a _ => h a⟩

private def tailKey (p : Bits) := normalizeNat (firstFrame p)
private def headKey (p : Bits) := normalizeNat (afterFrame p)
private def arcKey (p : Bits) := delimit (tailKey p) ++ headKey p

private theorem key_fields (p : Bits) (e : ℕ × ℕ) (h : bitDecode p = some e) :
    tailKey p = bitEncode e.1 ∧ headKey p = bitEncode e.2 := by
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  rw [tailKey, headKey, normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode,
    Option.some.inj hu, Option.some.inj hv]
  exact ⟨rfl, rfl⟩

private theorem degree_iff {i : FeedbackVertexSetDirectedInstance}
    (h : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) :
    DegreeAtMost i 2 ↔ (∀ v, (i.2.1.map Prod.snd).count v ≤ 2) ∧
      ∀ v, (i.2.1.map Prod.fst).count v ≤ 2 := by
  have extend (f : ℕ × ℕ → ℕ) (hf : ∀ e ∈ i.2.1, f e < i.1) (v : ℕ) (hv : ¬v < i.1) :
      (i.2.1.map f).count v = 0 := by
    apply List.count_eq_zero_of_not_mem
    rintro hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    exact hv (hf e he)
  have eq (f : ℕ × ℕ → ℕ) (v : ℕ) : (i.2.1.map f).count v =
      (i.2.1.filter fun e => f e = v).length := by
    rw [List.count_eq_length_filter, List.filter_map, List.length_map]
    congr 2
  constructor
  · intro hd
    constructor <;> intro v <;> by_cases hv : v < i.1
    · rw [eq]; exact (hd v hv).1
    · rw [extend _ (fun e he => (h e he).2.1) v hv]; decide
    · rw [eq]; exact (hd v hv).2
    · rw [extend _ (fun e he => (h e he).1) v hv]; decide
  · rintro ⟨hin, hout⟩ v _
    exact ⟨(eq Prod.snd v) ▸ hin v, (eq Prod.fst v) ▸ hout v⟩

/-! ### The verifier on raw inputs -/

private def later (vr b : Bits) : Bool :=
  !decide (decodeNat (firstFrame b) = decodeNat (firstFrame vr)) ||
    decide (decodeNat (afterFrame vr) < decodeNat (afterFrame b))

private def ranked (er a : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame (firstFrame er))) &&
    allF later (delimit (afterFrame (firstFrame er)) ++ afterFrame a) (afterFrame er)

private def sameVertex (u v : Bits) := decide (decodeNat v = decodeNat u)

private def covered (dr e : Bits) : Bool :=
  anyF sameVertex (firstFrame e) (firstFrame dr) ||
    anyF ranked (delimit e ++ afterFrame dr) (afterFrame dr)

private def endpoints (n e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat n) &&
    (decide (decodeNat (afterFrame e) < decodeNat n) &&
      !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e)))

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let n := firstFrame x
  let E := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  let dr := afterFrame (afterFrame (afterFrame w))
  (bitDecode (α := FeedbackVertexSetDirectedInstance) x).isSome &&
    ((bitDecode (α := List ℕ) (firstFrame dr)).isSome &&
    ((bitDecode (α := Edges) (afterFrame dr)).isSome &&
    (allF endpoints n E &&
    (keys arcKey 1 E (firstFrame w) &&
    (keys headKey 2 E (firstFrame (afterFrame w)) &&
    (keys tailKey 2 E (firstFrame (afterFrame (afterFrame w))) &&
    (decide (decodeNat [] < decodeNat k) &&
    (!decide (decodeNat n < decodeNat k) &&
    (!frameLt k (firstFrame dr) && allF covered dr E)))))))))

private theorem covered_iff {dr e : Bits} {D : List ℕ} {R : Edges} {a : ℕ × ℕ}
    (hd : bitDecode (firstFrame dr) = some D) (hr : bitDecode (afterFrame dr) = some R)
    (he : bitDecode e = some a) : covered dr e = true ↔ Covered D R a := by
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  have nextEq (r b : Bits) (y : ℕ × ℕ) (hb : bitDecode b = some y) :
      later (delimit (afterFrame e) ++ r) b =
        (!decide (y.1 = a.2) || decide (decodeNat r < y.2)) := by
    obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
    rw [later, firstFrame_delimit, afterFrame_delimit, Option.some.inj hv,
      Option.some.inj hb₁, Option.some.inj hb₂]
  have rowEq (b : Bits) (y : ℕ × ℕ) (hb : bitDecode b = some y) :
      ranked (delimit e ++ afterFrame dr) b = (decide (y.1 = a.1) &&
        R.all fun z => !decide (z.1 = a.2) || decide (y.2 < z.2)) := by
    obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
    rw [ranked, firstFrame_delimit, afterFrame_delimit, allF_decode hr (nextEq _),
      Option.some.inj hu, Option.some.inj hb₁, Option.some.inj hb₂]
  have delEq (b : Bits) (v : ℕ) (hb : bitDecode b = some v) :
      sameVertex (firstFrame e) b = decide (v = a.1) := by
    rw [sameVertex, Option.some.inj hb, Option.some.inj hu]
  rw [covered, anyF_decode hd delEq, anyF_decode hr rowEq]
  simp [Covered, List.any_eq_true, List.all_eq_true, or_iff_not_imp_left]

private theorem verify_iff {x w : Bits} {i : FeedbackVertexSetDirectedInstance}
    {D : List ℕ} {R : Edges} (hx : bitDecode x = some i)
    (hd : bitDecode (firstFrame (afterFrame (afterFrame (afterFrame w)))) = some D)
    (hr : bitDecode (afterFrame (afterFrame (afterFrame (afterFrame w)))) = some R) :
    verify (x, w) = true ↔ WellFormed i ∧ D.length ≤ i.2.2 ∧
      (∀ e ∈ i.2.1, Covered D R e) ∧ firstFrame w = bitEncode i.2.1 ∧
      firstFrame (afterFrame w) = bitEncode (i.2.1.map Prod.snd) ∧
      firstFrame (afterFrame (afterFrame w)) = bitEncode (i.2.1.map Prod.fst) := by
  classical
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hrest
  have arcEq (p : Bits) (e : ℕ × ℕ) (h : bitDecode p = some e) :
      arcKey p = bitEncode (id e) := by
    rw [arcKey, (key_fields p e h).1, (key_fields p e h).2]
    rfl
  have endEq (p : Bits) (e : ℕ × ℕ) (h : bitDecode p = some e) :
      endpoints (firstFrame x) p = (decide (e.1 < i.1) && (decide (e.2 < i.1) &&
        !decide (e.1 = e.2))) := by
    obtain ⟨hu, hv⟩ := decode_pair_fields h
    rw [endpoints, Option.some.inj hu, Option.some.inj hv, Option.some.inj hn]
  have covEq (p : Bits) (e : ℕ × ℕ) (h : bitDecode p = some e) :
      covered (afterFrame (afterFrame (afterFrame w))) p = decide (Covered D R e) := by
    rw [Bool.eq_iff_iff, covered_iff hd hr h, decide_eq_true_iff]
  simp only [verify, hx, hd, hr, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    allF_decode he endEq, allF_decode he covEq, keys_iff he arcKey id arcEq,
    keys_iff he headKey Prod.snd (fun p e h => (key_fields p e h).2),
    keys_iff he tailKey Prod.fst (fun p e h => (key_fields p e h).1), frameLt_decode hd,
    Option.some.inj hn, Option.some.inj hk, List.map_id, ← List.nodup_iff_count_le_one,
    List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt,
    show decodeNat [] = 0 from rfl, WellFormed, SimpleArcs]
  constructor
  · rintro ⟨h, ⟨ha, hnd⟩, ⟨hb, hin⟩, ⟨hc, hout⟩, hpos, hle, hlen, hcov⟩
    exact ⟨⟨⟨hnd, h⟩, (degree_iff (i := i) h).mpr ⟨hin, hout⟩, hpos, hle⟩, hlen, hcov, ha, hb, hc⟩
  · rintro ⟨⟨⟨hnd, h⟩, deg, hpos, hle⟩, hlen, hcov, ha, hb, hc⟩
    obtain ⟨hin, hout⟩ := (degree_iff (i := i) h).mp deg
    exact ⟨h, ⟨ha, hnd⟩, ⟨hb, hin⟩, ⟨hc, hout⟩, hpos, hle, hlen, hcov⟩

/-! ### Polynomial time -/

-- The appended most significant one makes the binary comparison test literal equality.
private theorem polyLiteral {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => decide (f x = g x) := by
  have inj : Function.Injective (fun p : Bits => decodeNat (p ++ [true])) := by
    intro p q h
    have he := congrArg encodeNat h
    simp only [← normalizeNat_eq_encode_decode, normalizeNat, List.getLast?_append,
      List.getLast?_singleton, Option.some_or] at he
    exact List.append_cancel_right he
  simpa only [inj.eq_iff] using polyNatEq (StreamScan.polyAppend hf (polyConst [true]))
    (StreamScan.polyAppend hg (polyConst [true]))

private theorem polyKeys {key E w : Bits → Bits} (hkey : IsPolyTime key) (d : ℕ)
    (hE : IsPolyTime E) (hw : IsPolyTime w) : IsPolyTime fun x => keys key d (E x) (w x) := by
  have h : IsPolyTime fun s => decide (key (firstFrame (afterFrame s)) =
      afterFrame (afterFrame s)) :=
    polyLiteral ((polyAfterFrame.comp polyFirstFrame).comp hkey)
      (polyAfterFrame.comp polyAfterFrame)
  exact combine Bool.and (polyAll2 (P := fun _ p q => decide (key p = q)) h (polyConst []) hE hw)
    ((StreamScan.polyPair hw (polyConst (List.replicate (d + 1) true))).comp
      (FrameCount.isPolyTime_countCheck false))

private theorem polyCovered : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hl : IsPolyTime fun s => later (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (A.comp F) (F.comp F))) (polyNatLt (F.comp A) (A.comp A))
  have hr : IsPolyTime fun s => ranked (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (A.comp F) ((F.comp F).comp F))
      (polyAllF hl (polyPack ((F.comp F).comp A) (A.comp A)) (F.comp A))
  have hs : IsPolyTime fun s => sameVertex (firstFrame s) (afterFrame s) := polyNatEq A F
  exact combine Bool.or (polyAnyF hs (A.comp F) (F.comp F))
    (polyAnyF hr (polyPack A (F.comp A)) (F.comp A))

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := F.comp hu
  have hw := A.comp hu
  have hn := hx.comp F
  have he := (hx.comp A).comp F
  have hk := (hx.comp A).comp A
  have hdr := ((hw.comp A).comp A).comp A
  have hd := hdr.comp F
  have hr := hdr.comp A
  have norm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have ht : IsPolyTime tailKey := F.comp norm
  have hh : IsPolyTime headKey := A.comp norm
  have ha : IsPolyTime arcKey := polyPack ht hh
  have hedge : PolyDecodable Edges :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable FeedbackVertexSetDirectedInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hedge polyDecodable_nat)
  have hep : IsPolyTime fun s => endpoints (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (A.comp F) F) (combine Bool.and (polyNatLt (A.comp A) F)
      (polyNotB (polyNatEq (A.comp F) (A.comp A))))
  have checkRanks := combine Bool.and (polyNotB (polyFrameLt hk hd)) (polyAllF polyCovered hdr he)
  have budget := combine Bool.and (polyNatLt (polyConst []) hk)
    (combine Bool.and (polyNotB (polyNatLt hn hk)) checkRanks)
  have counts := combine Bool.and (polyKeys ha 1 he (hw.comp F))
    (combine Bool.and (polyKeys hh 2 he ((hw.comp A).comp F))
      (combine Bool.and (polyKeys ht 2 he (((hw.comp A).comp A).comp F)) budget))
  have h := combine Bool.and (hi _ hx)
    (combine Bool.and (polyDecodable_list polyDecodable_nat _ hd)
      (combine Bool.and (hedge _ hr) (combine Bool.and (polyAllF hep hn he) counts)))
  refine polyFromRaw h fun q => ?_
  have pack : bitEncode q = delimit (bitEncode q.1) ++ bitEncode q.2 := rfl
  simp only [verify, Function.comp_apply, pack, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]

/-! ### A quadratic bound for the five certificate fields -/

private def witness (E : Edges) (D : List ℕ) (R : Edges) : Bits :=
  delimit (bitEncode E) ++ (delimit (bitEncode (E.map Prod.snd)) ++
    (delimit (bitEncode (E.map Prod.fst)) ++ (delimit (bitEncode D) ++ bitEncode R)))

private theorem short {x : Bits} {i : FeedbackVertexSetDirectedInstance} {D : List ℕ} {R : Edges}
    (hx : bitDecode x = some i) (hw : SimpleArcs i)
    (hd : D.length ≤ i.2.1.length) (hdv : ∀ v ∈ D, v < i.1)
    (hr : R.length ≤ i.2.1.length) (hrv : ∀ a ∈ R, a.1 < i.1 ∧ a.2 < i.1) :
    (witness i.2.1 D R).length ≤ 32 * (x.length + 1) ^ 2 := by
  have hlen : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : i.1.size ≤ x.length := by
    obtain ⟨p, q, rfl, hp, _⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [normalizeNat_eq_encode_decode, Option.some.inj hp, BinaryNatEncoding.length_encodeNat] at h
    rw [List.length_append, length_delimit]
    omega
  have one (L : List ℕ) (hl : L.length ≤ i.2.1.length) (hv : ∀ v ∈ L, v < i.1) :
      (bitEncode L).length ≤ x.length * (2 * x.length + 1) :=
    (list_nat_encode_length_le L x.length fun v h => (Nat.size_le_size (hv v h).le).trans hn).trans
      (Nat.mul_le_mul_right _ (hl.trans hlen))
  have two (L : Edges) (hv : ∀ a ∈ L, a.1 < i.1 ∧ a.2 < i.1) :
      (bitEncode L).length ≤ L.length * (6 * x.length + 3) := by
    induction L with
    | nil => exact Nat.zero_le _
    | cons a L ih =>
      obtain ⟨hu, hv'⟩ := hv a List.mem_cons_self
      have h₁ := (Nat.size_le_size hu.le).trans hn
      have h₂ := (Nat.size_le_size hv'.le).trans hn
      have ht := ih fun b hb => hv b (List.mem_cons_of_mem _ hb)
      change (delimit (bitEncode a) ++ bitEncode L).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
        List.length_cons, Nat.succ_mul L.length]
      omega
  have hE := (two i.2.1 fun a ha => ⟨(hw.2 a ha).1, (hw.2 a ha).2.1⟩).trans
    (Nat.mul_le_mul_right _ hlen)
  have hR := (two R hrv).trans (Nat.mul_le_mul_right _ (hr.trans hlen))
  have hD := one D hd hdv
  have hF := one (i.2.1.map Prod.fst) (by simp) (by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    exact (hw.2 e he).1)
  have hS := one (i.2.1.map Prod.snd) (by simp) (by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    exact (hw.2 e he).2.1)
  simp only [witness, List.length_append, length_delimit]
  nlinarith

/-- **FEEDBACK VERTEX SET belongs to NP on digraphs with in- and out-degree at most 2.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetDirectedDegreeTwo_mem_NP :
    feedbackVertexSetDirectedDegreeTwoDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := FeedbackVertexSetDirectedInstance) x with
  | none => simp [feedbackVertexSetDirectedDegreeTwoDec, hx, verify]
  | some i =>
    simp only [feedbackVertexSetDirectedDegreeTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨D, R, hk, hcov, hd, hdv, hr, hrv⟩ := ranks_of_feasible hw.1 hf
      refine ⟨witness i.2.1 D R, ?_, ?_⟩
      · simpa using short hx hw.1 hd hdv hr hrv
      · apply (verify_iff (D := D) (R := R) hx (by simp [witness]) (by simp [witness])).mpr
        exact ⟨hw, hk, hcov, by simp [witness]⟩
    · rintro ⟨w, _, hv⟩
      have checks := hv
      simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at checks
      obtain ⟨_, ⟨D, hd⟩, ⟨R, hr⟩, _⟩ := checks
      obtain ⟨hw, hk, hcov, _⟩ := (verify_iff (w := w) hx hd hr).mp hv
      exact ⟨hw, feasible_of_ranks hk hcov⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo
