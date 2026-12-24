/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BalancedMinimumEvolutionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ProductComparison
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BALANCED MINIMUM EVOLUTION belongs to NP
-/

namespace MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution

open BitstringEncoding Computability ComplexityTheory IsPolyTime
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyLengthLe)
open MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP (polyListEq)
open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

private abbrev W := List Bool
private abbrev Inst := BalancedMinimumEvolutionInstance
private abbrev F := firstFrame
private abbrev R := afterFrame
private abbrev pack (x y : W) := delimit x ++ y
private abbrev Lf (n : ℕ) := Fin n × ℝ × ℕ
private abbrev Pr (n : ℕ) := Fin n × Fin n × ℝ × ℕ

private def frames {α : Type} (f : α → W) (xs : List α) := (xs.map f).flatMap delimit

private theorem parse {α : Type} (f : α → W) (xs : List α) :
    undelimitBlocks (frames f xs) = some (xs.map f) := by
  rw [frames, List.flatMap_def, undelimitBlocks_flatten_delimit]

private theorem each {α : Type} (f : α → W) (xs : List α) (P : W → W → Bool) (c : W) :
    allF P c (frames f xs) = true ↔ ∀ a ∈ xs, P c (f a) = true := by
  simp [allF, parse]

private theorem pick {α : Type} (f : α → W) (xs : List α) (P : W → W → Bool) (c : W) :
    anyF P c (frames f xs) = true ↔ ∃ a ∈ xs, P c (f a) = true := by
  simp [anyF, parse]

private abbrev ticks := marks [false]

private theorem countTicks {x : W} {bs : List W} (h : undelimitBlocks x = some bs) :
    (ticks x).length = bs.length := by
  rw [blocks_decode_sound h, ticks, marks_frames]
  simp

-- A subtree record contains two streams: leaves with powers of two for their depths,
-- and pairs with powers of two for their path lengths. Emit a block per leaf.
private def emit (f : W → W → W) (c x : W) :=
  (List.range (ticks x).length).flatMap fun i => f c (frameAt (encodeNat i) x)

private theorem emitFrames {α : Type} (f : W → W → W) (c : W) (g : α → W) (xs : List α) :
    emit f c (frames g xs) = xs.flatMap (fun a => f c (g a)) := by
  unfold emit
  rw [countTicks (parse g xs), List.length_map, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp
  intro i hi hj
  have hi' : i < xs.length := by simpa using hj
  simp [frameAt, parse, List.getD_eq_getElem?_getD, hi']

private theorem polyEmit {f : W → W → W} (hf : IsPolyTime fun s => f (F s) (R s))
    {c x : W → W} (hc : IsPolyTime c) (hx : IsPolyTime x) :
    IsPolyTime fun s => emit f (c s) (x s) := by
  have ht : IsPolyTime ticks := polyBlocks _ _ _
  have hi := polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength
  have hi' : IsPolyTime fun s => encodeNat (F s).length := by
    convert hi.comp polyFirstFrame using 2 with s
    simpa only [List.append_nil, Function.comp_apply, F] using
      (firstFrame_delimit (encodeNat (firstFrame s).length) []).symm
  have hb := (polyPack (polyAfterFrame.comp polyFirstFrame)
    (polyFrameAt hi' (polyAfterFrame.comp polyAfterFrame))).comp hf
  simp only [Function.comp_def, F, R, firstFrame_delimit, afterFrame_delimit] at hb
  have h := polyTabulate (hx.comp ht) (polyPack hc hx)
    (f := fun i a => f (F a) (frameAt (encodeNat i.length) (R a))) hb
  simpa only [emit, Function.comp_def, F, R, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate] using h

private def leafCode {n : ℕ} (p : Lf n) := pack (encodeNat p.1.val) (encodeNat (2 ^ p.2.2))
private def pairCode {n : ℕ} (p : Pr n) :=
  pack (encodeNat p.1.val) (pack (encodeNat p.2.1.val) (encodeNat (2 ^ p.2.2.2)))
private def record {n : ℕ} (t : RTree (Fin n)) :=
  pack (frames leafCode t.leaves) (frames pairCode t.pairs)

private def raiseLeaf (_ p : W) := delimit (pack (F p) (encodeNat (decodeNat (R p) * 2)))
private def across (k : ℕ) (p q : W) :=
  delimit (pack (F p) (pack (F q)
    (encodeNat (decodeNat (R p) * decodeNat (R q) * 2 ^ k))))
private def row (k : ℕ) (ys p : W) := emit (across k) p ys
private def joinPairs (k : ℕ) (a b : W) := R a ++ R b ++ emit (row k) (F b) (F a)
private def joinRecord (a b : W) :=
  pack (emit raiseLeaf [] (F a ++ F b)) (joinPairs 2 a b)

private theorem joinEq {n : ℕ} (a b : RTree (Fin n)) (u v : ℝ) :
    joinRecord (record a) (record b) = record (.node u a v b) := by
  have hap : frames leafCode a.leaves ++ frames leafCode b.leaves =
      frames leafCode (a.leaves ++ b.leaves) := by simp [frames]
  simp only [joinRecord, joinPairs, record, F, R, pack, firstFrame_delimit, afterFrame_delimit,
    hap, emitFrames, row, RTree.leaves, RTree.pairs]
  simp [frames, raiseLeaf, across, leafCode, pairCode, F, R, pack, pow_succ, pow_add, mul_assoc,
    List.flatMap_assoc, List.flatMap_map]

private theorem rootEq {n : ℕ} (t : UTree (Fin n)) :
    joinPairs 1 (record t.left) (record t.right) = frames pairCode t.pairs := by
  simp only [joinPairs, record, F, R, pack, firstFrame_delimit, afterFrame_delimit,
    emitFrames, row, UTree.pairs]
  simp [frames, across, leafCode, pairCode, F, R, pack, pow_succ, pow_add, mul_assoc,
    List.flatMap_assoc, List.flatMap_map]

private abbrev mass (s : W) := (ticks (F s)).length

private theorem massRecord {n : ℕ} (a : RTree (Fin n)) : mass (record a) = a.leaves.length := by
  simp only [mass, record, F, pack, firstFrame_delimit, countTicks (parse _ _), List.length_map]

private theorem leavesPos {n : ℕ} (a : RTree (Fin n)) : 0 < a.leaves.length := by
  induction a with
  | leaf => simp [RTree.leaves]
  | node _ _ _ _ ih _ => simp only [RTree.leaves, List.length_append, List.length_map]; omega

private def baseOK (n s : W) :=
  let i := decodeNat (F (F (F s)))
  decide (i < decodeNat n) && decide (s = pack (delimit (pack (encodeNat i) (encodeNat 1))) [])

private def forkOK (s a b : W) :=
  !decide (mass s ≤ mass a) && !decide (mass s ≤ mass b) && decide (s = joinRecord a b)

private def derived (c s : W) := baseOK (F c) s ||
  anyF (fun d a => anyF (fun e b => forkOK (F e) (R e) b) (pack (F d) a) (R d))
    (pack s (R c)) (R c)

private def Closed (n : W) (ss : List W) := ∀ s ∈ ss, baseOK n s = true ∨
  ∃ a ∈ ss, ∃ b ∈ ss, forkOK s a b = true

private theorem closedIff (n z : W) {ss : List W} (hz : undelimitBlocks z = some ss) :
    allF derived (pack n z) z = true ↔ Closed n ss := by
  simp [allF, derived, anyF, pack, F, R, hz, Closed]

-- The strict decreases exclude circular justifications, even in an unordered table.
private theorem realize {n : W} {ss : List W} (h : Closed n ss) {s : W} (hs : s ∈ ss) :
    ∃ t : RTree (Fin (decodeNat n)), s = record t := by
  induction s using (measure mass).wf.induction with
  | h s ih =>
    rcases h s hs with h₀ | ⟨a, ha, b, hb, hf⟩
    · simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at h₀
      exact ⟨.leaf ⟨_, h₀.1⟩, by simpa [record, RTree.leaves, RTree.pairs, frames,
        leafCode] using h₀.2⟩
    · simp only [forkOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        not_le, decide_eq_true_eq] at hf
      obtain ⟨l, hl⟩ := ih a hf.1.1 ha
      obtain ⟨r, hr⟩ := ih b hf.1.2 hb
      exact ⟨.node 0 l 0 r, by rw [hf.2, hl, hr, joinEq l r 0 0]⟩

private def trace {n : ℕ} : RTree (Fin n) → List W
  | .leaf x => [record (.leaf x)]
  | .node u l v r => record (.node u l v r) :: trace l ++ trace r

private theorem topMem {n : ℕ} (t : RTree (Fin n)) : record t ∈ trace t := by
  cases t <;> simp [trace]

private theorem traceClosed (n : W) (t : RTree (Fin (decodeNat n))) : Closed n (trace t) := by
  induction t with
  | leaf x =>
    intro s hs
    simp only [trace, List.mem_singleton] at hs
    subst s
    left
    have he (x : W) : F (delimit x) = x := by simpa [F] using firstFrame_delimit x []
    simp only [baseOK, record, RTree.leaves, RTree.pairs, frames, List.map_cons, List.map_nil,
      List.flatMap_nil, List.flatMap_cons, List.append_nil, leafCode, pack, F, firstFrame_delimit,
      show ∀ x : W, firstFrame (delimit x) = x from he, decode_encodeNat, pow_zero, x.isLt,
      decide_true, Bool.true_and]
  | node u l v r il ir =>
    intro s hs
    simp only [trace, List.mem_append, List.mem_cons] at hs
    rcases hs with (rfl | hs) | hs
    · right
      refine ⟨record l, by simp [trace, topMem], record r, by simp [trace, topMem], ?_⟩
      simp [forkOK, massRecord, joinEq l r u v, RTree.leaves,
        List.length_pos_iff.mp (leavesPos l), List.length_pos_iff.mp (leavesPos r)]
    · rcases il s hs with h | ⟨a, ha, b, hb, h⟩
      · exact .inl h
      · exact .inr ⟨a, by simp [trace, ha], b, by simp [trace, hb], h⟩
    · rcases ir s hs with h | ⟨a, ha, b, hb, h⟩
      · exact .inl h
      · exact .inr ⟨a, by simp [trace, ha], b, by simp [trace, hb], h⟩

private theorem polyJoinPairs (k : ℕ) {a b : W → W} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => joinPairs k (a s) (b s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have hc : IsPolyTime fun s => across k (F s) (R s) := by
    have hm := polyEncodeMul (f.comp r) (r.comp r)
    have hm' := polyEncodeMul hm (polyConst (encodeNat (2 ^ k)))
    simp only [Function.comp_def, decode_encodeNat] at hm'
    exact (polyPack (f.comp f) (polyPack (r.comp f) hm')).comp polyDelimit
  have hr : IsPolyTime fun s => row k (F s) (R s) := polyEmit hc r f
  exact polyAppend (polyAppend (ha.comp r) (hb.comp r)) (polyEmit hr (hb.comp f) (ha.comp f))

private theorem polyDerived : IsPolyTime fun s => derived (F s) (R s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have ht : IsPolyTime ticks := polyBlocks _ _ _
  have hraise : IsPolyTime fun s => raiseLeaf (F s) (R s) := by
    have hm := polyEncodeMul (r.comp r) (polyConst (encodeNat 2))
    simp only [decode_encodeNat] at hm
    exact (polyPack (r.comp f) hm).comp polyDelimit
  have ha := f.comp r
  have hs := f.comp f
  have hj := polyPack (polyEmit hraise (polyConst []) (polyAppend (ha.comp f) (r.comp f)))
    (polyJoinPairs 2 ha r)
  have hlt {a : W → W} (h : IsPolyTime a) :=
    polyNotB ((polyPair ((h.comp f).comp ht) ((hs.comp f).comp ht)).comp polyLengthLe)
  have hf : IsPolyTime fun s => forkOK (F (F s)) (R (F s)) (R s) :=
    combine Bool.and (combine Bool.and (hlt ha) (hlt r)) ((polyPair hs hj).comp polyListEq)
  have hi := ((r.comp f).comp f).comp f
  have hn := polyEncodeAdd hi (polyConst (encodeNat 0))
  simp only [decode_encodeNat, Nat.add_zero] at hn
  have hbase : IsPolyTime fun s => baseOK (F (F s)) (R s) :=
    combine Bool.and (polyNatLt hi hs) ((polyPair r (polyPack
      ((polyPack hn (polyConst (encodeNat 1))).comp polyDelimit) (polyConst []))).comp polyListEq)
  have hinner : IsPolyTime fun s => anyF (fun e b => forkOK (F e) (R e) b)
      (pack (F (F s)) (R s)) (R (F s)) :=
    polyAnyF (P := fun e b => forkOK (F e) (R e) b) hf (polyPack hs r) ha
  exact combine Bool.or hbase (polyAnyF (P := fun d a =>
    anyF (fun e b => forkOK (F e) (R e) b) (pack (F d) a) (R d)) hinner (polyPack r ha) ha)

-- Enumerate positions from the matrix itself, not from the untrusted binary count.
private abbrev matrix (x : W) := F (R x)
private abbrev lab {n : ℕ} (i : Fin n) := encodeNat i.val
private def positions (x : W) := frames encodeNat (List.range (ticks (matrix x)).length)

private theorem positionsEq {x : W} {i : Inst} (hx : bitDecode x = some i)
    (hl : i.2.1.length = i.1) : positions x = frames lab (List.finRange i.1) := by
  have hm := (decode_pair_fields (decode_pair_fields hx).2).1
  change (undelimitBlocks (matrix x)).bind (List.mapM bitDecode) = some i.2.1 at hm
  obtain ⟨bs, hb, he⟩ := Option.bind_eq_some_iff.mp hm
  rw [positions, countTicks hb, (List.mapM_eq_some_iff_forall₂.mp he).length_eq, hl, frames, frames]
  congr 1
  apply List.ext_getElem <;> simp [lab]

private theorem polyPositions : IsPolyTime positions := by
  have h : IsPolyTime ticks := polyBlocks _ _ _
  have ht := polyTabulate ((polyAfterFrame.comp polyFirstFrame).comp h) (polyConst [])
    (f := fun i _ => delimit (encodeNat i.length))
    (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength)
  unfold positions
  simpa only [frames, List.flatMap_map, Function.comp_def, matrix, F, R,
    List.length_replicate] using ht

private abbrev rawEntry (x a b : W) := frameAt b (frameAt a (matrix x))
private abbrev val (q : W) := decodeNat (F q)
private abbrev den (q : W) := decodeNat (R q)
private def rowsOK (x : W) := frameCountEq (F x) (matrix x) &&
  allF (fun n r => frameCountEq n r && allF (fun _ q => decide (0 < den q)) [] r)
    (F x) (matrix x)
private def Rows (i : Inst) := i.2.1.length = i.1 ∧
  ∀ r ∈ i.2.1, r.length = i.1 ∧ ∀ q ∈ r, 0 < q.2

private theorem rowsIff {x : W} {i : Inst} (hx : bitDecode x = some i) :
    rowsOK x = true ↔ Rows i := by
  have hn : decodeNat (F x) = i.1 := Option.some.inj (decode_pair_fields hx).1
  have hm := (decode_pair_fields (decode_pair_fields hx).2).1
  unfold rowsOK matrix
  rw [frameCountEq_decode hm, allF_decode (Q := fun r => decide (r.length = i.1) &&
    r.all (fun q => decide (0 < q.2))) hm]
  · simp [Rows, hn]
  intro y r hy
  rw [frameCountEq_decode hy, hn]
  congr 1
  exact allF_decode hy fun _ _ h => by rw [den, show decodeNat (R _) = _ from
    Option.some.inj (decode_pair_fields h).2]

private theorem rawEq {x : W} {i : Inst} (hx : bitDecode x = some i) (hr : Rows i)
    (a b : Fin i.1) : bitDecode (rawEntry x (lab a) (lab b)) = some (entry i a b) := by
  have h := (decode_pair_fields (decode_pair_fields hx).2).1
  have ha : a.val < i.2.1.length := hr.1.symm ▸ a.isLt
  have hb : b.val < i.2.1[a.val].length := by rw [(hr.2 _ (List.getElem_mem _)).1]; exact b.isLt
  have h₁ := frameAt_decode h (j := lab a) (by simpa [lab] using ha)
  simp only [lab, decode_encodeNat] at h₁
  have h₂ := frameAt_decode h₁ (j := lab b) (by simpa [lab] using hb)
  simpa [entry, List.getD_eq_getElem?_getD, ha, hb, rawEntry, matrix, lab] using h₂

private def symmetric (c b : W) :=
  let u := rawEntry (F c) (R c) b
  let v := rawEntry (F c) b (R c)
  decide (val u * den v = val v * den u)
private def wfOK (x : W) := rowsOK x &&
  (allF (fun c a => decide (val (rawEntry c a a) = 0)) x (positions x) &&
   allF (fun c a => allF symmetric (pack c a) (positions c)) x (positions x) &&
   decide (0 < den (R (R x))))

private theorem wfIff {x : W} {i : Inst} (hx : bitDecode x = some i) :
    wfOK x = true ↔ WellFormed i := by
  have hL : den (R (R x)) = i.2.2.2 :=
    Option.some.inj (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2).2
  rw [wfOK, Bool.and_eq_true, rowsIff hx]
  change _ ↔ _ ∧ _ ∧ _
  rw [← and_assoc (a := i.2.1.length = i.1)]
  apply and_congr_right
  intro hr
  change Rows i at hr
  have hu (a b : Fin i.1) : val (rawEntry x (lab a) (lab b)) = (entry i a b).1 :=
    Option.some.inj (decode_pair_fields (rawEq hx hr a b)).1
  have hv (a b : Fin i.1) : den (rawEntry x (lab a) (lab b)) = (entry i a b).2 :=
    Option.some.inj (decode_pair_fields (rawEq hx hr a b)).2
  simp only [Bool.and_eq_true, positionsEq hx hr.1, each, List.mem_finRange, true_implies,
    symmetric, show ∀ c a, F (pack c a) = c from firstFrame_delimit,
    show ∀ c a, R (pack c a) = a from afterFrame_delimit, hu, hv, hL, decide_eq_true_eq, and_assoc]

private theorem polyWf : IsPolyTime wfOK := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have m := r.comp f
  have hp : IsPolyTime fun s => decide (0 < den (R s)) := polyNatLt (polyConst []) (r.comp r)
  have hr : IsPolyTime fun s => frameCountEq (F s) (R s) &&
      allF (fun _ q => decide (0 < den q)) [] (R s) :=
    combine Bool.and (polyFrameCountEq f r)
      (polyAllF (P := fun _ q => decide (0 < den q)) hp (polyConst []) r)
  have hr' : IsPolyTime rowsOK := combine Bool.and (polyFrameCountEq f m)
    (polyAllF (P := fun n t => frameCountEq n t &&
      allF (fun _ q => decide (0 < den q)) [] t) hr f m)
  have hu := polyFrameAt r (polyFrameAt (f.comp r) ((f.comp f).comp m))
  have hv := polyFrameAt (f.comp r) (polyFrameAt r ((f.comp f).comp m))
  have hs : IsPolyTime fun s => symmetric (F s) (R s) := by
    have he := polyNatEq (polyEncodeMul (hu.comp f) (hv.comp r))
      (polyEncodeMul (hv.comp f) (hu.comp r))
    simp only [decode_encodeNat] at he
    exact he
  have hd := polyNatEq ((polyFrameAt r (polyFrameAt r (f.comp m))).comp f) (polyConst [])
  have hid : IsPolyTime (fun x : W => x) := ⟨Turing.idComputableInPolyTime _⟩
  exact combine Bool.and hr' (combine Bool.and (combine Bool.and
    (polyAllF (P := fun c a => decide (val (rawEntry c a a) = 0)) hd hid polyPositions)
    (polyAllF (P := fun c a => allF symmetric (pack c a) (positions c))
      (polyAllF hs (polyPack f r) (f.comp polyPositions)) hid polyPositions))
    (polyNatLt (polyConst []) ((r.comp r).comp r)))

private def labelsOK (x a b : W) :=
  let ls := F a ++ F b
  frameCountEq (F x) ls && allF (fun l j => anyF (fun k p =>
    decide (decodeNat k = val p)) j l) ls (positions x)

private theorem labelsIff {x : W} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    (t : UTree (Fin i.1)) : labelsOK x (record t.left) (record t.right) = true ↔
      t.labels.Perm (List.finRange i.1) := by
  let ls := t.left.leaves ++ t.right.leaves
  have he : frames leafCode t.left.leaves ++ frames leafCode t.right.leaves =
      frames leafCode ls := by simp [ls, frames]
  have hn : decodeNat (F x) = i.1 := Option.some.inj (decode_pair_fields hx).1
  have ht : t.labels = ls.map Prod.fst := by simp [ls, UTree.labels]
  simp only [labelsOK, record, show ∀ c a, F (pack c a) = c from firstFrame_delimit,
    he, frameCountEq, parse, List.length_map, hn, positionsEq hx hw.1, Bool.and_eq_true,
    decide_eq_true_eq, each, pick, List.mem_finRange, true_implies]
  simp only [leafCode, val, pack, F, firstFrame_delimit, lab, decode_encodeNat, Fin.val_inj, ht]
  constructor
  · rintro ⟨hl, h⟩
    apply List.Perm.symm
    refine (List.subperm_of_subset (List.nodup_finRange _) ?_).perm_of_length_le (by simp [hl])
    intro a _
    obtain ⟨p, hp, he⟩ := h a
    exact List.mem_map.mpr ⟨p, hp, he.symm⟩
  · intro h
    refine ⟨by simpa using h.length_eq, fun a => ?_⟩
    obtain ⟨p, hp, he⟩ := List.mem_map.mp (h.mem_iff.mpr (List.mem_finRange a))
    exact ⟨p, hp, he.symm⟩

-- Clear all denominators at once. A witness gives a common scale and the exact scaled
-- contribution of each pair, in the same order as the tree's pair stream.
private def num (i : Inst) (p : Pr i.1) := (entry i p.1 p.2.1).1 * 2
private def divisor (i : Inst) (p : Pr i.1) := (entry i p.1 p.2.1).2 * 2 ^ p.2.2.2
private def Scaled (i : Inst) (d : ℕ) (p : Pr i.1) (w : ℕ) := w * divisor i p = d * num i p
private def Paid (i : Inst) (t : UTree (Fin i.1)) (d : ℕ) (ws : List ℕ) :=
  0 < d ∧ List.Forall₂ (Scaled i d) t.pairs ws ∧ ws.sum * i.2.2.2 ≤ d * i.2.2.1

private theorem entryPos {i : Inst} (hw : WellFormed i) (a b : Fin i.1) :
    0 < (entry i a b).2 := by
  have ha : a.val < i.2.1.length := by rw [hw.1]; exact a.isLt
  have hr := hw.2.1 _ (List.getElem_mem ha)
  have hb : b.val < i.2.1[a.val].length := by rw [hr.1]; exact b.isLt
  simpa [entry, List.getD_eq_getElem?_getD, ha, hb] using hr.2 _ (List.getElem_mem hb)

private theorem divisorPos {i : Inst} (hw : WellFormed i) (p : Pr i.1) : 0 < divisor i p :=
  Nat.mul_pos (entryPos hw _ _) (by positivity)

private theorem valueIff {i : Inst} (hw : WellFormed i) {t : UTree (Fin i.1)}
    {d : ℕ} {ws : List ℕ} (hd : 0 < d) (hp : List.Forall₂ (Scaled i d) t.pairs ws) :
    ws.sum * i.2.2.2 ≤ d * i.2.2.1 ↔ t.bmeLength (dissim i) ≤ (i.2.2.1 : ℝ) / i.2.2.2 := by
  have hsym (a b : Fin i.1) : dissim i b a = dissim i a b := by
    apply (div_eq_div_iff (by exact_mod_cast (entryPos hw b a).ne')
      (by exact_mod_cast (entryPos hw a b).ne')).mpr
    exact_mod_cast hw.2.2.2.1 b a
  have hs : (ws.sum : ℝ) = (d : ℝ) * t.bmeLength (dissim i) := by
    unfold UTree.bmeLength
    rw [Nat.cast_list_sum, ← List.sum_map_mul_left]
    generalize t.pairs = ps at hp ⊢
    induction hp with
    | nil => simp
    | @cons p w ps ws he _ ih =>
      simp only [List.map_cons, List.sum_cons, ih, hsym p.1 p.2.1]
      congr 1
      have hh : (w : ℝ) * ((entry i p.1 p.2.1).2 * (2 : ℝ) ^ p.2.2.2) =
          d * ((entry i p.1 p.2.1).1 * (2 : ℝ)) := by
        unfold Scaled divisor num at he
        exact_mod_cast he
      have hb : (0 : ℝ) < (entry i p.1 p.2.1).2 := by exact_mod_cast entryPos hw _ _
      unfold pauplinCoeff dissim
      field_simp
      nlinarith only [hh]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : (0 : ℝ) < i.2.2.2 := by exact_mod_cast hw.2.2.2.2
  rw [le_div_iff₀ hL, ← mul_le_mul_iff_right₀ hd', ← mul_assoc, ← hs]
  exact_mod_cast Iff.rfl

private def weightOK (c p w : W) :=
  let u := rawEntry (F c) (F p) (F (R p))
  decide (decodeNat w * (den u * decodeNat (R (R p))) = decodeNat (R c) * (val u * 2))

private def scoreOK (x d ws ps : W) :=
  (decide (0 < decodeNat d) && all2 weightOK (pack x d) ps ws) &&
    decide (decodeNat (F (Partition.reduceToSubsetSum ws)) * den (R (R x)) ≤
      decodeNat d * val (R (R x)))

private theorem weightIff {x : W} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    (d : W) (ps : List (Pr i.1)) (bs : List W) :
    all2 weightOK (pack x d) (frames pairCode ps) (frames id bs) = true ↔
      List.Forall₂ (Scaled i (decodeNat d)) ps (bs.map decodeNat) := by
  have hw' (p : Pr i.1) (w : W) : weightOK (pack x d) (pairCode p) w = true ↔
      Scaled i (decodeNat d) p (decodeNat w) := by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (rawEq hx ⟨hw.1, hw.2.1⟩ p.1 p.2.1)
    simp only [weightOK, pairCode, F, R, pack, firstFrame_delimit, afterFrame_delimit,
      decode_encodeNat, den, val, decide_eq_true_eq, Scaled, divisor, num]
    rw [Option.some.inj h₁, Option.some.inj h₂]
    rfl
  simp only [all2, parse, List.map_id, List.length_map, Bool.and_eq_true, decide_eq_true_eq]
  induction ps generalizing bs with
  | nil => cases bs <;> simp
  | cons p ps ih =>
    cases bs with
    | nil => simp
    | cons b bs => simp [hw', ← ih, and_left_comm]

private theorem scoreIff {x : W} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    (d : W) (t : UTree (Fin i.1)) {ws : W} {ns : List ℕ} (h : bitDecode ws = some ns) :
    scoreOK x d ws (frames pairCode t.pairs) = true ↔ Paid i t (decodeNat d) ns := by
  have hsum : decodeNat (F (Partition.reduceToSubsetSum ws)) = ns.sum := by
    simp [Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS, F]
  have ha := decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2
  simp only [scoreOK, hsum, val, den, Option.some.inj ha.1, Option.some.inj ha.2,
    Paid, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [show ws = frames id bs by simpa [frames, List.flatMap_def] using blocks_decode_sound hb,
    weightIff hx hw]

private theorem polyScore {x d ws ps : W → W} (hx : IsPolyTime x) (hd : IsPolyTime d)
    (hw : IsPolyTime ws) (hp : IsPolyTime ps) :
    IsPolyTime fun s => scoreOK (x s) (d s) (ws s) (ps s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have p := r.comp f
  have w := r.comp r
  have m := ((f.comp f).comp r).comp f
  have u := polyFrameAt ((p.comp r).comp f) (polyFrameAt (p.comp f) m)
  have ht : IsPolyTime fun s => weightOK (F s) (F (R s)) (R (R s)) := by
    have he := polyNatEq (polyEncodeMul w (polyEncodeMul (u.comp r) ((p.comp r).comp r)))
      (polyEncodeMul (f.comp r) (polyEncodeMul (u.comp f) (polyConst (encodeNat 2))))
    simp only [decode_encodeNat] at he
    exact he
  have hL := (hx.comp r).comp r
  exact combine Bool.and (combine Bool.and (polyNatLt (polyConst []) hd)
    (polyAll2 ht (polyPack hx hd) hp hw)) (polyNatMulLe
      ((hw.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp f)
      (hL.comp r) hd (hL.comp f))

private abbrev table (w : W) := R (R w)
private abbrev costs (w : W) := F (R w)
private def atRoot (c a b : W) := labelsOK (F c) a b &&
  scoreOK (F c) (F (R c)) (costs (R c)) (joinPairs 1 a b)
private def findRight (e a : W) :=
  anyF (fun u b => atRoot (F u) (R u) b) (pack e a) (table (R e))
private def verify (p : W × W) :=
  ((bitDecode (α := Inst) p.1).isSome && wfOK p.1) &&
  ((bitDecode (α := List ℕ) (costs p.2)).isSome &&
  (allF derived (pack (F p.1) (table p.2)) (table p.2) &&
    anyF findRight (pack p.1 p.2) (table p.2)))

private theorem polyLabels {x a b : W → W} (hx : IsPolyTime x) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => labelsOK (x s) (a s) (b s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have hs := polyAppend (ha.comp f) (hb.comp f)
  have hh := polyAnyF (P := fun k p => decide (decodeNat k = val p))
    (polyNatEq f (r.comp f)) r f
  exact combine Bool.and (polyFrameCountEq (hx.comp f) hs)
    (polyAllF (P := fun l j => anyF (fun k p => decide (decodeNat k = val p)) j l)
      hh hs (hx.comp polyPositions))

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have a := f.comp r
  have x := (f.comp f).comp f
  have w := (f.comp f).comp r
  have hr : IsPolyTime fun s => atRoot (F (F s)) (R (F s)) (R s) :=
    combine Bool.and (polyLabels x a r)
      (polyScore x (w.comp f) ((w.comp r).comp f) (polyJoinPairs 1 a r))
  have hf : IsPolyTime fun s => findRight (F s) (R s) :=
    polyAnyF (P := fun u b => atRoot (F u) (R u) b) hr (polyPack f r) ((a.comp r).comp r)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := f.comp hu
  have hw := r.comp hu
  have ht := (hw.comp r).comp r
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list hp)) hp)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hx.comp polyWf))
    (combine Bool.and (polyDecodable_list polyDecodable_nat _ ((hw.comp r).comp f))
      (combine Bool.and (polyAllF polyDerived (polyPack (hx.comp f) ht) ht)
        (polyAnyF hf (polyPack hx hw) ht)))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = pack (bitEncode x) (bitEncode w) := rfl
  simp only [he, verify, pack, F, Function.comp_apply, firstFrame_delimit,
    afterFrame_delimit, unframeBits_encode]

private theorem atRootIff {x w : W} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) {ns : List ℕ} (hc : bitDecode (costs w) = some ns)
    (t : UTree (Fin i.1)) :
    atRoot (pack x w) (record t.left) (record t.right) = true ↔
      t.labels.Perm (List.finRange i.1) ∧ Paid i t (decodeNat (F w)) ns := by
  simp only [atRoot, show ∀ c a, F (pack c a) = c from firstFrame_delimit,
    show ∀ c a, R (pack c a) = a from afterFrame_delimit, Bool.and_eq_true,
    labelsIff hx hw t, rootEq t, scoreIff hx hw _ _ hc]

private theorem sound {x w : W} {i : Inst} (hx : bitDecode x = some i)
    (h : verify (x, w) = true) : WellFormed i ∧ BalancedMinimumEvolutionFeasible i := by
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and, wfIff hx,
    Option.isSome_iff_exists] at h
  obtain ⟨hw, ⟨ns, hc⟩, hz, h⟩ := h
  cases he : undelimitBlocks (table w) with
  | none => simp [allF, he] at hz
  | some ss =>
    have hc' := (closedIff _ _ he).mp hz
    have hn : decodeNat (F x) = i.1 := Option.some.inj (decode_pair_fields hx).1
    have get (a : W) (ha : a ∈ ss) : ∃ t : RTree (Fin i.1), a = record t := by
      rw [← hn]
      exact realize hc' ha
    simp only [anyF, he, findRight, show ∀ c a, R (pack c a) = a from afterFrame_delimit,
      show ∀ c a, F (pack c a) = c from firstFrame_delimit, List.any_eq_true] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    obtain ⟨l, rfl⟩ := get a ha
    obtain ⟨r, rfl⟩ := get b hb
    let t : UTree (Fin i.1) := ⟨l, 0, r⟩
    obtain ⟨hl, hd, hp, hv⟩ := (atRootIff hx hw hc t).mp h
    exact ⟨hw, t, hl, (valueIff hw (t := t) hd hp).mp hv⟩

private def witness {n : ℕ} (t : UTree (Fin n)) (d : ℕ) (ws : List ℕ) :=
  pack (encodeNat d) (pack (bitEncode ws) (frames id (trace t.left ++ trace t.right)))

private theorem accept {x : W} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    {t : UTree (Fin i.1)} (hl : t.labels.Perm (List.finRange i.1))
    {d : ℕ} {ws : List ℕ} (hp : Paid i t d ws) : verify (x, witness t d ws) = true := by
  let w := witness t d ws
  have hc : bitDecode (costs w) = some ws := by
    simp [w, costs, witness, F, R, pack]
  have hz : undelimitBlocks (table w) = some (trace t.left ++ trace t.right) := by
    simp only [w, table, witness, R, pack, afterFrame_delimit, parse, List.map_id]
  have hn : decodeNat (F x) = i.1 := Option.some.inj (decode_pair_fields hx).1
  have ht (a : RTree (Fin i.1)) : Closed (F x) (trace a) := by
    revert a
    rw [← hn]
    exact traceClosed _
  have hclosed : Closed (F x) (trace t.left ++ trace t.right) := by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · rcases ht t.left s h with h | ⟨a, ha, b, hb, h⟩
      · exact .inl h
      · exact .inr ⟨a, by simp [ha], b, by simp [hb], h⟩
    · rcases ht t.right s h with h | ⟨a, ha, b, hb, h⟩
      · exact .inl h
      · exact .inr ⟨a, by simp [ha], b, by simp [hb], h⟩
  change verify (x, w) = true
  simp only [verify, hx, hc, Option.isSome_some, Bool.and_eq_true, true_and,
    wfIff hx, closedIff _ _ hz, anyF, findRight, hz, List.any_eq_true,
    show ∀ c a, R (pack c a) = a from afterFrame_delimit,
    show ∀ c a, F (pack c a) = c from firstFrame_delimit]
  refine ⟨hw, hclosed, _, List.mem_append_left _ (topMem t.left), _,
    List.mem_append_right _ (topMem t.right), (atRootIff hx hw hc t).mpr ⟨hl, ?_⟩⟩
  simpa [w, witness, F, pack] using hp

private def Within {n : ℕ} (ps : List (Pr n)) (m : ℕ) :=
  ps.length ≤ m * m ∧ ∀ p ∈ ps, p.2.2.2 ≤ m

private theorem pairBounds {n : ℕ} {l r : RTree (Fin n)}
    (hl : Within l.pairs l.leaves.length) (hr : Within r.pairs r.leaves.length)
    (dl : ∀ p ∈ l.leaves, p.2.2 < l.leaves.length)
    (dr : ∀ q ∈ r.leaves, q.2.2 < r.leaves.length)
    (d : Lf n → Lf n → ℝ) (k : ℕ) (hk : k ≤ 2) :
    Within (l.pairs ++ r.pairs ++ l.leaves.flatMap fun p =>
      r.leaves.map fun q => (p.1, q.1, d p q, p.2.2 + q.2.2 + k))
      (l.leaves.length + r.leaves.length) := by
  constructor
  · simp only [List.length_append, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, Nat.add_mul, Nat.mul_add]
    have := hl.1
    have := hr.1
    omega
  · intro p hp
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hp
    rcases hp with (hp | hp) | ⟨a, ha, b, hb, rfl⟩
    · exact (hl.2 _ hp).trans (Nat.le_add_right _ _)
    · exact (hr.2 _ hp).trans (Nat.le_add_left _ _)
    · have := dl a ha
      have := dr b hb
      dsimp
      omega

private theorem treeBounds {n : ℕ} (t : RTree (Fin n)) :
    Within t.pairs t.leaves.length ∧ (∀ p ∈ t.leaves, p.2.2 < t.leaves.length) ∧
    (trace t).length < 2 * t.leaves.length := by
  induction t with
  | leaf => simp [RTree.leaves, RTree.pairs, Within, trace]
  | node u l v r il ir =>
    simp only [RTree.leaves, List.length_append, List.length_map]
    refine ⟨pairBounds il.1 ir.1 il.2.1 ir.2.1 (fun p q => p.2.1 + u + v + q.2.1) 2 le_rfl,
      ?_, ?_⟩
    · intro p hp
      simp only [List.mem_append, List.mem_map] at hp
      rcases hp with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · have := il.2.1 a ha
        have := leavesPos r
        dsimp
        omega
      · have := ir.2.1 b hb
        have := leavesPos l
        dsimp
        omega
    · simp only [trace, List.length_append, List.length_cons]
      have := il.2.2
      have := ir.2.2
      omega

private theorem framesBound {α : Type} (f : α → W) (xs : List α) (m : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ m) : (frames f xs).length ≤ xs.length * (2 * m + 1) := by
  induction xs with
  | nil => simp [frames]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih fun b hb => h b (by simp [hb])
    change (delimit (f a) ++ frames f xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul xs.length]
    omega

private abbrev recordBound (N : ℕ) :=
  2 * (N * (2 * (3 * N + 2) + 1)) + 1 + N * N * (2 * (5 * N + 3) + 1)

private theorem recordLength {n N : ℕ} (hn : n ≤ N) (t : RTree (Fin n))
    (ht : t.leaves.length ≤ N) : (record t).length ≤ recordBound N := by
  have hv (x : Fin n) : x.val.size ≤ N := Nat.size_le.mpr
    ((x.isLt.trans_le hn).trans Nat.lt_two_pow_self)
  obtain ⟨⟨hs, hp⟩, hl, -⟩ := treeBounds t
  have ha := framesBound leafCode t.leaves (3 * N + 2) fun p h => by
    simp only [leafCode, pack, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat, Nat.size_pow]
    have := hv p.1
    have := hl p h
    omega
  have hb := framesBound pairCode t.pairs (5 * N + 3) fun p h => by
    simp only [pairCode, pack, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat, Nat.size_pow]
    have := hv p.1
    have := hv p.2.1
    have := hp p h
    omega
  have h₁ := ha.trans (Nat.mul_le_mul_right _ ht)
  have h₂ := hb.trans (Nat.mul_le_mul_right _ (hs.trans (Nat.mul_le_mul ht ht)))
  simp only [record, pack, List.length_append, length_delimit, recordBound]
  omega

private theorem inTrace {n N : ℕ} (hn : n ≤ N) (t : RTree (Fin n))
    (ht : t.leaves.length ≤ N) (a : W) (ha : a ∈ trace t) : a.length ≤ recordBound N := by
  induction t with
  | leaf x =>
    rw [trace, List.mem_singleton] at ha
    exact ha ▸ recordLength hn _ ht
  | node u l v r il ir =>
    simp only [trace, List.mem_append, List.mem_cons] at ha
    rcases ha with (rfl | ha) | ha
    · exact recordLength hn _ ht
    · simp only [RTree.leaves, List.length_append, List.length_map] at ht
      exact il (by omega) ha
    · simp only [RTree.leaves, List.length_append, List.length_map] at ht
      exact ir (by omega) ha

private theorem inputWidth {x : W} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    (a b : Fin i.1) :
    (entry i a b).1.size ≤ x.length + 1 ∧ (entry i a b).2.size ≤ x.length + 1 := by
  have hf (j y : W) : (frameAt j y).length ≤ y.length := by
    unfold frameAt
    cases he : undelimitBlocks y with
    | none => simp
    | some bs =>
      rw [blocks_decode_sound he]
      clear he
      generalize decodeNat j = k
      induction bs generalizing k with
      | nil => simp [List.getD_eq_getElem?_getD]
      | cons b bs ih =>
        cases k with
        | zero => simp [List.getD_eq_getElem?_getD, length_delimit]; omega
        | succ k =>
          simp only [List.map_cons, List.flatten_cons, List.length_append]
          simpa [List.getD_eq_getElem?_getD] using (ih k).trans
            (Nat.le_add_left _ (delimit b).length)
  have h₀ : (matrix x).length ≤ x.length := by
    have := length_frames (R x)
    have := length_afterFrame_le x
    unfold matrix F R at *
    omega
  have h : (rawEntry x (lab a) (lab b)).length ≤ x.length :=
    (hf _ _).trans ((hf _ _).trans h₀)
  obtain ⟨ha, hb⟩ := decode_pair_fields (rawEq hx ⟨hw.1, hw.2.1⟩ a b)
  have h₁ := MinimumEquivalentDigraph.size_decodeNat_le (F (rawEntry x (lab a) (lab b)))
  have h₂ := MinimumEquivalentDigraph.size_decodeNat_le (R (rawEntry x (lab a) (lab b)))
  rw [Option.some.inj ha] at h₁
  rw [Option.some.inj hb] at h₂
  have := length_frames (rawEntry x (lab a) (lab b))
  unfold F at h₁
  unfold R at h₂
  exact ⟨h₁.trans (by omega), h₂.trans (by omega)⟩

private theorem mulSize (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

private theorem commonScale {x : W} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    {t : UTree (Fin i.1)} (hp : Within t.pairs x.length) :
    ∃ d ws, 0 < d ∧ List.Forall₂ (Scaled i d) t.pairs ws ∧
      d.size ≤ 1 + x.length * x.length * (2 * x.length + 2) ∧
      ∀ w ∈ ws, w.size ≤ d.size + (x.length + 3) := by
  let ds := t.pairs.map (divisor i)
  let d := ds.prod
  let pay := fun p => d / divisor i p * num i p
  have hd : 0 < d := List.prod_pos fun a ha => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp ha
    exact divisorPos hw _
  refine ⟨d, t.pairs.map pay, hd, ?_, ?_, ?_⟩
  · have h (p) (hp : p ∈ t.pairs) : Scaled i d p (pay p) := by
      have hdiv : divisor i p ∣ d := List.dvd_prod (List.mem_map_of_mem hp)
      unfold Scaled pay
      rw [mul_right_comm, Nat.div_mul_cancel hdiv]
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact h
  · have hs (ps : List (Pr i.1)) (hs : ∀ p ∈ ps, p.2.2.2 ≤ x.length) :
        (ps.map (divisor i)).prod.size ≤ 1 + ps.length * (2 * x.length + 2) := by
      induction ps with
      | nil => simp
      | cons p ps ih =>
        have h₁ := hs p (by simp)
        have h₂ := (inputWidth hx hw p.1 p.2.1).2
        have h₃ := ih (fun a ha => hs a (by simp [ha]))
        rw [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul]
        apply (mulSize _ _).trans
        have h₄ := mulSize (entry i p.1 p.2.1).2 (2 ^ p.2.2.2)
        rw [Nat.size_pow] at h₄
        simp only [divisor] at h₃ ⊢
        omega
    exact (hs t.pairs hp.2).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp.1) _)
  · intro w h
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
    apply (mulSize _ _).trans
    refine Nat.add_le_add (Nat.size_le_size (Nat.div_le_self _ _)) ((mulSize _ _).trans ?_)
    have := (inputWidth hx hw p.1 p.2.1).1
    change (entry i p.1 p.2.1).1.size + 2 ≤ _
    omega

open Polynomial (X C) in
private noncomputable def bound : Polynomial ℕ :=
  let m := C 2 * (X * (C 2 * (C 3 * X + C 2) + 1)) + 1 +
    X * X * (C 2 * (C 5 * X + C 3) + 1)
  let d := 1 + X * X * (C 2 * X + C 2)
  C 2 * d + 1 + (C 2 * (X * X * (C 2 * (d + (X + C 3)) + 1)) + 1 +
    C 2 * X * (C 2 * m + 1))

private theorem complete {x : W} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : BalancedMinimumEvolutionFeasible i) :
    ∃ w, w.length ≤ bound.eval x.length ∧ verify (x, w) = true := by
  obtain ⟨t, ht, hv⟩ := hf
  have hn : i.1 ≤ x.length := hw.1 ▸ decoded_middle_list_length_le hx
  have hl : t.left.leaves.length + t.right.leaves.length ≤ x.length := by
    simpa [UTree.labels] using ht.length_eq.le.trans
      (show (List.finRange i.1).length ≤ x.length by simpa using hn)
  obtain ⟨pl, dl, tl⟩ := treeBounds t.left
  obtain ⟨pr, dr, tr⟩ := treeBounds t.right
  have hps : Within t.pairs x.length := by
    have h := pairBounds pl pr dl dr (fun p q => p.2.1 + t.len + q.2.1) 1 (by decide)
    exact ⟨h.1.trans (Nat.mul_le_mul hl hl), fun p hp => (h.2 p hp).trans hl⟩
  obtain ⟨d, ws, hd, hp, hdb, hwb⟩ := commonScale hx hw (t := t) hps
  refine ⟨witness t d ws, ?_, accept hx hw ht ⟨hd, hp, (valueIff hw (t := t) hd hp).mpr hv⟩⟩
  let D := 1 + x.length * x.length * (2 * x.length + 2)
  have hs := list_nat_encode_length_le ws (D + (x.length + 3)) fun w h =>
    (hwb w h).trans (Nat.add_le_add_right hdb _)
  have hwlen := hs.trans (Nat.mul_le_mul_right _ (hp.length_eq.symm.le.trans hps.1))
  have hrec := framesBound id (trace t.left ++ trace t.right) (recordBound x.length) fun a ha => by
    rcases List.mem_append.mp ha with h | h
    · exact inTrace hn t.left (by omega) a h
    · exact inTrace hn t.right (by omega) a h
  have htl : (trace t.left ++ trace t.right).length ≤ 2 * x.length := by
    rw [List.length_append]
    omega
  have htab := hrec.trans (Nat.mul_le_mul_right _ htl)
  simp only [witness, pack, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
    bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hdb) _)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hwlen) _) htab)

/-- **BALANCED MINIMUM EVOLUTION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem balancedMinimumEvolution_mem_NP :
    balancedMinimumEvolutionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [balancedMinimumEvolutionDec, hx, verify]
  | some i =>
    simp only [balancedMinimumEvolutionDec, hx, decide_eq_true_eq]
    exact ⟨fun h => complete hx h.1 h.2, fun ⟨_, _, h⟩ => sound hx h⟩

end MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution
