/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GridIntersectionGraphRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup

/-!
# Grid intersection graph recognition belongs to NP

One certificate row per edge gives the edge and two segments. We compare *all* pairs of
rows, so any occurrence of a vertex supplies a usable segment. The verifier never iterates
over a binary side size. Isolated vertices get fresh points only in the soundness proof.
For completeness, ranking the six coordinates per edge suffices even for degenerate segments.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GridIntersectionGraphRecognition

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameCount
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ
private abbrev Segment := ℕ × ℕ × ℕ
private abbrev Instance := GridIntersectionGraphRecognitionInstance

-- These projections are total even for noncanonical certificate payloads.
private def edge (b : Bits) : Edge := (decodeNat (firstFrame b), decodeNat (afterFrame b))
private def segment (b : Bits) : Segment := (decodeNat (firstFrame b), edge (afterFrame b))
private def key (r : Bits) : Edge := edge (firstFrame r)
private def horiz (r : Bits) : Segment := segment (firstFrame (afterFrame r))
private def vert (r : Bits) : Segment := segment (afterFrame (afterFrame r))

private def separate (s t : Segment) : Prop :=
  s.1 ≠ t.1 ∨ s.2.2 < t.2.1 ∨ t.2.2 < s.2.1

private def meet (s t : Segment) : Prop :=
  s.2.1 ≤ t.1 ∧ t.1 ≤ s.2.2 ∧ t.2.1 ≤ s.1 ∧ s.1 ≤ t.2.2

private def Valid (i : Instance) (rs : List Bits) : Prop :=
  WellFormed i ∧ rs.map key = i.2.2 ∧
  (∀ r ∈ rs, (horiz r).2.1 ≤ (horiz r).2.2 ∧ (vert r).2.1 ≤ (vert r).2.2) ∧
  ∀ r ∈ rs, ∀ s ∈ rs,
    ((key r).1 ≠ (key s).1 → separate (horiz r) (horiz s)) ∧
    ((key r).2 ≠ (key s).2 → separate (vert r) (vert s)) ∧
    (((key r).1, (key s).2) ∈ i.2.2 ↔ meet (horiz r) (vert s))

/-! ### From rows to a drawing -/

-- On one side choose any incident row, or a point with fresh fixed coordinate.
private theorem drawSide (rs : List Bits) (k : Bits → ℕ) (p : Bits → Segment) (n B : ℕ)
    (hb : ∀ r ∈ rs, (p r).1 ≤ B ∧ (p r).2.2 ≤ B)
    (ho : ∀ r ∈ rs, (p r).2.1 ≤ (p r).2.2)
    (hd : ∀ r ∈ rs, ∀ s ∈ rs, k r ≠ k s → separate (p r) (p s)) :
    ∃ f : Fin n → Segment, (∀ u, (f u).2.1 ≤ (f u).2.2) ∧
      (∀ u v, u ≠ v → separate (f u) (f v)) ∧ (∀ u, (f u).2.2 ≤ B) ∧
      ∀ u, (∃ r ∈ rs, k r = u.val ∧ f u = p r) ∨
        ((∀ r ∈ rs, k r ≠ u.val) ∧ B < (f u).1) := by
  classical
  let f (u : Fin n) := if h : ∃ r ∈ rs, k r = u.val then p h.choose else (B + 1 + u.val, 0, 0)
  have casesOf (u : Fin n) : (∃ r ∈ rs, k r = u.val ∧ f u = p r) ∨
      ((∀ r ∈ rs, k r ≠ u.val) ∧ f u = (B + 1 + u.val, 0, 0)) := by
    unfold f
    split
    · rename_i h
      exact .inl ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
    · rename_i h
      exact .inr ⟨fun r hr he => h ⟨r, hr, he⟩, rfl⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro u
    rcases casesOf u with ⟨r, hr, -, e⟩ | ⟨-, e⟩
    · rw [e]; exact ho r hr
    · rw [e]
  · intro u v huv
    have hne := mt Fin.ext huv
    rcases casesOf u with ⟨r, hr, er, e⟩ | ⟨-, e⟩ <;>
      rcases casesOf v with ⟨s, hs, es, d⟩ | ⟨-, d⟩ <;> rw [e, d]
    · exact hd r hr s hs (by rwa [er, es])
    · exact .inl (by have := (hb r hr).1; dsimp; omega)
    · exact .inl (by have := (hb s hs).1; dsimp; omega)
    · exact .inl (by dsimp; omega)
  · intro u
    rcases casesOf u with ⟨r, hr, -, e⟩ | ⟨-, e⟩
    · rw [e]; exact (hb r hr).2
    · rw [e]; exact Nat.zero_le _
  · intro u
    rcases casesOf u with h | ⟨h, e⟩
    · exact .inl h
    · exact .inr ⟨h, by rw [e]; dsimp; omega⟩

private theorem sound {i : Instance} {rs : List Bits} (h : Valid i rs) :
    WellFormed i ∧ GridIntersectionGraphRecognitionFeasible i := by
  obtain ⟨hw, he, ho, hp⟩ := h
  let bound (r : Bits) := (horiz r).1 + (horiz r).2.2 + (vert r).1 + (vert r).2.2
  let B := rs.toFinset.sup bound
  have hb (r : Bits) (hr : r ∈ rs) : bound r ≤ B := Finset.le_sup (List.mem_toFinset.mpr hr)
  obtain ⟨H, hH, dH, bH, cH⟩ := drawSide rs (fun r => (key r).1) horiz i.1 B
    (fun r hr => by have := hb r hr; unfold bound at this; omega)
    (fun r hr => (ho r hr).1) (fun r hr s hs => (hp r hr s hs).1)
  obtain ⟨V, hV, dV, bV, cV⟩ := drawSide rs (fun r => (key r).2) vert i.2.1 B
    (fun r hr => by have := hb r hr; unfold bound at this; omega)
    (fun r hr => (ho r hr).2) (fun r hr s hs => (hp r hr s hs).2.1)
  refine ⟨hw, H, V, hH, hV, dH, dV, fun u w => ?_⟩
  change _ ↔ meet (H u) (V w)
  rcases cH u with ⟨r, hr, er, e⟩ | ⟨hn, hu⟩
  · rcases cV w with ⟨s, hs, es, d⟩ | ⟨hn, hω⟩
    · rw [e, d, ← er, ← es]; exact (hp r hr s hs).2.2
    · rw [← he, List.mem_map]
      exact ⟨fun ⟨t, ht, et⟩ => (hn t ht (congrArg Prod.snd et)).elim,
        fun hm => (hω.not_ge (hm.2.1.trans (bH u))).elim⟩
  · rw [← he, List.mem_map]
    exact ⟨fun ⟨t, ht, et⟩ => (hn t ht (congrArg Prod.fst et)).elim,
      fun hm => (hu.not_ge (hm.2.2.2.trans (bV w))).elim⟩

/-! ### Ranking the coordinates of incident vertices -/

private def packSeg (s : Segment) : Bits :=
  delimit (encodeNat s.1) ++ (delimit (encodeNat s.2.1) ++ encodeNat s.2.2)

private def row (e : Edge) (h v : Segment) : Bits :=
  delimit (delimit (encodeNat e.1) ++ encodeNat e.2) ++ (delimit (packSeg h) ++ packSeg v)

private theorem readRow (e : Edge) (h v : Segment) :
    key (row e h v) = e ∧ horiz (row e h v) = h ∧ vert (row e h v) = v := by
  simp [key, horiz, vert, row, segment, edge, packSeg]

private def shrink (f : ℕ → ℕ) (s : Segment) : Segment := (f s.1, f s.2.1, f s.2.2)

private theorem compressed {i : Instance} (hw : WellFormed i)
    (hf : GridIntersectionGraphRecognitionFeasible i) :
    ∃ (H V : ℕ → Segment) (f : ℕ → ℕ), (∀ a, f a ≤ 6 * i.2.2.length) ∧
      Valid i (i.2.2.map fun e => row e (shrink f (H e.1)) (shrink f (V e.2))) := by
  obtain ⟨h, v, oh, ov, dh, dv, cross⟩ := hf
  let H (u : ℕ) : Segment := if hu : u < i.1 then h ⟨u, hu⟩ else (0, 0, 0)
  let V (w : ℕ) : Segment := if hv : w < i.2.1 then v ⟨w, hv⟩ else (0, 0, 0)
  let coords (e : Edge) := [(H e.1).1, (H e.1).2.1, (H e.1).2.2,
    (V e.2).1, (V e.2).2.1, (V e.2).2.2]
  let S := (i.2.2.flatMap coords).toFinset
  let f (a : ℕ) := S.sort.idxOf a
  have rank {a : ℕ} (ha : a ∈ S) : f a = ((S.orderIsoOfFin rfl).symm ⟨a, ha⟩).val :=
    (Finset.orderIsoOfFin_symm_apply S rfl ⟨a, ha⟩).symm
  have le {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) : f a ≤ f b ↔ a ≤ b := by
    rw [rank ha, rank hb]
    exact (S.orderIsoOfFin rfl).symm.le_iff_le
  have lt {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) : a < b → f a < f b :=
    fun hab => lt_of_not_ge (mt (le hb ha).mp hab.not_ge)
  have ne {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) : a ≠ b → f a ≠ f b :=
    fun hab he => hab (le_antisymm ((le ha hb).mp he.le) ((le hb ha).mp he.ge))
  have mem (e : Edge) (he : e ∈ i.2.2) :
      (H e.1).1 ∈ S ∧ (H e.1).2.1 ∈ S ∧ (H e.1).2.2 ∈ S ∧
      (V e.2).1 ∈ S ∧ (V e.2).2.1 ∈ S ∧ (V e.2).2.2 ∈ S := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, by simp [coords]⟩)
  refine ⟨H, V, f, fun a => ?_, hw, ?_, ?_, ?_⟩
  · calc
      f a ≤ S.sort.length := List.idxOf_le_length
      _ = S.card := Finset.length_sort _
      _ ≤ (i.2.2.flatMap coords).length := List.toFinset_card_le _
      _ = 6 * i.2.2.length := by
        simp [List.length_flatMap, coords, List.map_const', Nat.mul_comm]
  · simp [List.map_map, Function.comp_def, fun e h v => (readRow e h v).1]
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨-, a, b, -, c, d⟩ := mem e he
    obtain ⟨hu, hw'⟩ := hw.2 e he
    rw [(readRow ..).2.1, (readRow ..).2.2]
    exact ⟨(le a b).mpr (by simpa only [H, dite_eq_left hu] using oh ⟨_, hu⟩),
      (le c d).mpr (by simpa only [V, dite_eq_left hw'] using ov ⟨_, hw'⟩)⟩
  · intro r hr s hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
    obtain ⟨a, b, c, p, q, t⟩ := mem e he
    obtain ⟨a', b', c', p', q', t'⟩ := mem d hd
    obtain ⟨hu, hw'⟩ := hw.2 e he
    obtain ⟨hu', hw''⟩ := hw.2 d hd
    simp only [fun e h v => (readRow e h v).1, fun e h v => (readRow e h v).2.1,
      fun e h v => (readRow e h v).2.2, separate, meet, shrink]
    refine ⟨fun hn => ?_, fun hn => ?_, ?_⟩
    · apply Or.imp (ne a a') (Or.imp (lt c b') (lt c' b))
      simpa only [H, dite_eq_left hu, dite_eq_left hu'] using
        dh ⟨_, hu⟩ ⟨_, hu'⟩ (fun eq => hn (congrArg Fin.val eq))
    · apply Or.imp (ne p p') (Or.imp (lt t q') (lt t' q))
      simpa only [V, dite_eq_left hw', dite_eq_left hw''] using
        dv ⟨_, hw'⟩ ⟨_, hw''⟩ (fun eq => hn (congrArg Fin.val eq))
    · rw [le b p', le p' c, le q' a, le a t']
      simpa only [H, V, dite_eq_left hu, dite_eq_left hw''] using cross ⟨_, hu⟩ ⟨_, hw''⟩

private noncomputable def budget : Polynomial ℕ :=
  Polynomial.X * (Polynomial.C 200 * (Polynomial.X + 1))

private theorem short {i : Instance} {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    (H V : ℕ → Segment) {f : ℕ → ℕ} (hf : ∀ a, f a ≤ 6 * i.2.2.length) :
    let rs := i.2.2.map fun e => row e (shrink f (H e.1)) (shrink f (V e.2))
    (rs.map delimit).flatten.length ≤ budget.eval x.length := by
  have ha := (decode_pair_fields hx).1
  obtain ⟨hb, he⟩ := decode_pair_fields (decode_pair_fields hx).2
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have hn : i.2.2.length ≤ x.length :=
    (decoded_list_length_le he).trans ((length_afterFrame_le _).trans (length_afterFrame_le _))
  have size (b : Bits) : (decodeNat b).size ≤ b.length + 1 := by
    rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact length_normalizeNat_le b
  have sa : i.1.size ≤ x.length + 1 := by
    rw [← (show decodeNat (firstFrame x) = i.1 from Option.some.inj ha)]
    have := size (firstFrame x)
    omega
  have sb : i.2.1.size ≤ x.length + 1 := by
    rw [← (show decodeNat (firstFrame (afterFrame x)) = i.2.1 from Option.some.inj hb)]
    have := size (firstFrame (afterFrame x))
    omega
  have sf (a : ℕ) : (f a).size ≤ 6 * x.length :=
    Nat.size_le.mpr (lt_of_le_of_lt ((hf a).trans (Nat.mul_le_mul_left 6 hn))
      (Nat.lt_pow_self (by decide)))
  have sl (s : Segment) : (packSeg (shrink f s)).length ≤ 30 * x.length + 2 := by
    simp only [packSeg, shrink, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat]
    have := sf s.1
    have := sf s.2.1
    have := sf s.2.2
    omega
  intro rs
  simp only [List.length_flatten, budget, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  refine (List.sum_le_length_nsmul _ (200 * (x.length + 1)) ?_).trans ?_
  · intro n hn'
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hn'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨e, h, rfl⟩ := List.mem_map.mp hr
    have hu := (Nat.size_le_size (hw.2 e h).1.le).trans sa
    have hv := (Nat.size_le_size (hw.2 e h).2.le).trans sb
    have hh := sl (H e.1)
    have ht := sl (V e.2)
    simp only [row, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    omega
  · simpa only [rs, List.length_map, smul_eq_mul] using
      Nat.mul_le_mul_right (200 * (x.length + 1)) hn

/-! ### The bit-string verifier -/

private def same (a b : Edge) : Bool := decide (a.1 = b.1) && decide (a.2 = b.2)

private def aligned (_ e r : Bits) := same (edge e) (key r)

private def localCheck (x r : Bits) : Bool :=
  decide ((key r).1 < (edge x).1) && decide ((key r).2 < (edge (afterFrame x)).1) &&
    !decide ((horiz r).2.2 < (horiz r).2.1) && !decide ((vert r).2.2 < (vert r).2.1)

private def apart (s t : Segment) : Bool :=
  !decide (s.1 = t.1) || decide (s.2.2 < t.2.1) || decide (t.2.2 < s.2.1)

private def crosses (s t : Segment) : Bool :=
  !decide (t.1 < s.2.1) && !decide (s.2.2 < t.1) &&
    !decide (s.1 < t.2.1) && !decide (t.2.2 < s.1)

private def incident (c r : Bits) : Bool :=
  same ((key (firstFrame c)).1, (key (afterFrame c)).2) (key r)

-- A final one bit makes the whole row an injective binary numeral. Equal decoded edges
-- must have identical rows; the frame multiplicity check then rules out duplicate edges.
private def compatible (w r s : Bits) : Bool :=
  (!same (key r) (key s) || decide (decodeNat (r ++ [true]) = decodeNat (s ++ [true]))) &&
  (decide ((key r).1 = (key s).1) || apart (horiz r) (horiz s)) &&
  (decide ((key r).2 = (key s).2) || apart (vert r) (vert s)) &&
  (anyF incident (delimit r ++ s) w == crosses (horiz r) (vert s))

private def against (c s : Bits) : Bool := compatible (afterFrame c) (firstFrame c) s

private def allAgainst (w r : Bits) : Bool := allF against (delimit r ++ w) w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome &&
    all2 aligned [] (afterFrame (afterFrame q.1)) q.2 &&
    countCheck false q.2 [true, true] && allF localCheck q.1 q.2 && allF allAgainst q.2 q.2

private theorem alignment {x w : Bits} {es : List Edge} {rs : List Bits}
    (hx : bitDecode x = some es) (hw : undelimitBlocks w = some rs) :
    all2 aligned [] x w = true ↔ rs.map key = es := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some es at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  simp only [all2, hb, hw]
  clear hx hb hw
  replace hm := List.mapM_eq_some_iff_forall₂.mp hm
  revert rs
  induction hm with
  | nil => intro rs; cases rs <;> simp
  | @cons b e bs es h _ ih =>
    intro rs
    have he : edge b = e := Prod.ext (Option.some.inj (decode_pair_fields h).1)
      (Option.some.inj (decode_pair_fields h).2)
    cases rs with
    | nil => simp
    | cons r rs =>
      have ha : aligned [] b r = true ↔ key r = e := by
        rw [eq_comm (a := key r)]
        simp only [aligned, he, same, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
      have hi : (decide (bs.length = rs.length) &&
          (bs.zip rs).all fun p => aligned [] p.1 p.2) = true ↔ rs.map key = es := @ih rs
      rw [List.map_cons, List.cons.injEq, ← hi]
      simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, decide_eq_true_eq, ha, and_left_comm]

private theorem compatible_iff {w : Bits} {rs : List Bits} (hw : undelimitBlocks w = some rs)
    (r s : Bits) : compatible w r s = true ↔
      (key r = key s → r = s) ∧
      ((key r).1 ≠ (key s).1 → separate (horiz r) (horiz s)) ∧
      ((key r).2 ≠ (key s).2 → separate (vert r) (vert s)) ∧
      (((key r).1, (key s).2) ∈ rs.map key ↔ meet (horiz r) (vert s)) := by
  have he : decodeNat (r ++ [true]) = decodeNat (s ++ [true]) ↔ r = s := by
    refine ⟨fun h => ?_, by rintro rfl; rfl⟩
    have := congrArg encodeNat h
    simpa [← normalizeNat_eq_encode_decode, normalizeNat] using this
  have same_iff (a b : Edge) : same a b = true ↔ a = b := by simp [same, Prod.ext_iff]
  have hc : (anyF incident (delimit r ++ s) w == crosses (horiz r) (vert s)) = true ↔
      (((key r).1, (key s).2) ∈ rs.map key ↔ meet (horiz r) (vert s)) := by
    rw [beq_iff_eq, Bool.eq_iff_iff]
    apply iff_congr
    · simp only [anyF, hw, List.any_eq_true, incident, firstFrame_delimit, afterFrame_delimit,
        same_iff, List.mem_map, eq_comm (b := key _)]
    · simp [crosses, meet, and_assoc]
  have ha (u v : Segment) : apart u v = true ↔ separate u v := by
    simp [apart, separate, or_assoc]
  simp only [compatible, Bool.and_eq_true, hc, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, same_iff, decide_eq_true_eq, he, ha, and_assoc, imp_iff_not_or,
    not_not]

private theorem verify_iff {x w : Bits} {i : Instance} {rs : List Bits}
    (hx : bitDecode x = some i) (hw : undelimitBlocks w = some rs) :
    verify (x, w) = true ↔ Valid i rs := by
  have ha : (edge x).1 = i.1 := Option.some.inj (decode_pair_fields hx).1
  obtain ⟨hb, he⟩ := decode_pair_fields (decode_pair_fields hx).2
  have hb' : (edge (afterFrame x)).1 = i.2.1 := Option.some.inj hb
  have hn : countCheck false w [true, true] = true ↔ rs.Nodup := by
    simp only [countCheck, hw, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
      List.length_cons, List.length_nil, List.nodup_iff_count_le_one]
    constructor
    · intro h r
      by_cases hr : r ∈ rs
      · have := h r hr; omega
      · rw [List.count_eq_zero_of_not_mem hr]; decide
    · intro h r _; have := h r; omega
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and, alignment he hw, hn,
    allF, hw, List.all_eq_true, localCheck, ha, hb', decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, allAgainst, against, firstFrame_delimit, afterFrame_delimit,
    compatible_iff hw]
  constructor
  · rintro ⟨⟨⟨heq, hd⟩, hl⟩, hp⟩
    refine ⟨⟨?_, ?_⟩, heq, fun r hr => ⟨(hl r hr).1.2, (hl r hr).2⟩, ?_⟩
    · rw [← heq, List.nodup_map_iff_inj_on hd]
      exact fun r hr s hs => (hp r hr s hs).1
    · intro e he'
      rw [← heq] at he'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he'
      exact (hl r hr).1.1
    · intro r hr s hs
      rw [← heq]
      exact (hp r hr s hs).2
  · rintro ⟨⟨hd, hbnd⟩, heq, hl, hp⟩
    rw [← heq] at hd hbnd hp
    refine ⟨⟨⟨heq, hd.of_map key⟩, ?_⟩, fun r hr s hs =>
      ⟨List.inj_on_of_nodup_map hd hr hs, hp r hr s hs⟩⟩
    exact fun r hr => ⟨⟨hbnd _ (List.mem_map_of_mem hr), (hl r hr).1⟩, (hl r hr).2⟩

/-! ### Polynomial time on all bit strings -/

private theorem polyApart {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => apart (segment (a x)) (segment (b x)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  exact combine Bool.or (combine Bool.or (polyNotB (polyNatEq (ha.comp F) (hb.comp F)))
    (polyNatLt ((ha.comp A).comp A) ((hb.comp A).comp F)))
    (polyNatLt ((hb.comp A).comp A) ((ha.comp A).comp F))

private theorem polyCrosses {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => crosses (segment (a x)) (segment (b x)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (polyNatLt (hb.comp F) ((ha.comp A).comp F)))
    (polyNotB (polyNatLt ((ha.comp A).comp A) (hb.comp F))))
    (polyNotB (polyNatLt (ha.comp F) ((hb.comp A).comp F))))
    (polyNotB (polyNatLt ((hb.comp A).comp A) (ha.comp F)))

private theorem polyAgainst : IsPolyTime fun x => against (firstFrame x) (afterFrame x) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have R := F.comp F
  have S := A
  have hu := polyNatEq ((R.comp F).comp F) ((S.comp F).comp F)
  have hv := polyNatEq ((R.comp F).comp A) ((S.comp F).comp A)
  have hid := polyNatEq (polyAppend R (polyConst [true])) (polyAppend S (polyConst [true]))
  have hi : IsPolyTime fun x => incident (firstFrame x) (afterFrame x) :=
    combine Bool.and hu (polyNatEq (((F.comp A).comp F).comp A) ((S.comp F).comp A))
  have hmem := polyAnyF hi (polyPack R S) (F.comp A)
  have mh := (R.comp A).comp F
  have mv := (S.comp A).comp A
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.or (polyNotB (combine Bool.and hu hv)) hid)
    (combine Bool.or hu (polyApart mh ((S.comp A).comp F))))
    (combine Bool.or hv (polyApart ((R.comp A).comp A) mv)))
    (combine (· == ·) hmem (polyCrosses mh mv))

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have input : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have al : IsPolyTime fun x => aligned (firstFrame x) (firstFrame (afterFrame x))
      (afterFrame (afterFrame x)) :=
    combine Bool.and (polyNatEq ((A.comp F).comp F) (((A.comp A).comp F).comp F))
      (polyNatEq ((A.comp F).comp A) (((A.comp A).comp F).comp A))
  have h := ((A.comp A).comp F).comp A
  have v := ((A.comp A).comp A).comp A
  have loc : IsPolyTime fun x => localCheck (firstFrame x) (afterFrame x) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt ((A.comp F).comp F) (F.comp F))
      (polyNatLt ((A.comp F).comp A) ((F.comp A).comp F)))
      (polyNotB (polyNatLt (h.comp A) (h.comp F))))
      (polyNotB (polyNatLt (v.comp A) (v.comp F)))
  have pairs : IsPolyTime fun x => allAgainst (firstFrame x) (afterFrame x) :=
    polyAllF polyAgainst (polyPack A F) F
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have X := F.comp unpack
  have W := A.comp unpack
  have nd := (polyPair W (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have check := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (input _ X) (polyAll2 al (polyConst []) ((X.comp A).comp A) W)) nd)
    (polyAllF loc X W)) (polyAllF pairs W W)
  apply polyFromRaw check
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [Function.comp_apply, enc, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **GRID INTERSECTION GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem gridIntersectionGraphRecognition_mem_NP :
    gridIntersectionGraphRecognitionDec ∈ Cslib.Complexity.NP := by
  refine ⟨budget, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [gridIntersectionGraphRecognitionDec, hx, verify]
  | some i =>
    simp only [gridIntersectionGraphRecognitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨H, V, f, hbound, valid⟩ := compressed hw hf
      refine ⟨_, short hx hw H V hbound, ?_⟩
      exact (verify_iff hx (undelimitBlocks_flatten_delimit _)).mpr valid
    · rintro ⟨w, -, hv⟩
      cases hw : undelimitBlocks w with
      | none => simp [verify, allF, hw] at hv
      | some rs => exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.GridIntersectionGraphRecognition
