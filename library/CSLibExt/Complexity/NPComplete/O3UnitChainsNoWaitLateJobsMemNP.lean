/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# No-wait three-machine unit open shop with chains: membership in NP

Replace each operation time by its rank among the occupied time slots. This preserves strict
comparisons and cannot widen a job's time window. A certificate lists one row per due date:
the job start, the three machine times and a final bit marking lateness. The verifier compares
each row with the remaining rows to rule out machine collisions. The same loop on the arcs
rules out repeated sources or targets. Strictly increasing starts along arcs exclude cycles.

`verify_iff` relates the raw frame checks to `Valid` for arbitrary successful decodings, not
just canonical encodings. `sound` and `complete` connect `Valid` to the schedule constraints.
`short` bounds each of the four binary times by `3n` bits, so including framing and the mark
costs at most `84n + 17` bits per job. The number of jobs is at most the input length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitLateJobs

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.SSVerify (incB incB_encodeNat)

/-! ### Removing idle slots -/

private theorem compress {i : F3UnitChainsLateJobsInstance}
    (h : O3UnitChainsNoWaitLateJobsFeasible i) :
    ∃ (S : Fin i.1.length → ℕ) (σ : Fin 3 → Fin i.1.length → ℕ),
      IsNoWaitSchedule 3 i.1.length i.2.1 S σ ∧
      (Finset.univ.filter fun j => i.1.get j < S j + 3).card ≤ i.2.2 ∧
      (∀ j, S j ≤ 3 * i.1.length) ∧ ∀ k j, σ k j ≤ 3 * i.1.length := by
  obtain ⟨S, σ, ⟨⟨hm, hj, ha⟩, hw⟩, hl⟩ := h
  let T := Finset.univ.image (fun p : Fin 3 × Fin i.1.length => σ p.1 p.2)
  let rank (t : ℕ) := (T.filter (· < t)).card
  have bound (t) : rank t ≤ 3 * i.1.length := by
    refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    simp
  have le (t) : rank t ≤ t := by
    simpa using (Finset.card_le_card (s := T.filter (· < t)) (t := Finset.range t)
      (fun _ hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2))
  have mono : Monotone rank := fun _ _ hab => Finset.card_le_card fun _ hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans_le hab⟩
  have step (t) : rank (t + 1) ≤ rank t + 1 := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le t (T.filter (· < t)))
    intro a ha
    obtain ⟨hat, hlt⟩ := Finset.mem_filter.mp ha
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hat, h⟩)
    · exact Finset.mem_insert.mpr (.inl h)
  have strict {k j t} (h : σ k j < t) : rank (σ k j) < rank t := by
    refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.trans h⟩
    · have mem : σ k j ∈ T := Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨mem, h⟩))).2
  have inj {k j l a} (e : rank (σ k j) = rank (σ l a)) : σ k j = σ l a :=
    le_antisymm (le_of_not_gt fun h => (strict h).ne e.symm)
      (le_of_not_gt fun h => (strict h).ne e)
  refine ⟨rank ∘ S, fun k => rank ∘ σ k, ⟨⟨fun k _ _ e => hm k (inj e),
    fun j _ _ e => hj j (inj e), fun a b hab k l => strict (ha a b hab k l)⟩, ?_⟩,
    le_trans (Finset.card_le_card ?_) hl, fun _ => bound _, fun _ _ => bound _⟩
  · intro k j
    obtain ⟨lo, hi⟩ := hw k j
    refine ⟨mono lo, lt_of_le_of_lt (mono (Nat.le_of_lt_succ hi)) ?_⟩
    dsimp only [Function.comp_apply]
    have := step (S j)
    have hstep : rank (S j + 2) ≤ rank (S j + 1) + 1 := step (S j + 1)
    omega
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans_le
      (Nat.add_le_add_right (le _) 3)⟩

/-! ### Checking pairs of distinct positions in a list of frames -/

private abbrev Bits := List Bool

-- The state is the verdict so far followed by the unexamined suffix.
private def pairStep (P : Bits → Bits → Bool) (s : Bits) : Bits :=
  (s.headD false && (s.tail.isEmpty || allF P (firstFrame s.tail) (afterFrame s.tail))) ::
    afterFrame s.tail

private def pairs (P : Bits → Bits → Bool) (x : Bits) : Bool :=
  let s := true :: x
  ((pairStep P)^[(bitEncode s).length + 1] s).headD false

private theorem polyPairs {P : Bits → Bits → Bool}
    (hp : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) {f : Bits → Bits}
    (hf : IsPolyTime f) : IsPolyTime fun s => pairs P (f s) := by
  have hhead : IsPolyTime fun s : Bits => s.headD false :=
    isPolyTime_dup.comp (isPolyTime_heads fun b _ => b)
  have step : IsPolyTime (pairStep P) :=
    polyAppend ((combine Bool.and hhead (combine Bool.or (polyTail.comp polyIsEmpty)
      (polyAllF hp (polyTail.comp polyFirstFrame) (polyTail.comp polyAfterFrame)))).comp
        isPolyTime_singleton) (polyTail.comp polyAfterFrame)
  have it := IsPolyTime.iterate step 3 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_afterFrame_le s.tail
    simp only [pairStep, List.length_cons, List.length_tail] at *
    omega
  exact polyHead ((polyAppend (polyConst [true]) hf).comp it)

private theorem pairs_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → α → Bool} {x : Bits} {xs : List α} (hx : bitDecode x = some xs)
    (hp : ∀ a b u v, bitDecode a = some u → bitDecode b = some v → P a b = Q u v) :
    pairs P x = true ↔ xs.Pairwise fun u v => Q u v = true := by
  have aux (bs : List Bits) (ys : List α)
      (h : List.Forall₂ (fun b a => bitDecode b = some a) bs ys) (v : Bool) (n : ℕ)
      (hn : ys.length ≤ n) :
      ((pairStep P)^[n] (v :: (bs.map delimit).flatten)).headD false = true ↔
        v = true ∧ ys.Pairwise fun a b => Q a b = true := by
    induction h generalizing v n with
    | nil =>
      have fix : pairStep P [v] = [v] := by simp [pairStep]
      simp [Function.iterate_fixed fix]
    | @cons b y bs ys hby hrest ih =>
      cases n with
      | zero => simp at hn
      | succ n =>
        have hd : bitDecode (α := List α) (bs.map delimit).flatten = some ys := by
          change (undelimitBlocks _).bind (List.mapM bitDecode) = _
          rw [undelimitBlocks_flatten_delimit, Option.bind_some]
          exact List.mapM_eq_some_iff_forall₂.mpr hrest
        have ne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
          cases b <;> simp [delimit]
        rw [Function.iterate_succ_apply]
        simp only [List.map_cons, List.flatten_cons, pairStep, List.headD_cons, List.tail_cons,
          ne, Bool.false_or, firstFrame_delimit, afterFrame_delimit,
          allF_decode hd (Q := Q y) (fun c z hc => hp b c y z hby hc)]
        rw [ih _ n (by simpa using hn)]
        simp [List.pairwise_cons, and_assoc]
  have len := decoded_list_length_le hx
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have h := aux bs xs (List.mapM_eq_some_iff_forall₂.mp hm) true
    ((bitEncode (true :: x)).length + 1) (by rw [length_bitEncode_bits, List.length_cons]; omega)
  rw [← blocks_decode_sound hb] at h
  simpa only [true_and, pairs] using h

/-! ### The verifier -/

private abbrev Row := (ℕ × ℕ × ℕ × ℕ) × Bool

private def slot (r : Row) : Fin 3 → ℕ
  | 0 => r.1.2.1
  | 1 => r.1.2.2.1
  | 2 => r.1.2.2.2

private def within (s t : ℕ) : Bool := !decide (t < s) && decide (t < s + 3)

private def rowOK (d : ℕ) (r : Row) : Bool :=
  let (s, a, b, c) := r.1
  within s a && within s b && within s c &&
    !decide (a = b) && !decide (a = c) && !decide (b = c) && (r.2 == decide (d < s + 3))

private def separate (r t : Row) : Bool :=
  !decide (r.1.2.1 = t.1.2.1) && !decide (r.1.2.2.1 = t.1.2.2.1) &&
    !decide (r.1.2.2.2 = t.1.2.2.2)

private def endpoints (a b : ℕ × ℕ) : Bool := !decide (a.1 = b.1) && !decide (a.2 = b.2)

private def readPair (p : Bits) := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def readRow (p : Bits) : Row :=
  let q := firstFrame p
  let t := afterFrame q
  ((decodeNat (firstFrame q), decodeNat (firstFrame t), readPair (afterFrame t)),
    (afterFrame p).headD false)

private def ordered (w p : Bits) : Bool :=
  let a := firstFrame p
  let b := afterFrame p
  frameLt a w && frameLt b w &&
    !decide ((readRow (frameAt b w)).1.1 < (readRow (frameAt a w)).1.1 + 3)

-- The last bit of a row is its lateness mark. Emit one empty frame for each late job.
private def lateFrames : Bits → Bits :=
  blocks [] (fun _ => []) fun b => if b.getD false then [false] else []

private def check (d arcs k w : Bits) : Bool :=
  all2 (fun _ x y => rowOK (decodeNat x) (readRow y)) [] d w &&
    pairs (fun a b => separate (readRow a) (readRow b)) w &&
    pairs (fun a b => endpoints (readPair a) (readPair b)) arcs &&
    allF ordered w arcs && !frameLt k (lateFrames w)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := F3UnitChainsLateJobsInstance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome &&
    check (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1)) q.2

/-! ### Decoding the checks -/

private theorem readPair_eq {p : Bits} {a : ℕ × ℕ} (h : bitDecode p = some a) : readPair p = a :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private theorem readRow_eq {p : Bits} {r : Row} (h : bitDecode p = some r) : readRow p = r := by
  obtain ⟨⟨s, a, b, c⟩, l⟩ := r
  obtain ⟨ht, hl⟩ := decode_pair_fields h
  obtain ⟨hs, hu⟩ := decode_pair_fields ht
  obtain ⟨ha, hbc⟩ := decode_pair_fields hu
  simp only [readRow, bool_eq_of_decode hl, List.headD_cons, readPair_eq hbc,
    (Option.some.inj hs : decodeNat (firstFrame (firstFrame p)) = s),
    (Option.some.inj ha : decodeNat (firstFrame (afterFrame (firstFrame p))) = a)]

private theorem lateFrames_eq {w : Bits} {rs : List Row} (hw : bitDecode w = some rs) :
    lateFrames w = (List.replicate (rs.countP Prod.snd) (delimit [])).flatten := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some rs at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hb]
  have h := List.mapM_eq_some_iff_forall₂.mp hm
  clear hb hm hw
  induction h with
  | nil => simp [lateFrames]
  | @cons p r bs rs hr _ ih =>
    obtain ⟨q, b, rfl, -, hl⟩ := decoded_pair_parts hr
    rw [bool_eq_of_decode hl]
    have empty : ∀ l : Bits, (l.flatMap fun _ => ([] : Bits)) = [] := by
      intro l
      induction l <;> simp_all only [List.flatMap_nil, List.flatMap_cons, List.nil_append]
    simp only [List.map_cons, List.flatten_cons, lateFrames, blocks_frame, empty,
      List.getLast?_concat, Option.getD_some, List.nil_append, List.countP_cons] at ih ⊢
    rw [ih]
    cases r.2 <;> simp [List.replicate_succ, delimit]

private theorem ordered_eq {w p : Bits} {rs : List Row} {a : ℕ × ℕ}
    (hw : bitDecode w = some rs) (ha : bitDecode p = some a) :
    ordered w p = (decide (a.1 < rs.length) && decide (a.2 < rs.length) &&
      !decide ((rs.getD a.2 default).1.1 < (rs.getD a.1 default).1.1 + 3)) := by
  obtain ⟨a, b⟩ := a
  obtain ⟨ha, hb⟩ := decode_pair_fields ha
  have ea : decodeNat (firstFrame p) = a := Option.some.inj ha
  have eb : decodeNat (afterFrame p) = b := Option.some.inj hb
  subst a b
  simp only [ordered, frameLt_decode hw]
  by_cases h : decodeNat (firstFrame p) < rs.length
  · by_cases h' : decodeNat (afterFrame p) < rs.length
    · simp only [readRow_eq (frameAt_decode hw h), readRow_eq (frameAt_decode hw h'),
        List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h']
    · simp [h']
  · simp [h]

private def Valid (i : F3UnitChainsLateJobsInstance) (rs : List Row) : Prop :=
  i.1.length = rs.length ∧
  (∀ p ∈ i.1.zip rs, rowOK p.1 p.2 = true) ∧
  (rs.Pairwise fun r t => separate r t = true) ∧
  (i.2.1.map Prod.fst).Nodup ∧ (i.2.1.map Prod.snd).Nodup ∧
  (∀ a ∈ i.2.1, a.1 < rs.length ∧ a.2 < rs.length ∧
    (rs.getD a.1 default).1.1 + 3 ≤ (rs.getD a.2 default).1.1) ∧
  rs.countP Prod.snd ≤ i.2.2

private theorem verify_iff {x w : Bits} {i : F3UnitChainsLateJobsInstance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    verify (x, w) = true ↔ Valid i rs := by
  obtain ⟨hd, hr⟩ := decode_pair_fields hx
  obtain ⟨ha, hk⟩ := decode_pair_fields hr
  have cnt : frameLt (afterFrame (afterFrame x)) (lateFrames w) =
      decide (i.2.2 < rs.countP Prod.snd) := by
    rw [lateFrames_eq hw, ← List.map_replicate (f := delimit)]
    simp only [frameLt, undelimitBlocks_flatten_delimit, List.length_replicate,
      (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = i.2.2)]
  simp only [verify, check, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    all2_decode hd hw (P := fun _ a b => rowOK (decodeNat a) (readRow b)) (c := [])
      (Q := rowOK) (fun a b u v hu hv => by rw [(Option.some.inj hu : decodeNat a = u),
        readRow_eq hv]),
    pairs_iff hw (P := fun a b => separate (readRow a) (readRow b)) (Q := separate)
      (fun a b u v hu hv => by rw [readRow_eq hu, readRow_eq hv]),
    pairs_iff ha (P := fun a b => endpoints (readPair a) (readPair b)) (Q := endpoints)
      (fun a b u v hu hv => by rw [readPair_eq hu, readPair_eq hv]),
    allF_decode ha (fun p a h => ordered_eq hw h), cnt]
  simp only [Valid, endpoints, List.all_eq_true, Bool.and_eq_true, ← decide_not,
    decide_eq_true_eq, not_lt, List.Nodup, List.pairwise_map, List.pairwise_and_iff,
    and_assoc, ne_eq]

/-! ### Correctness on decoded data -/

private theorem rowOK_iff (d : ℕ) (r : Row) : rowOK d r = true ↔
    Function.Injective (slot r) ∧ (∀ k, r.1.1 ≤ slot r k ∧ slot r k < r.1.1 + 3) ∧
    r.2 = decide (d < r.1.1 + 3) := by
  simp only [rowOK, within, Bool.and_eq_true, ← decide_not, decide_eq_true_eq, not_lt,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, ab⟩, ac⟩, bc⟩, l⟩
    refine ⟨?_, ?_, l⟩
    · intro k j h
      fin_cases k <;> fin_cases j <;> simp only [slot] at h <;> solve | rfl | grind
    · intro k
      fin_cases k
      · exact a
      · exact b
      · exact c
  · rintro ⟨hinj, hw, hl⟩
    exact ⟨⟨⟨⟨⟨⟨hw 0, hw 1⟩, hw 2⟩, hinj.ne (by decide : (0 : Fin 3) ≠ 1)⟩,
      hinj.ne (by decide : (0 : Fin 3) ≠ 2)⟩, hinj.ne (by decide : (1 : Fin 3) ≠ 2)⟩, hl⟩

private theorem separate_iff (r t : Row) : separate r t = true ↔ ∀ k, slot r k ≠ slot t k := by
  simp only [separate, Bool.and_eq_true, ← decide_not, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩ k
    fin_cases k
    · exact a
    · exact b
    · exact c
  · exact fun h => ⟨⟨h 0, h 1⟩, h 2⟩

private theorem sound {i : F3UnitChainsLateJobsInstance} {rs : List Row} (hv : Valid i rs) :
    WellFormed i ∧ O3UnitChainsNoWaitLateJobsFeasible i := by
  obtain ⟨hlen, rows, sep, src, tgt, arcs, late⟩ := hv
  let f (j : ℕ) := (rs.getD j default).1.1
  have acyclic {a b} (h : Relation.TransGen (fun x y => (x, y) ∈ i.2.1) a b) : f a < f b := by
    have edge {x y} (he : (x, y) ∈ i.2.1) : f x < f y :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (arcs _ he).2.2
    induction h with
    | single h => exact edge h
    | tail _ h ih => exact ih.trans (edge h)
  have nodup := List.Nodup.of_map Prod.fst src
  refine ⟨⟨nodup, fun a ha => ?_, (List.nodup_map_iff_inj_on nodup).mp src,
    (List.nodup_map_iff_inj_on nodup).mp tgt, fun j h => lt_irrefl _ (acyclic h)⟩, ?_⟩
  · rw [hlen]
    exact ⟨(arcs a ha).1, (arcs a ha).2.1⟩
  let r (j : Fin i.1.length) := rs.getD j.val default
  have row (j : Fin i.1.length) : rowOK (i.1.get j) (r j) = true := by
    have hz : j.val < (i.1.zip rs).length := by simp [← hlen]
    have hm := List.getElem_mem hz
    rw [List.getElem_zip] at hm
    dsimp only [r]
    rw [List.getD_eq_getElem _ _ (show j.val < rs.length by rw [← hlen]; exact j.isLt)]
    exact rows _ hm
  have ok (j) := (rowOK_iff _ _).mp (row j)
  have eq : rs = List.ofFn r := by
    apply List.ext_getElem (by simp [hlen])
    intro j hj hj'
    simp only [List.getElem_ofFn, r, List.getD_eq_getElem _ _ hj]
  rw [eq, List.pairwise_ofFn] at sep
  rw [eq, List.countP_ofFn] at late
  refine ⟨fun j => (r j).1.1, fun k j => slot (r j) k, ⟨⟨?_, fun j => (ok j).1, ?_⟩,
    fun k j => (ok j).2.1 k⟩, ?_⟩
  · intro k a b h
    rcases lt_trichotomy a b with hab | hab | hab
    · exact ((separate_iff _ _ |>.mp (sep hab)) k h).elim
    · exact hab
    · exact ((separate_iff _ _ |>.mp (sep hab)) k h.symm).elim
  · intro a b hab k l
    exact (ok a).2.1 k |>.2.trans_le ((arcs (a.val, b.val) hab).2.2.trans ((ok b).2.1 l).1)
  · simpa only [fun j => (ok j).2.2, decide_eq_true_eq] using late

-- Each end of a three-slot window is attained, since the three times are distinct.
private theorem extremes (s : ℕ) (t : Fin 3 → ℕ) (h : Function.Injective t)
    (w : ∀ k, s ≤ t k ∧ t k < s + 3) : (∃ k, t k = s) ∧ (∃ k, t k = s + 2) := by
  have a := w 0
  have b := w 1
  have c := w 2
  have ab := h.ne (by decide : (0 : Fin 3) ≠ 1)
  have ac := h.ne (by decide : (0 : Fin 3) ≠ 2)
  have bc := h.ne (by decide : (1 : Fin 3) ≠ 2)
  have hit (x : ℕ) (hx : s ≤ x ∧ x < s + 3) : ∃ k, t k = x := by
    by_contra! hn
    have := hn 0
    have := hn 1
    have := hn 2
    omega
  exact ⟨hit s (by omega), hit (s + 2) (by omega)⟩

private def entry (d s : ℕ) (t : Fin 3 → ℕ) : Row :=
  ((s, t 0, t 1, t 2), decide (d < s + 3))

private theorem slot_entry (d s : ℕ) (t : Fin 3 → ℕ) : slot (entry d s t) = t := by
  funext k
  fin_cases k <;> rfl

private theorem complete {i : F3UnitChainsLateJobsInstance} (hw : WellFormed i)
    {S : Fin i.1.length → ℕ} {σ : Fin 3 → Fin i.1.length → ℕ}
    (hs : IsNoWaitSchedule 3 i.1.length i.2.1 S σ)
    (hl : (Finset.univ.filter fun j => i.1.get j < S j + 3).card ≤ i.2.2) :
    Valid i (List.ofFn fun j => entry (i.1.get j) (S j) (fun k => σ k j)) := by
  obtain ⟨⟨hm, hj, ha⟩, win⟩ := hs
  obtain ⟨hn, bounds, src, tgt, -⟩ := hw
  refine ⟨by simp, ?_, List.pairwise_ofFn.mpr ?_, hn.map_on src, hn.map_on tgt, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, h, rfl⟩ := List.getElem_of_mem hp
    simp only [List.getElem_zip, List.getElem_ofFn, rowOK_iff, slot_entry]
    exact ⟨hj _, fun k => win k _, rfl⟩
  · intro a b hab
    rw [separate_iff, slot_entry, slot_entry]
    exact fun k => (hm k).ne hab.ne
  · rintro ⟨a, b⟩ hab
    obtain ⟨h₁, h₂⟩ := bounds _ hab
    let x : Fin i.1.length := ⟨a, h₁⟩
    let y : Fin i.1.length := ⟨b, h₂⟩
    obtain ⟨k, hk⟩ := (extremes _ _ (hj x) (fun k => win k x)).2
    obtain ⟨l, hl⟩ := (extremes _ _ (hj y) (fun k => win k y)).1
    have h := ha x y hab k l
    rw [hk, hl] at h
    simp only [List.length_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, h₁, h₂,
      dite_eq_left, Option.getD_some, entry, true_and]
    exact h
  · simpa only [List.countP_ofFn, entry, decide_eq_true_eq] using hl

/-! ### Polynomial time on all bit strings -/

-- Normalize once before the three ripple-carry increments. Input numerals need not be canonical.
private theorem polyBeforeEnd {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => decide (decodeNat (a x) < decodeNat (b x) + 3) := by
  have inc : IsPolyTime (incB true) := by
    let step := fun c b : Bool => (b && c, [b ^^ c])
    let finish := fun c : Bool => if c then [true] else []
    have eq (c : Bool) : incB c = scan step finish c := by
      funext l
      induction l generalizing c with
      | nil => rfl
      | cons b l ih => simp [incB, scan, step, ih]
    rw [eq]
    exact polyScan _ _ _
  have norm := hb.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  simpa only [Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    incB_encodeNat, decode_encodeNat, Bool.toNat_true, Nat.add_assoc, Nat.reduceAdd] using
    polyNatLt ha (((norm.comp inc).comp inc).comp inc)

private theorem polyWithin {s t : Bits → Bits} (hs : IsPolyTime s) (ht : IsPolyTime t) :
    IsPolyTime fun x => within (decodeNat (s x)) (decodeNat (t x)) :=
  combine Bool.and (polyNotB (polyNatLt ht hs)) (polyBeforeEnd ht hs)

private theorem polyRows : IsPolyTime fun x =>
    rowOK (decodeNat (firstFrame (afterFrame x))) (readRow (afterFrame (afterFrame x))) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have w := A.comp A
  have q := w.comp F
  have s := q.comp F
  have a := (q.comp A).comp F
  have b := ((q.comp A).comp A).comp F
  have c := ((q.comp A).comp A).comp A
  have hw := combine Bool.and (combine Bool.and (polyWithin s a) (polyWithin s b))
    (polyWithin s c)
  have hab := combine Bool.and hw (polyNotB (polyNatEq a b))
  have hac := combine Bool.and hab (polyNotB (polyNatEq a c))
  exact combine Bool.and (combine Bool.and hac (polyNotB (polyNatEq b c)))
    (combine (fun u v => u == v) (polyHead (w.comp A)) (polyBeforeEnd (A.comp F) s))

private theorem polySeparate : IsPolyTime fun x =>
    separate (readRow (firstFrame x)) (readRow (afterFrame x)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have u := (F.comp F).comp A
  have v := (A.comp F).comp A
  exact combine Bool.and (combine Bool.and
    (polyNotB (polyNatEq (u.comp F) (v.comp F)))
    (polyNotB (polyNatEq ((u.comp A).comp F) ((v.comp A).comp F))))
    (polyNotB (polyNatEq ((u.comp A).comp A) ((v.comp A).comp A)))

private theorem polyOrdered : IsPolyTime fun x => ordered (firstFrame x) (afterFrame x) := by
  have F := polyFirstFrame
  have a := polyAfterFrame.comp F
  have b := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and (combine Bool.and (polyFrameLt a F) (polyFrameLt b F))
    (polyNotB (polyBeforeEnd (((polyFrameAt b F).comp F).comp F)
      (((polyFrameAt a F).comp F).comp F)))

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := F.comp unpack
  have w := A.comp unpack
  have arcs := (x.comp A).comp F
  have nums := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have input : PolyDecodable F3UnitChainsLateJobsInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list nums) polyDecodable_nat)
  have cert : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat nums))
    polyDecodable_bool)
  have rows := polyAll2 (P := fun _ a b => rowOK (decodeNat a) (readRow b)) polyRows
    (polyConst []) (x.comp F) w
  have sep := polyPairs (P := fun a b => separate (readRow a) (readRow b)) polySeparate w
  have ends := polyPairs (P := fun a b => endpoints (readPair a) (readPair b))
    (combine Bool.and (polyNotB (polyNatEq (F.comp F) (A.comp F)))
      (polyNotB (polyNatEq (F.comp A) (A.comp A)))) arcs
  have count : IsPolyTime lateFrames := polyBlocks _ _ _
  have budget := polyNotB (polyFrameLt ((x.comp A).comp A) (w.comp count))
  have checked := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and rows sep) ends) (polyAllF polyOrdered w arcs)) budget
  refine polyFromRaw (combine Bool.and (combine Bool.and (input _ x) (cert _ w)) checked) ?_
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify, check]

/-! ### Certificate size and membership -/

private theorem short {n : ℕ} (d S : Fin n → ℕ) (σ : Fin 3 → Fin n → ℕ)
    (hs : ∀ j, S j ≤ 3 * n) (ht : ∀ k j, σ k j ≤ 3 * n) :
    (bitEncode (List.ofFn fun j => entry (d j) (S j) (fun k => σ k j))).length ≤
      n * (84 * n + 17) := by
  have small {a : ℕ} (h : a ≤ 3 * n) : (bitEncode a).length ≤ 3 * n := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr (lt_of_le_of_lt h (Nat.lt_two_pow_self))
  have one (j : Fin n) :
      (delimit (bitEncode (entry (d j) (S j) (fun k => σ k j)))).length ≤ 84 * n + 17 := by
    change (delimit (delimit (delimit (bitEncode (S j)) ++ (delimit (bitEncode (σ 0 j)) ++
      (delimit (bitEncode (σ 1 j)) ++ bitEncode (σ 2 j)))) ++ [decide (d j < S j + 3)])).length ≤ _
    simp only [length_delimit, List.length_append, List.length_cons, List.length_nil]
    have := small (hs j)
    have := small (ht 0 j)
    have := small (ht 1 j)
    have := small (ht 2 j)
    omega
  let f (j : Fin n) := entry (d j) (S j) (fun k => σ k j)
  have aux (l : List Row) (h : ∀ r ∈ l, (delimit (bitEncode r)).length ≤ 84 * n + 17) :
      (bitEncode l).length ≤ l.length * (84 * n + 17) := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons r l ih =>
      change (delimit (bitEncode r) ++ bitEncode l).length ≤ _
      rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (ih fun u hu => h u (List.mem_cons_of_mem _ hu)) (h r (by simp))
  simpa only [List.length_ofFn] using aux (List.ofFn f) (List.forall_mem_ofFn_iff.mpr one)

/-- **NO-WAIT OPEN SHOP `O3|p_ij=1;chains;no-wait|ΣU_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem o3UnitChainsNoWaitLateJobs_mem_NP :
    o3UnitChainsNoWaitLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 84 * Polynomial.X + Polynomial.C 17), verify,
    polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := F3UnitChainsLateJobsInstance) x with
  | none => simp [o3UnitChainsNoWaitLateJobsDec, hx, verify]
  | some i =>
    simp only [o3UnitChainsNoWaitLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨S, σ, hs, hl, sb, tb⟩ := compress hf
      refine ⟨bitEncode (List.ofFn fun j => entry (i.1.get j) (S j) (fun k => σ k j)), ?_,
        (verify_iff hx (bitDecode_bitEncode _)).mpr (complete hw hs hl)⟩
      have le := decoded_fst_list_length_le hx
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C]
      exact (short i.1.get S σ sb tb).trans (Nat.mul_le_mul le (by omega))
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs => exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitLateJobs
