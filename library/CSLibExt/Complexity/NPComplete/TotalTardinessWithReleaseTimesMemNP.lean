/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# SEQUENCING TO MINIMIZE TOTAL TARDINESS WITH RELEASE TIMES belongs to NP

The certificate gives each task a row (start, finish, tardiness, running total of the tardiness,
position), and the verifier checks the rows with `ResourceConstrainedScheduling.polyAddEq`,
never iterating over time slots.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)
open ResourceConstrainedScheduling (decodeNat_eq_of_decode polyAddEq)

private abbrev Input := TotalTardinessWithReleaseTimesInstance

/-- Start time, finish time, tardiness, running total of the tardiness, and position. -/
private abbrev Row := ℕ × ℕ × (ℕ × ℕ × ℕ)

private def pad : Row := (0, 0, 0, 0, 0)

/-- The checks of a certificate row `r` against a task `(l, r₀, d)` of length `l`, release time
`r₀` and deadline `d`, and against the bound `k`: the row's tardiness is the excess of its finish
over `d` (zero when the task is on time), its finish is its start plus `l`, it starts no earlier
than `r₀`, its running total is at most `k`, and `l` and `d` are positive. -/
private def fits (k : ℕ) (task : ℕ × ℕ × ℕ) (r : Row) : Bool :=
  (decide (task.2.2 < r.2.1) && decide (r.2.2.1 + task.2.2 = r.2.1) ||
      !decide (task.2.2 < r.2.1) && decide (r.2.2.1 = 0)) &&
    decide (r.1 + task.1 = r.2.1) && !decide (r.1 < task.2.1) && !decide (k < r.2.2.2.1) &&
    decide (0 < task.1) && decide (0 < task.2.2)

/-- Two rows have the same position or occupy disjoint intervals. -/
private def compatible (a b : Row) : Bool :=
  decide (a.2.2.2.2 = b.2.2.2.2) || !decide (b.1 < a.2.1) || !decide (a.1 < b.2.1)

-- After the checks of `fits`, only the trailing pad has finish time zero.
private def follows (a b : Row) : Bool :=
  decide (b.2.1 = 0) || (decide (a.2.2.2.1 + b.2.2.1 = b.2.2.2.1) && decide (a.2.2.2.2 < b.2.2.2.2))

/-- One row per task, each passing `fits`. -/
private def rowsFit (i : Input) (rs : List Row) : Bool :=
  decide (i.1.length = rs.length) && (i.1.zip rs).all fun p => fits i.2 p.1 p.2

/-- Each row follows the row before it, the first row follows the pad, and the list closes with
the pad. -/
private def rowsChain (rs : List Row) : Bool :=
  ((rs ++ [pad]).zip (pad :: rs)).all fun p => follows p.2 p.1

/-- Every two rows pass `compatible`. -/
private def rowsDisjoint (rs : List Row) : Bool :=
  rs.all fun a => rs.all (compatible a)

private def check (i : Input) (rs : List Row) : Bool :=
  decide (0 < i.2) && rowsFit i rs && rowsChain rs && rowsDisjoint rs

/-! ### The checks on the rows of a schedule -/

private theorem all_zip_ofFn {α β : Type} {n : ℕ} (a : Fin n → α) (b : Fin n → β)
    (p : α × β → Bool) :
    ((List.ofFn a).zip (List.ofFn b)).all p = true ↔ ∀ t, p (a t, b t) = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      ih (fun t => a t.succ) (fun t => b t.succ), Fin.forall_fin_succ]

/-- The rows preceded by the pad. -/
private def padded {n : ℕ} (r : Fin n → Row) : Fin (n + 1) → Row := Fin.cases pad r

private theorem rowsFit_ofFn (i : Input) (r : Task i → Row) :
    rowsFit i (List.ofFn r) = true ↔ ∀ t, fits i.2 (i.1.get t) (r t) = true := by
  have h := all_zip_ofFn i.1.get r fun q => fits i.2 q.1 q.2
  rw [List.ofFn_get] at h
  simp [rowsFit, h]

private theorem rowsChain_ofFn {n : ℕ} (r : Fin n → Row) :
    rowsChain (List.ofFn r) = true ↔ ∀ t, follows (padded r t.castSucc) (r t) = true := by
  have hl : List.ofFn r ++ [pad] = List.ofFn (Fin.snoc r pad) := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hr : pad :: List.ofFn r = List.ofFn (padded r) := (List.ofFn_cons pad r).symm
  unfold rowsChain
  rw [hl, hr, all_zip_ofFn, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

private theorem rowsDisjoint_ofFn {n : ℕ} (r : Fin n → Row) :
    rowsDisjoint (List.ofFn r) = true ↔ ∀ t u, compatible (r t) (r u) = true := by
  simp [rowsDisjoint, List.all_eq_true, List.mem_ofFn]

private theorem check_iff (i : Input) (r : Task i → Row) :
    check i (List.ofFn r) = true ↔
      0 < i.2 ∧ (∀ t, fits i.2 (i.1.get t) (r t) = true) ∧
      (∀ t, follows (padded r t.castSucc) (r t) = true) ∧
      ∀ t u, compatible (r t) (r u) = true := by
  rw [← rowsFit_ofFn, ← rowsChain_ofFn, ← rowsDisjoint_ofFn]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem fits_iff (i : Input) (t : Task i) (a : Row) :
    fits i.2 (i.1.get t) a = true ↔
      0 < taskLength i t ∧ 0 < deadline i t ∧ releaseTime i t ≤ a.1 ∧
        a.1 + taskLength i t = a.2.1 ∧ a.2.2.1 = a.2.1 - deadline i t ∧ a.2.2.2.1 ≤ i.2 := by
  simp only [fits, taskLength, releaseTime, deadline, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  constructor
  · rintro ⟨⟨⟨⟨⟨hτ, hc⟩, hrel⟩, hk⟩, hl⟩, hd⟩
    exact ⟨hl, hd, hrel, hc, by omega, hk⟩
  · rintro ⟨hl, hd, hrel, hc, hτ, hk⟩
    exact ⟨⟨⟨⟨⟨by omega, hc⟩, hrel⟩, hk⟩, hl⟩, hd⟩

private theorem sound (i : Input) (r : Task i → Row) (h : check i (List.ofFn r) = true) :
    WellFormed i ∧ TotalTardinessWithReleaseTimesFeasible i := by
  obtain ⟨hk, hf, hl, hp⟩ := (check_iff i r).mp h
  simp only [fits_iff] at hf
  let τ := fun t => (r t).2.2.1
  have step (t : Task i) : (padded r t.castSucc).2.2.2.1 + τ t = (r t).2.2.2.1 ∧
      (padded r t.castSucc).2.2.2.2 < (r t).2.2.2.2 := by
    have he := hl t
    simp only [follows, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    exact he.resolve_left (by have := hf t; omega)
  have hpos : StrictMono fun j => (padded r j).2.2.2.2 :=
    Fin.strictMono_iff_lt_succ.mpr fun t => by simpa [padded] using (step t).2
  have hsum (j : Fin (i.1.length + 1)) : (padded r j).2.2.2.1 = Fin.partialSum τ j := by
    induction j using Fin.induction with
    | zero => simp [padded, pad]
    | succ t ih =>
      rw [Fin.partialSum_succ, ← ih]
      simpa [padded] using (step t).1.symm
  have hne {t u : Task i} (htu : t ≠ u) : (r t).2.2.2.2 ≠ (r u).2.2.2.2 := by
    simpa [padded] using
      hpos.injective.ne (show t.succ ≠ u.succ from fun h => htu (Fin.succ_inj.mp h))
  have hdis {t u : Task i} (htu : t ≠ u) : (r t).2.1 ≤ (r u).1 ∨ (r u).2.1 ≤ (r t).1 := by
    have hc := hp t u
    simp only [compatible, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, hne htu, false_or] at hc
    exact hc
  refine ⟨⟨fun x hx => ?_, hk⟩, fun t => (r t).1, ⟨fun t u htu => ?_, fun t u hlt => ?_⟩,
    fun t => (hf t).2.2.1, ?_⟩
  · obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨(hf t).1, (hf t).2.1⟩
  · dsimp only at htu
    by_contra hne'
    have := hdis hne'
    have := hf t
    have := hf u
    omega
  · dsimp only at hlt ⊢
    have htu : t ≠ u := by
      rintro rfl
      exact lt_irrefl _ hlt
    have := hdis htu
    have := hf t
    have := hf u
    omega
  · have bound (j : Fin (i.1.length + 1)) : (padded r j).2.2.2.1 ≤ i.2 := by
      cases j using Fin.cases with
      | zero => exact Nat.zero_le _
      | succ t => simpa [padded] using (hf t).2.2.2.2.2
    have hb := bound (Fin.last _)
    rw [hsum] at hb
    have htot : Fin.partialSum τ (Fin.last _) = ∑ t, τ t := by
      simp [Fin.partialSum, List.take_of_length_le, List.sum_ofFn]
    have hterm (t : Task i) : (r t).1 + taskLength i t - deadline i t = τ t := by
      change _ = (r t).2.2.1
      have := hf t
      omega
    calc ∑ t ∈ Finset.univ.filter (fun t => deadline i t < (r t).1 + taskLength i t),
          ((r t).1 + taskLength i t - deadline i t)
        = ∑ t, ((r t).1 + taskLength i t - deadline i t) :=
          Finset.sum_filter_of_ne fun t _ h => by omega
      _ = ∑ t, τ t := Finset.sum_congr rfl fun t _ => hterm t
      _ ≤ i.2 := htot ▸ hb

private theorem complete {i : Input} (hw : WellFormed i)
    (hf : TotalTardinessWithReleaseTimesFeasible i) :
    ∃ r : Task i → Row, check i (List.ofFn r) = true ∧ ∀ t, (r t).2.2.2.2 ≤ i.1.length := by
  obtain ⟨σ, ⟨hinj, hord⟩, hrel, hb⟩ := hf
  let c := fun t => σ t + taskLength i t
  let τ := fun t => c t - deadline i t
  let r : Task i → Row := fun t => (σ t, c t, τ t, Fin.partialSum τ t.succ, t.val + 1)
  have hsum : ∑ t, τ t ≤ i.2 :=
    (Finset.sum_filter_of_ne fun t _ h => by simp only [τ, c] at h; omega).symm.trans_le hb
  have hprev (j : Fin (i.1.length + 1)) :
      (padded r j).2.2.2.1 = Fin.partialSum τ j ∧ (padded r j).2.2.2.2 = j.val := by
    cases j using Fin.cases with
    | zero => simp [padded, pad]
    | succ t => simp [padded, r]
  refine ⟨r, (check_iff i r).mpr ⟨hw.2, fun t => ?_, fun t => ?_, fun t u => ?_⟩,
    fun t => t.isLt⟩
  · obtain ⟨hl, hd⟩ := hw.1 _ (List.get_mem i.1 t)
    have hprefix : Fin.partialSum τ t.succ ≤ ∑ u, τ u := by
      rw [Fin.partialSum, ← List.sum_ofFn]
      exact (List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _
    exact (fits_iff i t _).mpr ⟨hl, hd, hrel t, rfl, rfl, hprefix.trans hsum⟩
  · obtain ⟨h₁, h₂⟩ := hprev t.castSucc
    simp only [follows, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right
    refine ⟨?_, ?_⟩
    · rw [h₁]
      exact (Fin.partialSum_succ τ t).symm
    · rw [h₂]
      simp [r]
  · by_cases htu : t = u
    · simp [compatible, htu]
    · have key : c t ≤ σ u ∨ c u ≤ σ t := by
        rcases Nat.lt_or_gt_of_ne fun h => htu (hinj h) with h | h
        · exact Or.inl (hord u t h)
        · exact Or.inr (hord t u h)
      simp only [compatible, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt]
      rcases key with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-! ### Verification on the given encodings -/

/-- Read a pair whose first field is a natural number: the first frame through `decodeNat`, the
rest through `rest`. Nesting it reads a task triple and a certificate row field by field. -/
private def readNat {β : Type} (rest : List Bool → β) (p : List Bool) : ℕ × β :=
  (decodeNat (firstFrame p), rest (afterFrame p))

/-- A task triple read from its encoding. -/
private abbrev taskOf : List Bool → ℕ × ℕ × ℕ := readNat (readNat decodeNat)

/-- A certificate row read from its encoding. -/
private abbrev rowOf : List Bool → Row := readNat (readNat (readNat (readNat decodeNat)))

private theorem readNat_eq {β : Type} [BitstringEncoding β] {rest : List Bool → β}
    (hrest : ∀ {q : List Bool} {b : β}, bitDecode q = some b → rest q = b) {p : List Bool}
    {n : ℕ} {b : β} (h : bitDecode p = some (n, b)) : readNat rest p = (n, b) :=
  have fields := decode_pair_fields h
  Prod.ext (decodeNat_eq_of_decode fields.1) (hrest fields.2)

private theorem taskOf_eq {p : List Bool} {a : ℕ × ℕ × ℕ} (h : bitDecode p = some a) :
    taskOf p = a :=
  readNat_eq (readNat_eq decodeNat_eq_of_decode) h

private theorem rowOf_eq {p : List Bool} {r : Row} (h : bitDecode p = some r) : rowOf p = r :=
  readNat_eq (readNat_eq (readNat_eq (readNat_eq decodeNat_eq_of_decode))) h

private def rawFit (x w : List Bool) : Bool :=
  all2 (fun k a b => fits (decodeNat k) (taskOf a) (rowOf b)) (afterFrame x) (firstFrame x) w

private def rawChain (w : List Bool) : Bool :=
  all2 (fun _ b a => follows (rowOf a) (rowOf b)) [] (w ++ delimit (bitEncode pad))
    (delimit (bitEncode pad) ++ w)

private def rawDisjoint (w : List Bool) : Bool :=
  allF (fun ws a => allF (fun p q => compatible (rowOf p) (rowOf q)) a ws) w w

private def raw (x w : List Bool) : Bool :=
  decide (0 < decodeNat (afterFrame x)) && rawFit x w && rawChain w && rawDisjoint w

/-- Appending one delimited row to the encoding of a list of rows appends the row to the list. -/
private theorem decode_append_row {w : List Bool} {rs : List Row} (h : bitDecode w = some rs)
    (a : Row) : bitDecode (w ++ delimit (bitEncode a)) = some (rs ++ [a]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some rs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb, show ((bs.map delimit).flatten ++ delimit (bitEncode a)) =
    ((bs ++ [bitEncode a]).map delimit).flatten by simp]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hm]
  simp [bitDecode_bitEncode]

private theorem rawFit_eq {x w : List Bool} {i : Input} {rs : List Row} (hx : bitDecode x = some i)
    (hw : bitDecode w = some rs) : rawFit x w = rowsFit i rs := by
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  exact all2_decode (Q := fits i.2) hj hw fun a b j r ha hb => by
    rw [decodeNat_eq_of_decode hk, taskOf_eq ha, rowOf_eq hb]

private theorem rawChain_eq {w : List Bool} {rs : List Row} (hw : bitDecode w = some rs) :
    rawChain w = rowsChain rs := by
  have hcons : bitDecode (delimit (bitEncode pad) ++ w) = some (pad :: rs) := by
    rw [decode_list_delimit, bitDecode_bitEncode, hw]
    rfl
  rw [rawChain, all2_decode (Q := fun b a => follows a b) (decode_append_row hw pad) hcons
    fun x y b a hx hy => by rw [rowOf_eq hx, rowOf_eq hy]]
  simp [rowsChain]

private theorem rawDisjoint_eq {w : List Bool} {rs : List Row} (hw : bitDecode w = some rs) :
    rawDisjoint w = rowsDisjoint rs :=
  allF_decode (Q := fun a => rs.all (compatible a)) hw fun p a hp =>
    allF_decode hw fun q b hq => by rw [rowOf_eq hp, rowOf_eq hq]

private theorem raw_eq {x w : List Bool} {i : Input} {rs : List Row} (hx : bitDecode x = some i)
    (hw : bitDecode w = some rs) : raw x w = check i rs := by
  have hk : decodeNat (afterFrame x) = i.2 := decodeNat_eq_of_decode (decode_pair_fields hx).2
  rw [raw, check, hk, rawFit_eq hx hw, rawChain_eq hw, rawDisjoint_eq hw]

private def verify (q : List Bool × List Bool) : Bool :=
  raw q.1 q.2 && (bitDecode (α := List Row) q.2).isSome && (bitDecode (α := Input) q.1).isSome

open Cslib.Complexity

-- In an `all2` step the context comes first, then the two items.
private theorem polyRawFit {x w : List Bool → List Bool} (hx : IsPolyTime x)
    (hw : IsPolyTime w) : IsPolyTime fun s => rawFit (x s) (w s) := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have zero := polyConst []
  -- The step's context is the bound `k`; its two items are the task and the row.
  have task := snd.comp fst
  have row := snd.comp snd
  have len := task.comp fst
  have rel := (task.comp snd).comp fst
  have due := (task.comp snd).comp snd
  have start := row.comp fst
  have fin := (row.comp snd).comp fst
  have tard := ((row.comp snd).comp snd).comp fst
  have tot := (((row.comp snd).comp snd).comp snd).comp fst
  have tardy := combine Bool.or
    (combine Bool.and (polyNatLt due fin) (polyAddEq tard due fin))
    (combine Bool.and (polyNotB (polyNatLt due fin)) (polyNatEq tard zero))
  have step : IsPolyTime fun s => fits (decodeNat (firstFrame s))
      (taskOf (firstFrame (afterFrame s))) (rowOf (afterFrame (afterFrame s))) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      tardy (polyAddEq start len fin)) (polyNotB (polyNatLt start rel)))
      (polyNotB (polyNatLt fst tot))) (polyNatLt zero len)) (polyNatLt zero due)
  exact polyAll2 (P := fun k p q => fits (decodeNat k) (taskOf p) (rowOf q)) step
    (hx.comp snd) (hx.comp fst) hw

private theorem polyRawChain {w : List Bool → List Bool} (hw : IsPolyTime w) :
    IsPolyTime fun s => rawChain (w s) := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have zero := polyConst []
  have padBits := polyConst (bitEncode pad)
  -- The later row comes first in a step, the earlier one second; `back` and `ahead` are the
  -- tails `(tardiness, total, position)` of the earlier and of the later row.
  have later := snd.comp fst
  have back := ((snd.comp snd).comp snd).comp snd
  have ahead := (later.comp snd).comp snd
  have step : IsPolyTime fun s => follows (rowOf (afterFrame (afterFrame s)))
      (rowOf (firstFrame (afterFrame s))) :=
    combine Bool.or (polyNatEq ((later.comp snd).comp fst) zero)
      (combine Bool.and (polyAddEq ((back.comp snd).comp fst) (ahead.comp fst)
          ((ahead.comp snd).comp fst))
        (polyNatLt ((back.comp snd).comp snd) ((ahead.comp snd).comp snd)))
  exact polyAll2 (P := fun _ p q => follows (rowOf q) (rowOf p)) step zero
    (StreamScan.polyAppend hw (padBits.comp StreamScan.polyDelimit)) (polyPack padBits hw)

private theorem polyRawDisjoint {w : List Bool → List Bool} (hw : IsPolyTime w) :
    IsPolyTime fun s => rawDisjoint (w s) := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  -- The two rows of a pair step are `firstFrame s` and `afterFrame s`.
  have test : IsPolyTime fun s => compatible (rowOf (firstFrame s)) (rowOf (afterFrame s)) :=
    combine Bool.or (combine Bool.or
      (polyNatEq ((((fst.comp snd).comp snd).comp snd).comp snd)
        ((((snd.comp snd).comp snd).comp snd).comp snd))
      (polyNotB (polyNatLt (snd.comp fst) ((fst.comp snd).comp fst))))
      (polyNotB (polyNatLt (fst.comp fst) ((snd.comp snd).comp fst)))
  exact polyAllF (P := fun ws p => allF (fun u v => compatible (rowOf u) (rowOf v)) p ws)
    (polyAllF (P := fun p q => compatible (rowOf p) (rowOf q)) test snd fst) hw hw

private theorem polyRaw {x w : List Bool → List Bool} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => raw (x s) (w s) :=
  combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (polyConst []) (hx.comp polyAfterFrame)) (polyRawFit hx hw)) (polyRawChain hw))
    (polyRawDisjoint hw)

private theorem polyVerify : IsPolyTime verify := by
  -- Split the pair's encoding into the instance frame and the certificate.
  have split : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have instance_bits := polyFirstFrame.comp split
  have certificate_bits := polyAfterFrame.comp split
  have nat := polyDecodable_nat
  have triple : PolyDecodable (ℕ × ℕ × ℕ) := polyDecodable_prod nat (polyDecodable_prod nat nat)
  have rows := polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nat triple))
  have parse := (polyDecodable_prod (polyDecodable_list triple) nat : PolyDecodable Input)
  have test := combine Bool.and (combine Bool.and (polyRaw instance_bits certificate_bits)
    (rows _ certificate_bits)) (parse _ instance_bits)
  refine polyFromRaw test fun ⟨p, q⟩ => ?_
  rw [show bitEncode (p, q) = delimit (bitEncode p) ++ bitEncode q from rfl]
  simp [StreamScan.unframeBits_encode, verify]

/-! ### The size of the canonical certificate -/

/-- A number at most the sum of three numbers of at most `y` bits has at most `y + 2` bits. -/
private theorem size_le_of_le_add {e a b c y : ℕ} (he : e ≤ a + b + c) (ha : a.size ≤ y)
    (hb : b.size ≤ y) (hc : c.size ≤ y) : e.size ≤ y + 2 := by
  rw [Nat.size_le] at ha hb hc ⊢
  rw [pow_add]
  omega

private theorem short {x : List Bool} {i : Input} (hx : bitDecode x = some i) (r : Task i → Row)
    (h : check i (List.ofFn r) = true) (hpos : ∀ t, (r t).2.2.2.2 ≤ i.1.length) :
    (bitEncode (List.ofFn r)).length ≤ x.length * (18 * (x.length + 3) + 9) := by
  obtain ⟨hp, hk⟩ := decode_pair_fields hx
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hfx := length_frames x
  have hK : i.2.size ≤ x.length + 1 := by
    rw [← decodeNat_eq_of_decode hk]
    exact (size_decodeNat_le _).trans (Nat.succ_le_succ (length_afterFrame_le x))
  have hN : i.1.length.size ≤ x.length + 1 :=
    Nat.size_le.mpr (hn.trans_lt (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right two_pos (Nat.le_succ _))))
  have hD (t : Task i) : (deadline i t).size ≤ x.length + 1 := by
    let f := fun a : ℕ × ℕ × ℕ => a.2.2.size - 1
    have hs := sum_le_of_decode f (fun p a ha => by
      have hd := (decode_pair_fields (a := a.2.1) (b := a.2.2)
        (decode_pair_fields (a := a.1) (b := a.2) ha).2).2
      have hb := size_decodeNat_le (afterFrame (afterFrame p))
      rw [decodeNat_eq_of_decode hd] at hb
      have := length_afterFrame_le (afterFrame p)
      have := length_afterFrame_le p
      dsimp [f]
      omega) hp
    have he : (deadline i t).size - 1 ≤ (i.1.map f).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := f) (List.get_mem i.1 t))
    dsimp [deadline] at he ⊢
    omega
  obtain ⟨_, hf, hl, _⟩ := (check_iff i r).mp h
  refine (length_encode_list_le _ (9 * (x.length + 3) + 4) fun a ha => ?_).trans
    (Nat.mul_le_mul (by simpa using hn) (by omega))
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨_, _, _, hc, hτ, hb⟩ := (fits_iff i t _).mp (hf t)
  have he := hl t
  simp only [follows, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
  have hτK : (r t).2.2.1 ≤ i.2 := by
    rcases he with he | ⟨he, _⟩
    · omega
    · omega
  have bnd {e : ℕ} (hle : e ≤ deadline i t + i.2 + i.1.length) : e.size ≤ x.length + 3 :=
    size_le_of_le_add hle (hD t) hK hN
  have h₁ : (r t).1.size ≤ x.length + 3 := bnd (by omega)
  have h₂ : (r t).2.1.size ≤ x.length + 3 := bnd (by omega)
  have h₃ : (r t).2.2.1.size ≤ x.length + 3 := bnd (by omega)
  have h₄ : ((r t).2.2.2.1).size ≤ x.length + 3 := bnd (by omega)
  have h₅ : ((r t).2.2.2.2).size ≤ x.length + 3 := bnd (by have := hpos t; omega)
  change (delimit (bitEncode (r t).1) ++ (delimit (bitEncode (r t).2.1) ++
    (delimit (bitEncode (r t).2.2.1) ++ (delimit (bitEncode ((r t).2.2.2.1)) ++
      bitEncode ((r t).2.2.2.2))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

/-- **SEQUENCING TO MINIMIZE TOTAL TARDINESS WITH RELEASE TIMES belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem totalTardinessWithReleaseTimes_mem_NP :
    totalTardinessWithReleaseTimesDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨X * (C 18 * (X + C 3) + C 9), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [totalTardinessWithReleaseTimesDec, hx, verify]
  | some i =>
    simp only [totalTardinessWithReleaseTimesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨r, hr, hpos⟩ := complete hw hf
      refine ⟨bitEncode (List.ofFn r), by simpa using short hx r hr hpos, ?_⟩
      simp [verify, hx, raw_eq hx (bitDecode_bitEncode (List.ofFn r)), hr]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs =>
        have hc : check i rs = true := by simpa [verify, hx, hw, raw_eq hx hw] using hv
        have hn : i.1.length = rs.length := by
          simp only [check, rowsFit, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hc.1.1.2.1
        obtain ⟨r, rfl⟩ : ∃ r : Task i → Row, rs = List.ofFn r := by
          refine ⟨fun t => rs.get (Fin.cast hn t), ?_⟩
          exact List.ext_getElem (by simpa using hn.symm) (by intros; simp)
        exact sound i r hc

end MetaMathlibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes
