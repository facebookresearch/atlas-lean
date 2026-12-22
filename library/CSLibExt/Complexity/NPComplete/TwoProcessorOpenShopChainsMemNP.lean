/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopChainsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.FinCases

/-!
# OPEN SHOP O2|chains|Cmax belongs to NP

The certificate lists both start and finish times, in job order. The verifier uses binary
addition tests for the durations, checks each job against the deadline and compares each pair
of jobs on each machine. Distinct starts are required even for zero durations. In contrast,
a zero-duration task occupies an empty interval in the within-job test.

The first machine's start time is a strict ranking along every precedence arc: distinct jobs
have distinct starts, and a job finishes no earlier than it starts. Checking the ranking on
arcs thus rules out cycles without computing a transitive closure.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)

private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Arc := ℕ × ℕ
private abbrev Bits := List Bool

private def row (c : List Row) (j : ℕ) : Row := c.getD j ((0, 0), (0, 0))

private def fits (d : ℕ) (job : List ℕ) (r : Row) : Bool :=
  decide (job.length = 2 ∧ r.1.1 + job.getD 0 0 = r.1.2 ∧ r.2.1 + job.getD 1 0 = r.2.2 ∧
    r.1.2 ≤ d ∧ r.2.2 ≤ d ∧
    (r.1.2 ≤ r.1.1 ∨ r.1.2 ≤ r.2.1 ∨ r.2.2 ≤ r.1.1 ∨ r.2.2 ≤ r.2.1))

private def apart (u v : ℕ × ℕ) : Bool :=
  decide ((u.1 < v.1 ∧ u.2 ≤ v.1) ∨ (v.1 < u.1 ∧ v.2 ≤ u.1))

private def separate (r s : Row) : Bool := apart r.1 s.1 && apart r.2 s.2

private def precedes (r s : Row) : Bool :=
  decide (r.1.1 < s.1.1 ∧ r.1.2 ≤ s.1.1 ∧ r.1.2 ≤ s.2.1 ∧ r.2.2 ≤ s.1.1 ∧ r.2.2 ≤ s.2.1)

private def respects (c : List Row) (e : Arc) : Bool :=
  decide (e.1 < c.length ∧ e.2 < c.length) && precedes (row c e.1) (row c e.2)

private def uniqueEnds (a b : Arc) : Bool := decide (a.1 ≠ b.1 ∧ a.2 ≠ b.2)

private def Checks (i : TwoProcessorOpenShopChainsInstance) (c : List Row) : Prop :=
  i.1.1 = 2 ∧ 0 < i.1.2.2 ∧ i.1.2.1.length = c.length ∧
    (∀ j : Fin i.1.2.1.length, fits i.1.2.2 (i.1.2.1.get j) (row c j) = true) ∧
    c.Pairwise (fun r s => separate r s = true) ∧
    i.2.Pairwise (fun a b => uniqueEnds a b = true) ∧ ∀ e ∈ i.2, respects c e = true

private theorem chains {es : List Arc} {c : List Row}
    (hu : es.Pairwise (fun a b => uniqueEnds a b = true))
    (hr : ∀ e ∈ es, respects c e = true) : F3UnitChainsLateJobs.ChainsWellFormed c.length es := by
  simp only [uniqueEnds, decide_eq_true_eq] at hu
  simp only [respects, precedes, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hs : Std.Symm (fun a b : Arc => a.1 ≠ b.1 ∧ a.2 ≠ b.2) :=
    ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  refine ⟨hu.imp (fun h he => h.1 (congrArg Prod.fst he)), fun e he => (hr e he).1,
    fun a ha b hb h => by_contra fun hn => (hu.forall ha hb hn).1 h,
    fun a ha b hb h => by_contra fun hn => (hu.forall ha hb hn).2 h, ?_⟩
  have hlt : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ es) a b →
      (row c a).1.1 < (row c b).1.1 := by
    intro a b h
    induction h with
    | single he => exact (hr _ he).2.1
    | tail _ he ih => exact ih.trans (hr _ he).2.1
  exact fun i hi => lt_irrefl _ (hlt i i hi)

private theorem sound {i : TwoProcessorOpenShopChainsInstance} {c : List Row} (h : Checks i c) :
    WellFormed i ∧ TwoProcessorOpenShopChainsFeasible i := by
  obtain ⟨⟨m, jobs, d⟩, es⟩ := i
  obtain ⟨rfl, hd, hl, hf, hs, hu, hr⟩ := h
  change jobs.length = c.length at hl
  change ∀ j : Fin jobs.length, fits d (jobs.get j) (row c j) = true at hf
  simp only [fits, decide_eq_true_eq, List.get_eq_getElem, List.getD_eq_getElem?_getD] at hf
  have hj : ∀ job ∈ jobs, job.length = 2 := by
    intro job hjob
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hjob
    exact (hf j).1
  have hc := chains hu hr
  rw [← hl] at hc
  let σ (p : Fin 2) (j : Fin jobs.length) :=
    if p = 0 then (row c j).1.1 else (row c j).2.1
  have sep (j k : Fin jobs.length) (hjk : j ≠ k) : separate (row c j) (row c k) = true := by
    have aux (a b : Fin jobs.length) (hab : a < b) : separate (row c a) (row c b) = true := by
      have e := List.pairwise_iff_getElem.mp hs a b (hl ▸ a.isLt) (hl ▸ b.isLt) hab
      rw [List.getElem_eq_getD ((0, 0), (0, 0)), List.getElem_eq_getD ((0, 0), (0, 0))] at e
      exact e
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact aux j k hlt
    · simpa only [separate, apart, or_comm] using aux k j hgt
  simp only [separate, apart, Bool.and_eq_true, decide_eq_true_eq] at sep
  refine ⟨⟨⟨Nat.two_pos, hj, hd⟩, rfl, hc⟩, σ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p j k he
    by_contra hn
    have e := sep j k hn
    change Fin 2 at p
    fin_cases p <;> simp [σ] at he <;> omega
  · intro p j k hlt
    have e := sep k j (fun he => (ne_of_lt hlt) (congrArg (σ p) he))
    have f := hf k
    change Fin 2 at p
    fin_cases p <;> simp [σ, taskLength] at hlt ⊢ <;> omega
  · intro j p q hn
    have f := hf j
    rw [Set.Ico_disjoint_Ico]
    change Fin 2 at p q
    fin_cases p <;> fin_cases q <;> simp [σ, taskLength] at hn ⊢ <;> omega
  · intro p j
    have f := hf j
    change Fin 2 at p
    fin_cases p <;> simp [σ, taskLength] <;> omega
  · intro a b he p q
    have f := hf a
    have e := hr _ he
    simp only [respects, precedes, Bool.and_eq_true, decide_eq_true_eq] at e
    change Fin 2 at p q
    fin_cases p <;> fin_cases q <;> simp [σ, taskLength] <;> omega

private theorem complete {i : TwoProcessorOpenShopChainsInstance} (hw : WellFormed i)
    (hf : TwoProcessorOpenShopChainsFeasible i) : ∃ c, Checks i c := by
  obtain ⟨⟨m, jobs, d⟩, es⟩ := i
  obtain ⟨⟨-, hj, hd⟩, hm, hn, hb, hs, hp, ha⟩ := hw
  change m = 2 at hm
  subst m
  obtain ⟨σ, ⟨hinj, hmach, hjob, hend⟩, harc⟩ := hf
  change Fin 2 → Fin jobs.length → ℕ at σ
  let task (p : Fin 2) (j : Fin jobs.length) :=
    (σ p j, σ p j + (jobs.get j).getD p 0)
  let r (j : Fin jobs.length) : Row := (task 0 j, task 1 j)
  have get (j : Fin jobs.length) : row (List.ofFn r) j = r j := by
    rw [row, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  refine ⟨List.ofFn r, rfl, hd, (List.length_ofFn).symm, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [get]
    have h := Set.Ico_disjoint_Ico.mp (hjob j 0 1 (show (0 : Fin 2) ≠ 1 by decide))
    have h₀ := hend 0 j
    have h₁ := hend 1 j
    have hl : (jobs.get j).length = 2 := hj _ (List.get_mem _ _)
    simp only [fits, r, task, decide_eq_true_eq, taskLength, Fin.val_zero, Fin.val_one]
      at h h₀ h₁ ⊢
    exact ⟨hl, trivial, trivial, h₀, h₁, by omega⟩
  · have pair (p : Fin 2) (a b : Fin jobs.length) (hne : a ≠ b) :
        apart (task p a) (task p b) = true := by
      simp only [apart, task, decide_eq_true_eq]
      rcases lt_or_gt_of_ne ((hinj p).ne hne) with h | h
      · exact .inl ⟨h, hmach p b a h⟩
      · exact .inr ⟨h, hmach p a b h⟩
    apply List.pairwise_iff_getElem.mpr
    intro a b h₁ h₂ hab
    rw [List.getElem_ofFn, List.getElem_ofFn, separate, Bool.and_eq_true]
    exact ⟨pair 0 _ _ (by simp [hab.ne]), pair 1 _ _ (by simp [hab.ne])⟩
  · apply List.Pairwise.imp_of_mem _ hn
    intro a b h₁ h₂ hne
    exact decide_eq_true ⟨fun h => hne (hs a h₁ b h₂ h), fun h => hne (hp a h₁ b h₂ h)⟩
  · rintro ⟨a, b⟩ he
    obtain ⟨h₁, h₂⟩ := hb _ he
    let j : Fin jobs.length := ⟨a, h₁⟩
    let k : Fin jobs.length := ⟨b, h₂⟩
    have hne : j ≠ k := by
      intro h
      have hab : a = b := congrArg Fin.val h
      subst b
      exact ha a (.single he)
    have strict : σ 0 j < σ 0 k := lt_of_le_of_ne
      ((Nat.le_add_right _ _).trans (harc j k he 0 0)) ((hinj 0).ne hne)
    simp only [respects, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn]
    refine ⟨⟨h₁, h₂⟩, ?_⟩
    change precedes (row (List.ofFn r) j) (row (List.ofFn r) k) = true
    rw [get, get, precedes, decide_eq_true_eq]
    exact ⟨strict, harc j k he 0 0, harc j k he 0 1, harc j k he 1 0, harc j k he 1 1⟩

/-! ### Pairwise checks on framed lists

Drop the first frame only if it passes against all remaining frames. A failure leaves a
nonempty fixed point; otherwise at most one iteration per frame empties the input.
-/

private def step (p : Bits → Bits → Bool) (x : Bits) : Bits :=
  if allF p (firstFrame x) (afterFrame x) then afterFrame x else x

private def pairs (p : Bits → Bits → Bool) (x : Bits) : Bool :=
  ((step p)^[(bitEncode x).length + 1] x).isEmpty

private theorem polyPairs {p : Bits → Bits → Bool}
    (hp : IsPolyTime fun s => p (firstFrame s) (afterFrame s)) : IsPolyTime (pairs p) := by
  have hid : IsPolyTime (fun s : Bits => s) :=
    polyFromRaw (f := unframeBits) (polyBlocks _ _ _) unframeBits_encode
  have hs : IsPolyTime (step p) :=
    polyIte (polyAllF hp polyFirstFrame polyAfterFrame) polyAfterFrame hid
  refine (IsPolyTime.iterate hs 0 ?_).comp polyIsEmpty
  intro x
  simp only [length_bitEncode_bits, step]
  split
  · have := length_afterFrame_le x
    omega
  · exact le_rfl

private theorem pairs_decode {α : Type} [BitstringEncoding α] {p : Bits → Bits → Bool}
    {q : α → α → Bool} {x : Bits} {l : List α} (hd : bitDecode x = some l)
    (he : ∀ a b u v, bitDecode a = some u → bitDecode b = some v → p a b = q u v) :
    pairs p x = true ↔ l.Pairwise (fun u v => q u v = true) := by
  unfold pairs
  have hlen : x.length ≤ (bitEncode x).length + 1 := by rw [length_bitEncode_bits]; omega
  generalize (bitEncode x).length + 1 = n at hlen ⊢
  induction n generalizing x l with
  | zero =>
    have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst x
    have hl : ([] : List α) = l := Option.some.inj hd
    subst l
    simp
  | succ n ih =>
    by_cases hx : x = []
    · subst x
      have hl : ([] : List α) = l := Option.some.inj hd
      subst l
      rw [Function.iterate_fixed (show step p [] = [] by unfold step; split <;> rfl)]
      simp
    cases hu : undelimit x with
    | none => rw [decode_list_none_of_undelimit_none hx hu] at hd; contradiction
    | some pr =>
      obtain ⟨a, t⟩ := pr
      obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      rw [decode_list_delimit] at hd
      obtain ⟨u, ha, hm⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨us, ht, rfl⟩ := Option.map_eq_some_iff.mp hm
      have heq := allF_decode (P := p) (Q := q u) (c := a) ht (fun b v => he a b u v ha)
      have hstep : step p (delimit a ++ t) =
          if us.all (q u) then t else delimit a ++ t := by simp [step, heq]
      rw [List.pairwise_cons, ← List.all_eq_true]
      split at hstep
      · rename_i ok
        rw [Function.iterate_succ_apply, hstep, and_iff_right ok]
        exact ih ht (by simp only [List.length_append, length_delimit] at hlen; omega)
      · rename_i bad
        rw [Function.iterate_fixed hstep, List.isEmpty_iff]
        exact iff_of_false hx (fun h => bad h.1)

/-! ### The verifier on bit strings -/

private def readPair (x : Bits) : ℕ × ℕ := (decodeNat (firstFrame x), decodeNat (afterFrame x))

private def readRow (x : Bits) : Row := (readPair (firstFrame x), readPair (afterFrame x))

private def jobCheck (d job r : Bits) : Bool :=
  frameCountEq (encodeNat 2) job && fits (decodeNat d)
    [decodeNat (frameAt (encodeNat 0) job), decodeNat (frameAt (encodeNat 1) job)] (readRow r)

private def arcCheck (w e : Bits) : Bool :=
  frameLt (firstFrame e) w && frameLt (afterFrame e) w &&
    precedes (readRow (frameAt (firstFrame e) w)) (readRow (frameAt (afterFrame e) w))

private def checkRaw (x w : Bits) : Bool :=
  let m := firstFrame (firstFrame x)
  let jobs := firstFrame (afterFrame (firstFrame x))
  let d := afterFrame (afterFrame (firstFrame x))
  let es := afterFrame x
  decide (decodeNat m = 2) && (decide (0 < decodeNat d) &&
    (all2 jobCheck d jobs w && (pairs (fun a b => separate (readRow a) (readRow b)) w &&
      (pairs (fun a b => uniqueEnds (readPair a) (readPair b)) es && allF arcCheck w es))))

private def verify (z : Bits × Bits) : Bool :=
  (bitDecode (α := TwoProcessorOpenShopChainsInstance) z.1).isSome &&
    (bitDecode (α := List Row) z.2).isSome && checkRaw z.1 z.2

private theorem readPair_eq {x : Bits} {e : ℕ × ℕ} (h : bitDecode x = some e) : readPair x = e :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private theorem readRow_eq {x : Bits} {r : Row} (h : bitDecode x = some r) : readRow x = r :=
  Prod.ext (readPair_eq (decode_pair_fields h).1) (readPair_eq (decode_pair_fields h).2)

private theorem jobCheck_eq {d job r : Bits} {js : List ℕ} {s : Row}
    (hj : bitDecode job = some js) (hr : bitDecode r = some s) :
    jobCheck d job r = fits (decodeNat d) js s := by
  rw [jobCheck, frameCountEq_decode hj, readRow_eq hr, show decodeNat (encodeNat 2) = 2 by rfl]
  by_cases hl : js.length = 2
  · have get (j : ℕ) (h : j < 2) : decodeNat (frameAt (encodeNat j) job) = js.getD j 0 := by
      have e : decodeNat (encodeNat j) = j := Option.some.inj (bitDecode_bitEncode j)
      have g : decodeNat (frameAt (encodeNat j) job) = js[decodeNat (encodeNat j)]'(
          by omega) := Option.some.inj (frameAt_decode hj (by omega))
      rw [g, List.getElem_eq_getD 0, e]
    simp [fits, get 0 (by decide), get 1 (by decide), hl]
  · simp [hl, fits]

private theorem arcCheck_eq {w e : Bits} {c : List Row} {a : Arc}
    (hw : bitDecode w = some c) (he : bitDecode e = some a) : arcCheck w e = respects c a := by
  have h₁ : decodeNat (firstFrame e) = a.1 := Option.some.inj (decode_pair_fields he).1
  have h₂ : decodeNat (afterFrame e) = a.2 := Option.some.inj (decode_pair_fields he).2
  have get (b : Bits) (h : decodeNat b < c.length) :
      readRow (frameAt b w) = row c (decodeNat b) := by
    rw [readRow_eq (frameAt_decode hw h), List.getElem_eq_getD ((0, 0), (0, 0))]
    rfl
  rw [arcCheck, frameLt_decode hw, frameLt_decode hw, respects, ← h₁, ← h₂]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr_right fun h => by rw [get _ h.1, get _ h.2]

private theorem verify_iff {x w : Bits} {i : TwoProcessorOpenShopChainsInstance} {c : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ Checks i c := by
  obtain ⟨hi, he⟩ := decode_pair_fields hx
  obtain ⟨hm, hrest⟩ := decode_pair_fields hi
  obtain ⟨hj, hd⟩ := decode_pair_fields hrest
  have em : decodeNat (firstFrame (firstFrame x)) = i.1.1 := Option.some.inj hm
  have ed : decodeNat (afterFrame (afterFrame (firstFrame x))) = i.1.2.2 := Option.some.inj hd
  have hrows := pairs_decode (p := fun a b => separate (readRow a) (readRow b))
    (q := separate) hw (fun a b u v ha hb => by rw [readRow_eq ha, readRow_eq hb])
  have harcs := pairs_decode (p := fun a b => uniqueEnds (readPair a) (readPair b))
    (q := uniqueEnds) he (fun a b u v ha hb => by rw [readPair_eq ha, readPair_eq hb])
  have hcheck := all2_decode (P := jobCheck) (c := afterFrame (afterFrame (firstFrame x)))
    (Q := fits i.1.2.2) hj hw (fun _ _ _ _ h g => by rw [jobCheck_eq h g, ed])
  have hprec := allF_decode (P := arcCheck) (c := w) (Q := respects c) he
    (fun _ _ => arcCheck_eq hw)
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, em, ed, hcheck,
    hprec, Bool.and_eq_true, decide_eq_true_eq, hrows, harcs, List.all_eq_true, Checks, and_assoc]
  by_cases hl : i.1.2.1.length = c.length
  · have hz : (i.1.2.1.zip c).length = i.1.2.1.length := by simp [hl]
    have aux : (∀ z ∈ i.1.2.1.zip c, fits i.1.2.2 z.1 z.2 = true) ↔
        ∀ j : Fin i.1.2.1.length, fits i.1.2.2 (i.1.2.1.get j) (row c j) = true := by
      constructor
      · intro h j
        have hz' : j.val < (i.1.2.1.zip c).length := by rw [hz]; exact j.isLt
        have h' := h _ (List.getElem_mem hz')
        rw [List.getElem_zip] at h'
        have hlt : j.val < c.length := by rw [← hl]; exact j.isLt
        simpa only [row, List.get_eq_getElem, List.getD_eq_getElem _ _ hlt] using h'
      · intro h z hz'
        obtain ⟨j, hlt, rfl⟩ := List.mem_iff_getElem.mp hz'
        rw [List.getElem_zip]
        have h' := h ⟨j, by omega⟩
        simpa only [row, List.get_eq_getElem,
          List.getD_eq_getElem _ _ (show j < c.length by omega)] using h'
    rw [aux]
  · simp [hl]

/-! ### Polynomial time -/

private theorem polyLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) ≤ decodeNat (b s)) := by
  convert polyNotB (polyNatLt hb ha) using 2 with s
  rw [Bool.eq_iff_iff]
  simp

open Cslib.Complexity.Karp Cslib.Complexity.FramedCNF in
-- The two durations are checked separately. Normalize all three fields, since a payload
-- need not be the canonical encoding of its value, then select both summands in SUBSET-SUM.
private theorem polyJob : IsPolyTime fun s => jobCheck (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have duration {t p : Bits → Bits} (ht : IsPolyTime t) (hp : IsPolyTime p) :
      IsPolyTime fun s => decide ((readPair (t s)).1 + decodeNat (p s) = (readPair (t s)).2) := by
    have hn := NormalizeMachine.isPolyTime_normalizeNat
    have h : IsPolyTime fun s => encodeSS [(readPair (t s)).1, decodeNat (p s)]
        (readPair (t s)).2 := by
      convert polyPack ((ht.comp polyAfterFrame).comp hn)
        (polyPack ((ht.comp polyFirstFrame).comp hn) ((hp.comp hn).comp polyDelimit)) using 2 with s
      simp [encodeSS, readPair, normalizeNat_eq_encode_decode]
    convert (polyPair h (polyConst [true, true])).comp isPolyTime_ssCheck using 2 with s
    rw [Bool.eq_iff_iff, Function.comp_apply, SSVerify.ssCheck_encode]
    simp [SSVerify.pick]
  have j := polyAfterFrame.comp polyFirstFrame
  have r := polyAfterFrame.comp polyAfterFrame
  have u := r.comp polyFirstFrame
  have v := r.comp polyAfterFrame
  have a := u.comp polyFirstFrame
  have b := u.comp polyAfterFrame
  have f := v.comp polyFirstFrame
  have g := v.comp polyAfterFrame
  have disj := combine Bool.or (polyLe b a) (combine Bool.or (polyLe b f)
    (combine Bool.or (polyLe g a) (polyLe g f)))
  have hd := combine Bool.and (polyLe b polyFirstFrame)
    (combine Bool.and (polyLe g polyFirstFrame) disj)
  have ht := combine Bool.and (duration u (polyFrameAt (polyConst (encodeNat 0)) j))
    (combine Bool.and (duration v (polyFrameAt (polyConst (encodeNat 1)) j)) hd)
  convert combine Bool.and (polyFrameCountEq (polyConst (encodeNat 2)) j) ht using 2 with s
  rw [Bool.eq_iff_iff]
  simp only [jobCheck, fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  simp [readPair, readRow]

private theorem polySeparate : IsPolyTime fun s =>
    separate (readRow (firstFrame s)) (readRow (afterFrame s)) := by
  have aux {r s : Bits → Bits} (hr : IsPolyTime r) (hs : IsPolyTime s) :
      IsPolyTime fun x => apart (readPair (r x)) (readPair (s x)) := by
    have a := hr.comp polyFirstFrame
    have b := hs.comp polyFirstFrame
    convert combine Bool.or (combine Bool.and (polyNatLt a b) (polyLe (hr.comp polyAfterFrame) b))
      (combine Bool.and (polyNatLt b a) (polyLe (hs.comp polyAfterFrame) a)) using 2 with x
    rw [Bool.eq_iff_iff]
    simp only [apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rfl
  exact combine Bool.and
    (aux (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (aux (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyArc : IsPolyTime fun s => arcCheck (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have a := t.comp f
  have b := t.comp t
  have u := polyFrameAt a f
  have v := polyFrameAt b f
  have s := (u.comp f).comp f
  have i := (u.comp f).comp t
  have j := (u.comp t).comp t
  have k := (v.comp f).comp f
  have l := (v.comp t).comp f
  have h := combine Bool.and (polyNatLt s k) (combine Bool.and (polyLe i k)
    (combine Bool.and (polyLe i l) (combine Bool.and (polyLe j k) (polyLe j l))))
  convert combine Bool.and (combine Bool.and (polyFrameLt a f) (polyFrameLt b f)) h using 2 with x
  rw [Bool.eq_iff_iff]
  simp only [arcCheck, precedes, Bool.and_eq_true, decide_eq_true_eq]
  rfl

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun z => checkRaw (x z) (w z) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have hu : IsPolyTime fun s => uniqueEnds (readPair (firstFrame s)) (readPair (afterFrame s)) := by
    convert combine Bool.and (polyNotB (polyNatEq (f.comp f) (t.comp f)))
      (polyNotB (polyNatEq (f.comp t) (t.comp t))) using 2 with s
    rw [Bool.eq_iff_iff]
    rw [uniqueEnds, decide_eq_true_eq]
    simp [readPair]
  have shop := hx.comp f
  have jobs := (shop.comp t).comp f
  have d := (shop.comp t).comp t
  have edges := hx.comp t
  have he := polyPairs (p := fun a b => uniqueEnds (readPair a) (readPair b)) hu
  have hr := polyPairs (p := fun a b => separate (readRow a) (readRow b)) polySeparate
  have hc := combine Bool.and (edges.comp he) (polyAllF polyArc hw edges)
  have hs := combine Bool.and (polyAll2 polyJob d jobs hw) (combine Bool.and (hw.comp hr) hc)
  exact combine Bool.and (polyNatEq (shop.comp f) (polyConst (encodeNat 2)))
    (combine Bool.and (polyNatLt (polyConst []) d) hs)

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hi : PolyDecodable TwoProcessorOpenShopChainsInstance := polyDecodable_prod
    (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn)) hn))
    (polyDecodable_list hp)
  have hw : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod hp hp)
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have w := polyAfterFrame.comp bits
  apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ x) (hw _ w)) (polyCheck x w))
  rintro ⟨a, b⟩
  have e : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Certificate size and NP membership -/

private theorem certLength {x : Bits} {i : TwoProcessorOpenShopChainsInstance} {c : List Row}
    (hx : bitDecode x = some i) (hc : Checks i c) :
    (bitEncode c).length ≤ x.length * (18 * x.length + 9) := by
  obtain ⟨-, -, hl, hf, -⟩ := hc
  have bounds : c.length ≤ x.length ∧ i.1.2.2.size ≤ x.length := by
    obtain ⟨shop, arcs, rfl, hs, -⟩ := decoded_pair_parts hx
    obtain ⟨m, rest, rfl, -, hr⟩ := decoded_pair_parts hs
    obtain ⟨jobs, d, rfl, hj, hd⟩ := decoded_pair_parts hr
    have hn : decodeNat d = i.1.2.2 := Option.some.inj hd
    have hsize := Cslib.Complexity.FramedCNF.length_normalizeNat_le d
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hn,
      BinaryNatEncoding.length_encodeNat] at hsize
    refine ⟨hl.symm.le.trans ((decoded_list_length_le hj).trans ?_), hsize.trans ?_⟩ <;>
      simp only [List.length_append, length_delimit] <;> omega
  have entry (r : Row) (h : r ∈ c) : (delimit (bitEncode r)).length ≤ 18 * x.length + 9 := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
    have f := hf ⟨j, by omega⟩
    simp only [fits, row, List.getD_eq_getElem _ _ hj, decide_eq_true_eq] at f
    have hsize (a : ℕ) (ha : a ≤ i.1.2.2) := (Nat.size_le_size ha).trans bounds.2
    have s₀ := hsize c[j].1.1 (by omega)
    have e₀ := hsize c[j].1.2 (by omega)
    have s₁ := hsize c[j].2.1 (by omega)
    have e₁ := hsize c[j].2.2 (by omega)
    change (delimit (delimit (bitEncode c[j].1) ++ bitEncode c[j].2)).length ≤ _
    simp only [length_delimit, List.length_append, BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ bounds.1)
  clear hf bounds hl
  induction c with
  | nil => exact le_of_eq (by rw [List.length_nil, Nat.zero_mul]; rfl)
  | cons r rs ih =>
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun s h => entry s (List.mem_cons_of_mem _ h))
      (entry r List.mem_cons_self)

/-- **OPEN SHOP `O2|chains|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoProcessorOpenShopChains_mem_NP :
    twoProcessorOpenShopChainsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 18 * Polynomial.X + Polynomial.C 9), verify,
    polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TwoProcessorOpenShopChainsInstance) x with
  | none => simp [twoProcessorOpenShopChainsDec, hx, verify]
  | some i =>
    simp only [twoProcessorOpenShopChainsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc⟩ := complete hw hf
      exact ⟨bitEncode c, by simpa using certLength hx hc,
        (verify_iff hx (bitDecode_bitEncode c)).mpr hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains
