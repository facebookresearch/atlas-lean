/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# Serial batching with a bound on the weight of late jobs belongs to NP

Use the start of setup as the batch identifier. In input order, each job reports this start,
the completion of its batch and the contributions of all jobs to the batch's processing time.
The verifier checks the contributions, adds them to the start and setup time, and checks that
no later batch starts before this one finishes. A final sum charges the weight of a job exactly
when its due date precedes its completion. All sums use the binary SUBSET-SUM verifier with
every summand selected.

Idle time and gaps in batch numbering need not be encoded: cap each setup start by the sum of
the durations of the earlier nonempty batches. Both bounds respect the order constraints, and
moving a job earlier cannot increase its charge.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs

open SerialBatchingWeightedCompletion
  (numJobs proc weight batchCompletion completion IsBatchSchedule)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (pick ssCheck)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Inst := SerialBatchingWeightedLateJobsInstance
private abbrev Job (i : Inst) := Fin (numJobs i.1)

private def cost (i : Inst) (b : Job i → ℕ) (S : ℕ → ℕ) :=
  ∑ j ∈ Finset.univ.filter (fun j => dueDate i j < completion i.1 b S j), weight i.1 j

private def horizon (i : Inst) := numJobs i.1 * i.1.1 + ∑ j, proc i.1 j

/-- Bound the schedule and relabel the batches by their setup starts. -/
private theorem bounded_schedule {i : Inst} (hw : WellFormed i)
    (hf : SerialBatchingWeightedLateJobsFeasible i) :
    ∃ b : Job i → ℕ, IsBatchSchedule i.1 b id ∧ cost i b id ≤ i.1.2.2 ∧
      ∀ j, completion i.1 b id j ≤ horizon i := by
  obtain ⟨b, S, hs, hk⟩ := hf
  let B := Finset.univ.image b
  let dur := fun k => i.1.1 + ∑ j ∈ Finset.univ.filter (fun j => b j = k), proc i.1 j
  let before := fun k => B.filter (· < k)
  let T := fun k => min (S k) (∑ l ∈ before k, dur l)
  have htotal : ∑ l ∈ B, dur l ≤ horizon i := by
    unfold dur horizon
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem b hj)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Finset.card_image_le.trans (by simp [numJobs]))) _
  have hend (j : Job i) : T (b j) + dur (b j) ≤
      ∑ l ∈ insert (b j) (before (b j)), dur l := by
    rw [Finset.sum_insert (by simp [before]), add_comm (dur (b j))]
    exact Nat.add_le_add_right (min_le_right _ _) _
  have hstep (j k : Job i) (h : b j < b k) : T (b j) + dur (b j) ≤ T (b k) := by
    apply le_min
    · refine le_trans (Nat.add_le_add_right (min_le_left _ _) _) ?_
      simpa only [batchCompletion, dur, add_assoc] using hs j k h
    · refine (hend j).trans (Finset.sum_le_sum_of_subset ?_)
      exact Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
        (Finset.mem_univ j), h⟩) (Finset.monotone_filter_right _ fun _ _ hl => hl.trans h)
  have hlt (j k : Job i) (h : b j < b k) : T (b j) < T (b k) := by
    have hpos : 0 < i.1.1 := hw.1
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.add_pos_left hpos _)) (hstep j k h)
  have heq (j k : Job i) : T (b j) = T (b k) ↔ b j = b k := by
    constructor
    · intro h
      exact le_antisymm (le_of_not_gt fun h' => (hlt k j h').ne h.symm)
        (le_of_not_gt fun h' => (hlt j k h').ne h)
    · exact congrArg T
  have hc (j : Job i) : completion i.1 (T ∘ b) id j = T (b j) + dur (b j) := by
    simp only [completion, batchCompletion, Function.comp_apply, id_eq, heq, dur, add_assoc]
  refine ⟨T ∘ b, ?_, ?_, ?_⟩
  · intro j k h
    change completion i.1 (T ∘ b) id j ≤ T (b k)
    rw [hc]
    apply hstep
    rcases lt_trichotomy (b j) (b k) with h' | h' | h'
    · exact h'
    · exact (ne_of_lt h ((heq j k).mpr h')).elim
    · exact (not_lt_of_ge (hlt k j h').le h).elim
  · refine le_trans (b := cost i b S) (Finset.sum_le_sum_of_subset ?_) hk
    intro j hj
    rw [Finset.mem_filter, hc] at hj
    refine Finset.mem_filter.mpr ⟨hj.1, hj.2.trans_le ?_⟩
    rw [completion, batchCompletion, add_assoc]
    exact Nat.add_le_add_right (min_le_left _ _) _
  · intro j
    rw [hc]
    exact (hend j).trans ((Finset.sum_le_sum_of_subset (Finset.insert_subset
      (Finset.mem_image_of_mem b (Finset.mem_univ j)) (Finset.filter_subset _ B))).trans htotal)

/-! ### The certificate in job order -/

-- Setup start, completion, due date, job data, processing contributions.
private abbrev Row := ℕ × ℕ × ℕ × (ℕ × ℕ) × List ℕ
private abbrev Cert := List Row × ℕ × List ℕ
private abbrev job (r : Row) := r.2.2.2.1
private abbrev date (r : Row) := r.2.2.1
private abbrev parts (r : Row) := r.2.2.2.2
private def charge (r : Row) := if date r < r.2.1 then (job r).2 else 0
private def part (r t : Row) := if t.1 = r.1 then (job t).1 else 0

private def Valid (s : ℕ) (rs : List Row) (r : Row) : Prop :=
  rs.map (part r) = parts r ∧ (r.1 :: s :: parts r).sum = r.2.1 ∧
    ∀ t ∈ rs, r.1 < t.1 → r.2.1 ≤ t.1

private def Accept (i : Inst) (c : Cert) : Prop :=
  0 < i.1.1 ∧ c.1.map job = i.1.2.1 ∧ c.1.map date = i.2 ∧
    (∀ r ∈ c.1, Valid i.1.1 c.1 r) ∧ c.1.map charge = c.2.2 ∧
    c.2.2.sum = c.2.1 ∧ c.2.1 ≤ i.1.2.2

private theorem charge_sum (i : Inst) (b : Job i → ℕ) (r : Job i → Row)
    (hj : ∀ j, job (r j) = i.1.2.1.get j) (hd : ∀ j, date (r j) = dueDate i j)
    (hc : ∀ j, (r j).2.1 = completion i.1 b id j) :
    ((List.ofFn r).map charge).sum = cost i b id := by
  rw [List.map_ofFn, List.sum_ofFn, cost, Finset.sum_filter]
  simp only [Function.comp_apply, charge, hj, hd, hc, weight]

private theorem sound {i : Inst} {c : Cert} (h : Accept i c) :
    WellFormed i ∧ SerialBatchingWeightedLateJobsFeasible i := by
  obtain ⟨rs, total, ws⟩ := c
  obtain ⟨hs, hj, hd, hv, hw, ht, hk⟩ := h
  dsimp only at hj hd hv hw ht hk
  have hn : rs.length = numJobs i.1 := by simpa using congrArg List.length hj
  have hdlen : i.2.length = numJobs i.1 := by rw [← hd, List.length_map, hn]
  obtain ⟨r, rfl⟩ : ∃ r : Job i → Row, rs = List.ofFn r := by
    unfold Job
    rw [← hn]
    exact ⟨rs.get, (List.ofFn_get rs).symm⟩
  have hj' : ∀ j, job (r j) = i.1.2.1.get j := by
    rw [List.map_ofFn] at hj
    exact congrFun (List.ofFn_injective (hj.trans (List.ofFn_get _).symm))
  have hd' (j : Job i) : date (r j) = dueDate i j := by
    simp [dueDate, ← hd, List.map_ofFn, j.isLt]
  rw [List.forall_mem_ofFn_iff] at hv
  let b := fun j => (r j).1
  have hc (j : Job i) : (r j).2.1 = completion i.1 b id j := by
    rw [← (hv j).2.1, ← (hv j).1, List.map_ofFn, List.sum_cons, List.sum_cons,
      List.sum_ofFn, completion, batchCompletion, Finset.sum_filter]
    simp only [id_eq, Function.comp_apply, part, hj', b, proc, add_assoc]
  refine ⟨⟨hs, hdlen⟩, b, id, ?_, ?_⟩
  · intro j k hlt
    change completion i.1 b id j ≤ (r k).1
    rw [← hc]
    exact (hv j).2.2 (r k) (List.mem_ofFn.mpr ⟨k, rfl⟩) hlt
  · change cost i b id ≤ _
    rw [← charge_sum i b r hj' hd' hc, hw, ht]
    exact hk

private def row (i : Inst) (b : Job i → ℕ) (j : Job i) : Row :=
  (b j, completion i.1 b id j, dueDate i j, i.1.2.1.get j,
    List.ofFn fun k => if b k = b j then proc i.1 k else 0)

private def certificate (i : Inst) (b : Job i → ℕ) : Cert :=
  let rs := List.ofFn (row i b)
  (rs, cost i b id, rs.map charge)

private theorem complete {i : Inst} (hw : WellFormed i) {b : Job i → ℕ}
    (hs : IsBatchSchedule i.1 b id) (hk : cost i b id ≤ i.1.2.2) :
    Accept i (certificate i b) := by
  refine ⟨hw.1, ?_, ?_, ?_, rfl, charge_sum i b (row i b) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl), hk⟩
  · rw [certificate, List.map_ofFn]
    exact List.ofFn_get _
  · apply List.ext_getElem
    · simp [certificate, hw.2]
    · intro j hj hj'
      simp [certificate, row, date, dueDate, hj']
  · simp only [certificate, List.forall_mem_ofFn_iff]
    intro j
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_ofFn]
      rfl
    · simp only [row, parts, List.sum_cons, List.sum_ofFn, completion, batchCompletion,
        Finset.sum_filter, id_eq, add_assoc]
    · rw [List.forall_mem_ofFn_iff]
      exact fun k => hs j k

/-! ### Arithmetic and list checks on the framed encoding -/

private abbrev Bits := List Bool

-- As in the 3-PARTITION verifier, append a high bit to a noncanonical numeral before
-- presenting it to SUBSET-SUM, whose parser requires canonical numerals.
private def canonical : Bits → Bits :=
  blocks [] (fun b => [true, b]) (fun o => if o = some false then [true, true, false] else [false])

private def sumTest (xs t : Bits) : Bool :=
  ssCheck (canonical (delimit t ++ xs)) (marks [true] xs)

private theorem canonical_cons (p xs : Bits) :
    canonical (delimit p ++ xs) = delimit (encodeNat (decodeNat p)) ++ canonical xs := by
  rw [canonical, blocks_frame, ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    Cslib.Complexity.FramedCNF.normalizeNat, List.nil_append]
  split <;> simp [Cslib.Complexity.Karp.Emit3.delimit_eq]

private theorem sumTest_iff {xs : Bits} {as : List ℕ} (hx : bitDecode xs = some as) (t : Bits) :
    sumTest xs t = true ↔ as.sum = decodeNat t := by
  rw [decode_list_nat] at hx
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
  rw [sumTest, canonical_cons, blocks_decode_sound hp, marks_frames]
  clear hp hx
  have he : canonical (ps.map delimit).flatten =
      (ps.map decodeNat).flatMap (fun n => delimit (encodeNat n)) := by
    induction ps with
    | nil => simp [canonical]
    | cons p ps ih => simp only [List.map_cons, List.flatten_cons, canonical_cons, ih,
        List.flatMap_cons]
  rw [he, ← encodeSS, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  clear he
  have hm : pick (ps.map decodeNat) (List.replicate ps.length true) = ps.map decodeNat := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [List.replicate_succ, pick, ih]
  simp [hm]

private theorem polySumTest {xs t : Bits → Bits} (hx : IsPolyTime xs) (ht : IsPolyTime t) :
    IsPolyTime fun z => sumTest (xs z) (t z) :=
  (polyPair ((polyPack ht hx).comp (polyBlocks _ _ _ : IsPolyTime canonical))
    (hx.comp (polyBlocks _ _ _ : IsPolyTime (marks [true])))).comp isPolyTime_ssCheck

-- Compare a column of the certificate with a separate list, including its length.
private theorem mapRows {β : Type} [BitstringEncoding β] (f : Row → β)
    {P : Bits → Bits → Bits → Bool} {c x y : Bits} {rs : List Row} {bs : List β}
    (hx : bitDecode x = some rs) (hy : bitDecode y = some bs)
    (h : ∀ u v r b, bitDecode u = some r → bitDecode v = some b →
      (P c u v = true ↔ f r = b)) : all2 P c x y = true ↔ rs.map f = bs := by
  classical
  rw [all2_decode (Q := fun r b => decide (f r = b)) hx hy (fun u v r b hu hv =>
    Bool.eq_iff_iff.mpr ((h u v r b hu hv).trans decide_eq_true_iff.symm))]
  clear hx hy
  induction rs generalizing bs with
  | nil => cases bs <;> simp
  | cons r rs ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.cons.injEq] at ih ⊢
      rw [← ih, and_left_comm]

private theorem allRows (Q : Row → Prop) {P : Bits → Bits → Bool} {c x : Bits} {rs : List Row}
    (hx : bitDecode x = some rs)
    (h : ∀ u r, bitDecode u = some r → (P c u = true ↔ Q r)) :
    allF P c x = true ↔ ∀ r ∈ rs, Q r := by
  classical
  rw [allF_decode (Q := fun r => decide (Q r)) hx (fun u r hu =>
    Bool.eq_iff_iff.mpr ((h u r hu).trans decide_eq_true_iff.symm))]
  simp

/-! ### The raw verifier -/

private abbrev start (u : Bits) := firstFrame u
private abbrev finish (u : Bits) := firstFrame (afterFrame u)
private abbrev due (u : Bits) := firstFrame (afterFrame (afterFrame u))
private abbrev dataBits (u : Bits) := firstFrame (afterFrame (afterFrame (afterFrame u)))
private abbrev terms (u : Bits) := afterFrame (afterFrame (afterFrame (afterFrame u)))

private def sameJob (_ u v : Bits) :=
  decide (decodeNat (firstFrame (dataBits u)) = decodeNat (firstFrame v)) &&
  decide (decodeNat (afterFrame (dataBits u)) = decodeNat (afterFrame v))

private def sameDate (_ u v : Bits) := decide (decodeNat (due u) = decodeNat v)

private def sameCharge (_ u v : Bits) :=
  decide (decodeNat (if decide (decodeNat (due u) < decodeNat (finish u)) then
    afterFrame (dataBits u) else []) = decodeNat v)

private def samePart (k u v : Bits) :=
  decide (decodeNat (if decide (decodeNat (start u) = decodeNat k) then
    firstFrame (dataBits u) else []) = decodeNat v)

private def ordered (u v : Bits) :=
  !decide (decodeNat (start u) < decodeNat (start v)) ||
    !decide (decodeNat (start v) < decodeNat (finish u))

-- The context consists of the setup time followed by the entire table of rows.
private def validRaw (c u : Bits) :=
  all2 samePart (start u) (afterFrame c) (terms u) &&
  (sumTest (delimit (start u) ++ (delimit (firstFrame c) ++ terms u)) (finish u) &&
    allF ordered u (afterFrame c))

private def check (x w : Bits) :=
  let s := firstFrame (firstFrame x)
  let js := afterFrame (firstFrame x)
  let rs := firstFrame w
  let z := afterFrame w
  decide (decodeNat [] < decodeNat s) && (all2 sameJob [] rs (firstFrame js) &&
    (all2 sameDate [] rs (afterFrame x) && (allF validRaw (delimit s ++ rs) rs &&
      (all2 sameCharge [] rs (afterFrame z) && (sumTest (afterFrame z) (firstFrame z) &&
        !decide (decodeNat (afterFrame js) < decodeNat (firstFrame z)))))))

private def verify (q : Bits × Bits) :=
  (bitDecode (α := Inst) q.1).isSome && ((bitDecode (α := Cert) q.2).isSome && check q.1 q.2)

private theorem fields {u : Bits} {r : Row} (h : bitDecode u = some r) :
    decodeNat (start u) = r.1 ∧ decodeNat (finish u) = r.2.1 ∧ decodeNat (due u) = date r ∧
    decodeNat (firstFrame (dataBits u)) = (job r).1 ∧
    decodeNat (afterFrame (dataBits u)) = (job r).2 ∧ bitDecode (terms u) = some (parts r) := by
  obtain ⟨a, b, d, ⟨p, v⟩, l⟩ := r
  obtain ⟨ha, h₁⟩ := decode_pair_fields h
  obtain ⟨hb, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hd, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hpv, hl⟩ := decode_pair_fields h₃
  obtain ⟨hp, hv⟩ := decode_pair_fields hpv
  exact ⟨Option.some.inj ha, Option.some.inj hb, Option.some.inj hd, Option.some.inj hp,
    Option.some.inj hv, hl⟩

private theorem validRaw_iff {s x u : Bits} {rs : List Row} {r : Row}
    (hx : bitDecode x = some rs) (hu : bitDecode u = some r) :
    validRaw (delimit s ++ x) u = true ↔ Valid (decodeNat s) rs r := by
  obtain ⟨ha, hb, -, -, -, hl⟩ := fields hu
  have hsum : bitDecode (delimit (start u) ++ (delimit s ++ terms u)) =
      some (r.1 :: decodeNat s :: parts r) := by
    rw [decode_list_delimit, decode_list_delimit, hl]
    change some (decodeNat (start u) :: decodeNat s :: parts r) = _
    rw [ha]
  simp only [validRaw, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    sumTest_iff hsum, hb, Valid]
  refine and_congr (mapRows (part r) hx hl ?_) (and_congr_right fun _ =>
    allRows (fun t => r.1 < t.1 → r.2.1 ≤ t.1) hx ?_)
  · intro v z t n hv hz
    obtain ⟨ht, -, -, hp, -⟩ := fields hv
    rw [samePart, decide_eq_true_eq, ht, ha, (Option.some.inj hz : decodeNat z = n)]
    simp only [decide_eq_true_eq, apply_ite decodeNat, hp, show decodeNat [] = 0 from rfl, part]
  · intro v t hv
    simp [ordered, (fields hv).1, ha, hb]
    omega

private theorem check_iff {x w : Bits} {i : Inst} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : check x w = true ↔ Accept i c := by
  obtain ⟨⟨s, js, k⟩, ds⟩ := i
  obtain ⟨rs, total, ws⟩ := c
  obtain ⟨h₁, hd⟩ := decode_pair_fields hx
  obtain ⟨hs, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hj, hk⟩ := decode_pair_fields h₂
  obtain ⟨hr, h₃⟩ := decode_pair_fields hw
  obtain ⟨ht, hw'⟩ := decode_pair_fields h₃
  have hsetup : decodeNat (firstFrame (firstFrame x)) = s := Option.some.inj hs
  have hv := allRows (Valid s rs) (P := validRaw) (c := delimit (firstFrame (firstFrame x)) ++
    firstFrame w) hr fun u r hu => by rw [validRaw_iff hr hu, hsetup]
  simp only [check, Accept, Bool.and_eq_true, hv, hsetup, sumTest_iff hw',
    show decodeNat [] = 0 from rfl, (Option.some.inj ht : decodeNat (firstFrame (afterFrame w)) =
      total), (Option.some.inj hk : decodeNat (afterFrame (afterFrame (firstFrame x))) = k),
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
  refine and_congr_right fun _ => and_congr (mapRows job hr hj ?_)
    (and_congr (mapRows date hr hd ?_) (and_congr_right fun _ =>
      and_congr (mapRows charge hr hw' ?_) Iff.rfl))
  · rintro u v r ⟨p, a⟩ hu hv
    obtain ⟨hp, ha⟩ := decode_pair_fields hv
    obtain ⟨-, -, -, hpr, har, -⟩ := fields hu
    simp only [sameJob, Bool.and_eq_true, decide_eq_true_eq, hpr, har,
      (Option.some.inj hp : decodeNat (firstFrame v) = p),
      (Option.some.inj ha : decodeNat (afterFrame v) = a), Prod.ext_iff]
  · intro u v r d hu hv
    rw [sameDate, decide_eq_true_eq, (fields hu).2.2.1, (Option.some.inj hv : decodeNat v = d)]
  · intro u v r a hu hv
    obtain ⟨-, hb, hd', -, ha, -⟩ := fields hu
    rw [sameCharge, decide_eq_true_eq, hb, hd', (Option.some.inj hv : decodeNat v = a)]
    simp only [decide_eq_true_eq, apply_ite decodeNat, ha, show decodeNat [] = 0 from rfl, charge]

/-! ### Polynomial time on arbitrary bit strings -/

private theorem polyData : IsPolyTime dataBits :=
  ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyValid : IsPolyTime fun z => validRaw (firstFrame z) (afterFrame z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := a.comp f
  have hpart : IsPolyTime fun z => samePart (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) := by
    exact polyNatEq
      (polyIte (polyNatEq (u.comp f) f) ((u.comp polyData).comp f) (polyConst [])) (a.comp a)
  have hord : IsPolyTime fun z => ordered (firstFrame z) (afterFrame z) :=
    combine Bool.or (polyNotB (polyNatLt (f.comp f) u))
      (polyNotB (polyNatLt u ((f.comp a).comp f)))
  have ht : IsPolyTime terms := ((a.comp a).comp a).comp a
  exact combine Bool.and (polyAll2 hpart u (f.comp a) (a.comp ht))
    (combine Bool.and (polySumTest (polyPack u (polyPack (f.comp f) (a.comp ht)))
      ((a.comp a).comp f)) (polyAllF hord a (f.comp a)))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun z => check (x z) (w z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := a.comp f
  have v := a.comp a
  have hdate : IsPolyTime due := v.comp f
  have hj : IsPolyTime fun z => sameJob (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) :=
    combine Bool.and (polyNatEq ((u.comp polyData).comp f) (v.comp f))
      (polyNatEq ((u.comp polyData).comp a) (v.comp a))
  have hd : IsPolyTime fun z => sameDate (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) := polyNatEq (u.comp hdate) v
  have hc : IsPolyTime fun z => sameCharge (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) := by
    exact polyNatEq
      (polyIte (polyNatLt (u.comp hdate) (u.comp u)) ((u.comp polyData).comp a) (polyConst [])) v
  have s := (hx.comp f).comp f
  have js := (hx.comp f).comp a
  have rs := hw.comp f
  have z := hw.comp a
  have empty := polyConst []
  exact combine Bool.and (polyNatLt empty s)
    (combine Bool.and (polyAll2 hj empty rs (js.comp f))
      (combine Bool.and (polyAll2 hd empty rs (hx.comp a))
        (combine Bool.and (polyAllF polyValid (polyPack s rs) rs)
          (combine Bool.and (polyAll2 hc empty rs (z.comp a))
            (combine Bool.and (polySumTest (z.comp a) (z.comp f))
              (polyNotB (polyNatLt (js.comp a) (z.comp f))))))))

private theorem polyVerify : IsPolyTime verify := by
  have n := polyDecodable_nat
  have pair := polyDecodable_prod n n
  have hi : PolyDecodable Inst := polyDecodable_prod
    (polyDecodable_prod n (polyDecodable_prod (polyDecodable_list pair) n)) (polyDecodable_list n)
  have hr : PolyDecodable Row := polyDecodable_prod n (polyDecodable_prod n
    (polyDecodable_prod n (polyDecodable_prod pair (polyDecodable_list n))))
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list hr)
    (polyDecodable_prod n (polyDecodable_list n))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (hi _ x)
    (combine Bool.and (hc _ w) (polyCheck x w))) ?_
  rintro ⟨a, b⟩
  simp only [Function.comp_apply, show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Bit length of the certificate -/

private theorem numeral_bound {p : Bits} {n : ℕ} (h : bitDecode p = some n) :
    n.size ≤ p.length + 1 := by
  rw [← (Option.some.inj h : decodeNat p = n), ← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem input_bounds {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) :
    numJobs i.1 ≤ x.length ∧ i.1.1.size ≤ x.length + 1 ∧ i.1.2.2.size ≤ x.length + 1 ∧
    ∀ j : Job i, (proc i.1 j).size ≤ x.length + 1 ∧ (weight i.1 j).size ≤ x.length + 1 ∧
      (dueDate i j).size ≤ x.length + 1 := by
  obtain ⟨⟨s, js, k⟩, ds⟩ := i
  obtain ⟨h₁, hd⟩ := decode_pair_fields hx
  obtain ⟨hs, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hj, hk⟩ := decode_pair_fields h₂
  have hlen := length_frames x
  have hlen' := length_frames (firstFrame x)
  have hlen'' := length_frames (afterFrame (firstFrame x))
  have hn := decoded_list_length_le hj
  have hsb := numeral_bound hs
  have hkb := numeral_bound hk
  dsimp only [numJobs]
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro j
  have hpw := sum_le_of_decode (fun a : ℕ × ℕ => max a.1.size a.2.size) (by
    rintro p ⟨a, b⟩ h
    obtain ⟨u, v, rfl, ha, hb⟩ := decoded_pair_parts h
    have := numeral_bound ha
    have := numeral_bound hb
    simp only [List.length_append, length_delimit]
    omega) hj
  have hm := (List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem js j))).trans hpw
  have hd' := sum_le_of_decode (fun a : ℕ => a.size - 1)
    (fun p a h => Nat.sub_le_iff_le_add.mpr (numeral_bound h)) hd
  have hjd : j.val < ds.length := hw.2.symm ▸ j.isLt
  have hdm := (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hjd))).trans hd'
  simp only [proc, weight, dueDate, List.getD_eq_getElem _ _ hjd]
  omega

private theorem horizon_size {i : Inst} {n : ℕ} (hn : numJobs i.1 ≤ n)
    (hs : i.1.1.size ≤ n + 1) (hp : ∀ j, (proc i.1 j).size ≤ n + 1) :
    (horizon i).size ≤ 2 * n + 2 := by
  have hsum : ∑ j, proc i.1 j ≤ numJobs i.1 * 2 ^ (n + 1) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (Nat.size_le.mp (hp j)).le)
  have hprod : numJobs i.1 * 2 ^ (n + 1) < 2 ^ n * 2 ^ (n + 1) :=
    Nat.mul_lt_mul_of_pos_right (hn.trans_lt Nat.lt_two_pow_self) (by positivity)
  apply Nat.size_le.mpr
  rw [show 2 * n + 2 = n + (n + 1) + 1 by omega, pow_succ, pow_add]
  unfold horizon
  have := Nat.mul_le_mul_left (numJobs i.1) (Nat.size_le.mp hs).le
  omega

private theorem pair_length {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : (bitEncode (a, b)).length =
      2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem table_length (rs : List Row) (m : ℕ) (h : ∀ r ∈ rs, (bitEncode r).length ≤ m) :
    (bitEncode rs).length ≤ rs.length * (2 * m + 1) := by
  induction rs with
  | nil => simp only [List.length_nil, Nat.zero_mul]; exact le_rfl
  | cons r rs ih =>
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul rs.length]
    have := ih fun t ht => h t (List.mem_cons_of_mem r ht)
    have := h r List.mem_cons_self
    omega

private theorem short {x : Bits} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    {b : Job i → ℕ} (hk : cost i b id ≤ i.1.2.2)
    (hc : ∀ j, completion i.1 b id j ≤ horizon i) :
    (bitEncode (certificate i b)).length ≤ 100 * (x.length + 1) ^ 3 := by
  obtain ⟨hn, hs, hK, h⟩ := input_bounds hx hw
  let n := x.length
  let m := n * (2 * (n + 1) + 1)
  let rs := List.ofFn (row i b)
  have hh := horizon_size hn hs (fun j => (h j).1)
  have hrows : (bitEncode rs).length ≤ n * (2 * (m + 16 * n + 22) + 1) := by
    refine (table_length rs (m + 16 * n + 22) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [rs] using hn))
    rw [List.forall_mem_ofFn_iff]
    intro j
    have hstart : b j ≤ completion i.1 b id j := by
      unfold completion batchCompletion
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have h₁ := (Nat.size_le_size hstart).trans ((Nat.size_le_size (hc j)).trans hh)
    have h₂ := (Nat.size_le_size (hc j)).trans hh
    have h₃ : (bitEncode (List.ofFn fun k => if b k = b j then proc i.1 k else 0)).length ≤ m := by
      refine (list_nat_encode_length_le _ (n + 1) ?_).trans
        (Nat.mul_le_mul_right _ (by simpa using hn))
      rw [List.forall_mem_ofFn_iff]
      intro k
      split
      · exact (h k).1
      · simp
    obtain ⟨hp, hv, hd⟩ := h j
    simp only [row, pair_length, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    unfold proc at hp
    unfold weight at hv
    unfold n
    omega
  have hws : (bitEncode (rs.map charge)).length ≤ m := by
    refine (list_nat_encode_length_le _ (n + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [rs] using hn))
    rw [List.map_ofFn, List.forall_mem_ofFn_iff]
    intro j
    simp only [Function.comp_apply, charge]
    split
    · exact (h j).2.1
    · simp
  have ht := (Nat.size_le_size hk).trans hK
  change (bitEncode (rs, cost i b id, rs.map charge)).length ≤ _
  rw [pair_length, pair_length, BinaryNatEncoding.length_bitEncode]
  calc
    _ ≤ 2 * (n * (2 * (m + 16 * n + 22) + 1)) + 1 + (2 * (n + 1) + 1 + m) := by omega
    _ ≤ _ := by
      unfold m n
      nlinarith only [Nat.zero_le x.length, Nat.zero_le (x.length ^ 2), Nat.zero_le (x.length ^ 3)]

/-- **SERIAL-BATCHING WEIGHTED NUMBER OF LATE JOBS (`1|s-batch|∑ w_i U_i`) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem serialBatchingWeightedLateJobs_mem_NP :
    serialBatchingWeightedLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [serialBatchingWeightedLateJobsDec, hx, verify]
  | some i =>
    simp only [serialBatchingWeightedLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨b, hs, hk, hc⟩ := bounded_schedule hw hf
      refine ⟨bitEncode (certificate i b), ?_, ?_⟩
      · simpa using short hx hw hk hc
      · have hd := bitDecode_bitEncode (certificate i b)
        simp [verify, hx, hd, (check_iff hx hd).mpr (complete hw hs hk)]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound ((check_iff hx hw).mp (by simpa [verify, hx, hw] using hv))

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs
