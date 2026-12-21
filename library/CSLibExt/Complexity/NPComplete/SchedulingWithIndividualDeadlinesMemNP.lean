/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlinesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SCHEDULING WITH INDIVIDUAL DEADLINES belongs to NP

A certificate for an instance `(m, P, D)` with `n` tasks is a pair `(S, L)` of lists of natural
numbers: `S` lists the start times `σ(0), …, σ(n - 1)`, and, when `m < n`, `L` has `m` entries,
whose values are not read. The check `check i (S, L)` asks that the instance is well formed and
that

* `S` has `n` entries and `σ(t) < d(t)` for every task `t`;
* `σ(t) < σ(t')` for every listed pair `(t, t')`;
* when `m < n`, `L` has `m` entries and no value occurs more than `|L|` times in `S`.

A unit task runs at its start time only, so the last condition says that at most `m` tasks run at
any time; when `n ≤ m` this holds for every schedule. The strict order is read on the listed
pairs: no pair `(t, t)`, and a pair `(t, t'')` for all listed pairs `(t, t')` and `(t', t'')`.
Task numbers and times are only compared, never enumerated.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  feasible schedule, and the certificate of a feasible schedule of a well-formed instance passes;
  on an encoding `x` it has at most `7 |x| + 1` bits (`length_certificateOf_le`).
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`, applied to the start times written
  in canonical binary (`polyCheckRaw`); `checkRaw_eq` relates it to `check`.
* `schedulingWithIndividualDeadlines_mem_NP`: SCHEDULING WITH INDIVIDUAL DEADLINES belongs to NP.

## Credits

The first section holds the declarations copied or adapted from other modules, each with its
source; they come from `ConjunctiveBooleanQueryMemNP.lean` and `KAnonymityMemNP.lean`. The layout
of the rest, a check on decoded instances read on raw bit strings through `checkRaw_eq` and
`polyCheckRaw`, and the final proof, follows `ConjunctiveBooleanQueryMemNP.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlines

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

-- The declarations below stay private: a membership proof of PRECEDENCE CONSTRAINED SCHEDULING,
-- which has the same strict order, precedences and processor bound, needs the same glue.

/-! ### Declarations copied or adapted from other modules

Each declaration of this section copies or adapts a private declaration of another module, named
in its comment. -/

-- Copy of the private `natStep` of `KAnonymityMemNP.lean`.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

-- Copy of the private `natFinish` of `KAnonymityMemNP.lean`.
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- Copy of the private `scan_nat_aux` of `KAnonymityMemNP.lean`.
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

-- Copy of the private `scan_nat` of `KAnonymityMemNP.lean`.
private theorem scan_nat (p : List Bool) :
    scan natStep natFinish none p = FramedCNF.normalizeNat p := by
  rw [scan_nat_aux, FramedCNF.normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- The frames of a list of natural numbers, each written in canonical binary. Adapted from the
-- private `canonRows` of `KAnonymityMemNP.lean`, which does this on two levels of frames.
private def canonRaw : List Bool → List Bool := frameMap natStep natFinish none

-- On the canonical encoding of a list of natural numbers, the multiplicity check counts the
-- entries equal to each entry. Adapted from the private `countCheck_frames` of
-- `KAnonymityMemNP.lean`.
private theorem countCheck_encode (S : List ℕ) (u : List Bool) :
    FrameCount.countCheck false (bitEncode S) u =
      S.all fun s => !decide (u.length ≤ S.count s) := by
  have hinj : Function.Injective encodeNat := encodingNatBool.encode_injective
  change FrameCount.countCheck false ((S.map encodeNat).map delimit).flatten u = _
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  congr 1

-- The two numbers of a decoded pair of natural numbers, read on its encoding. Adapted from the
-- private `decodeNat_eq_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem decodeNat_fields {b : List Bool} {p : ℕ × ℕ} (hb : bitDecode b = some p) :
    decodeNat (firstFrame b) = p.1 ∧ decodeNat (afterFrame b) = p.2 := by
  obtain ⟨t, t'⟩ := p
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
  exact ⟨Option.some.inj h₁, Option.some.inj h₂⟩

-- For pairs `p = (a, b)` and `q = (c, d)` of natural numbers, a pair `r = (a, d)`, read on
-- `delimit (delimit p ++ q) ++ r`. Adapted from the private `pairEqRaw` of
-- `ConjunctiveBooleanQueryMemNP.lean`, which compares `r` with one pair.
private def closesRaw (c r : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame (firstFrame c))) &&
    decide (decodeNat (afterFrame r) = decodeNat (afterFrame (afterFrame c)))

-- The verifier for instances of type `α` and certificates of type `β` with the raw check `raw`:
-- both decode, and the raw check passes. Adapted from the private `verify` of
-- `ConjunctiveBooleanQueryMemNP.lean`.
private def verify (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (raw : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && raw q.1 q.2

-- Adapted from the private `verify_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {raw : List Bool → List Bool → Bool} {x w : List Bool} {a : α} {b : β}
    (hx : bitDecode x = some a) (hw : bitDecode w = some b) : verify α β raw (x, w) = raw x w := by
  simp [verify, hx, hw]

-- The verifier is polynomial-time when decoding is polynomial-time to test and the raw check is
-- polynomial-time on polynomial-time arguments. Adapted from the private `polyVerify` of
-- `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (hα : PolyDecodable α) (hβ : PolyDecodable β) {raw : List Bool → List Bool → Bool}
    (hraw : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => raw (X s) (W s)) :
    IsPolyTime (verify α β raw) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hraw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The check on decoded instances -/

/-- The certificate: the start times `σ(0), …, σ(n - 1)`, and a list whose length bounds the
number of tasks that start at the same time. -/
private abbrev Certificate := List ℕ × List ℕ

/-- The check of a certificate `(S, L)` against a decoded instance `(m, P, D)`. -/
private def check (i : SchedulingWithIndividualDeadlinesInstance) (c : Certificate) : Bool :=
  decide (0 < i.1) &&
    i.2.1.all (fun p => decide (p.1 < i.2.2.length) && decide (p.2 < i.2.2.length)) &&
    i.2.1.all (fun p => !decide (p.1 = p.2)) &&
    i.2.1.all (fun p => i.2.1.all fun q =>
      !decide (p.2 = q.1) || i.2.1.any fun r => decide (r.1 = p.1) && decide (r.2 = q.2)) &&
    i.2.2.all (fun d => decide (0 < d)) &&
    (decide (c.1.length = i.2.2.length) && (c.1.zip i.2.2).all fun p => decide (p.1 < p.2)) &&
    i.2.1.all (fun p => decide (c.1.getD p.1 0 < c.1.getD p.2 0)) &&
    (!decide (i.1 < i.2.2.length) ||
      (decide (c.2.length = i.1) && c.1.all fun s => !decide (c.2.length + 1 ≤ c.1.count s)))

-- The number of tasks that start at time `u` is the number of entries `u` among the start times.
private theorem card_running (i : SchedulingWithIndividualDeadlinesInstance) (σ : Task i → ℕ)
    (u : ℕ) : (running i σ u).card = (List.ofFn σ).count u := by
  rw [List.count_ofFn]
  congr 1
  ext t
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible schedule. -/
private theorem check_sound {i : SchedulingWithIndividualDeadlinesInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ SchedulingWithIndividualDeadlinesFeasible i := by
  obtain ⟨m, P, D⟩ := i
  obtain ⟨S, L⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hm, hrange⟩, hirr⟩, htrans⟩, hpos⟩, hlen, hdue⟩, hprec⟩, hcap⟩ := h
  have hso : IsStrictOrder (Task (m, P, D)) (Prec (m, P, D)) :=
    { irrefl := fun t ht => hirr _ ht rfl
      trans := fun a b c hab hbc => by
        rcases htrans _ hab _ hbc with h | ⟨r, hr, h₁, h₂⟩
        · exact absurd rfl h
        · have hr' : r = ((a : ℕ), (c : ℕ)) := Prod.ext h₁ h₂
          subst hr'
          exact hr }
  have hofFn : List.ofFn (fun t : Task (m, P, D) => S.getD t 0) = S := by
    apply List.ext_getElem (by simp [hlen])
    intro k h₁ h₂
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ h₂
  refine ⟨⟨hm, hrange, hso, hpos⟩, fun t => S.getD t 0, fun u => ?_, fun t t' htt => ?_,
    fun t => ?_⟩
  · rcases hcap with hmn | ⟨hL, hcnt⟩
    · exact (Finset.card_le_univ _).trans (by simpa using hmn)
    · rw [card_running, hofFn]
      by_cases hu : u ∈ S
      · have := hcnt u hu
        omega
      · rw [List.count_eq_zero_of_not_mem hu]
        exact Nat.zero_le _
  · exact hprec _ htt
  · have ht : (t : ℕ) < S.length := by rw [hlen]; exact t.2
    have hmem : (S[(t : ℕ)], D[(t : ℕ)]) ∈ S.zip D := by
      rw [List.mem_iff_getElem]
      exact ⟨t, by simp [ht, t.2], by simp⟩
    have := hdue _ hmem
    simp only [deadline, List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ t.2]
    omega

/-- The certificate of a schedule `σ`: its start times, and `min m n` zeros. -/
private def certificateOf (i : SchedulingWithIndividualDeadlinesInstance) (σ : Task i → ℕ) :
    Certificate :=
  (List.ofFn σ, List.replicate (min i.1 i.2.2.length) 0)

/-- **Completeness.** The certificate of a feasible schedule of a well-formed instance passes. -/
private theorem check_complete {i : SchedulingWithIndividualDeadlinesInstance} (hw : WellFormed i)
    {σ : Task i → ℕ} (hcap : ∀ u, (running i σ u).card ≤ i.1)
    (hprec : ∀ t t', Prec i t t' → σ t + 1 ≤ σ t') (hdue : ∀ t, σ t + 1 ≤ deadline i t) :
    check i (certificateOf i σ) = true := by
  rw [certificateOf]
  obtain ⟨m, P, D⟩ := i
  obtain ⟨hm, hrange, hso, hpos⟩ := hw
  have hprec' : ∀ p ∈ P, ∀ (h₁ : p.1 < D.length) (h₂ : p.2 < D.length),
      σ ⟨p.1, h₁⟩ + 1 ≤ σ ⟨p.2, h₂⟩ := fun p hp h₁ h₂ =>
    hprec ⟨p.1, h₁⟩ ⟨p.2, h₂⟩ (by simpa [Prec] using hp)
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true,
    List.length_ofFn, List.length_replicate]
  refine ⟨⟨⟨⟨⟨⟨⟨hm, hrange⟩, fun p hp he => ?_⟩, fun p hp q hq => ?_⟩, hpos⟩, trivial,
    fun p hp => ?_⟩, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨a, b⟩ := p
    obtain ⟨h₁, -⟩ := hrange _ hp
    simp only at he h₁
    subst he
    exact hso.irrefl ⟨a, h₁⟩ hp
  · by_cases hpq : p.2 = q.1
    · obtain ⟨hp₁, hp₂⟩ := hrange p hp
      obtain ⟨hq₁, hq₂⟩ := hrange q hq
      have hab : Prec (m, P, D) ⟨p.1, hp₁⟩ ⟨p.2, hp₂⟩ := by simpa [Prec] using hp
      have hbc : Prec (m, P, D) ⟨p.2, hp₂⟩ ⟨q.2, hq₂⟩ := by simpa [Prec, hpq] using hq
      exact Or.inr ⟨(p.1, q.2), by simpa [Prec] using hso.trans _ _ _ hab hbc, rfl, rfl⟩
    · exact Or.inl hpq
  · rw [List.mem_iff_getElem] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    have hkD : k < D.length := by simpa using hk
    have := hdue ⟨k, hkD⟩
    simp only [deadline, List.getD_eq_getElem _ _ hkD] at this
    simp only [List.getElem_zip, List.getElem_ofFn]
    omega
  · obtain ⟨h₁, h₂⟩ := hrange p hp
    have := hprec' p hp h₁ h₂
    rw [List.getD_eq_getElem _ _ (by simpa using h₁), List.getD_eq_getElem _ _ (by simpa using h₂)]
    simp only [List.getElem_ofFn]
    omega
  · by_cases hmn : m < D.length
    · refine Or.inr ⟨Nat.min_eq_left hmn.le, fun s _ => ?_⟩
      have := hcap s
      rw [card_running] at this
      rw [Nat.min_eq_left hmn.le]
      omega
    · exact Or.inl hmn

/-! ### The check on raw bit strings -/

/-- A listed pair `p` names two tasks, read on `delimit D ++ p` with `D` the deadlines. -/
private def pairOkRaw (D p : List Bool) : Bool :=
  frameLt (firstFrame p) D && frameLt (afterFrame p) D

/-- A listed pair `p` is not of the form `(t, t)`. -/
private def irreflRaw (_ p : List Bool) : Bool :=
  !decide (decodeNat (firstFrame p) = decodeNat (afterFrame p))

/-- For listed pairs `p = (t, t')` and `q`: if `q = (t', t'')`, then `(t, t'')` is listed. Read on
`delimit (delimit p ++ P) ++ q` with `P` the listed pairs. -/
private def transStepRaw (c q : List Bool) : Bool :=
  !decide (decodeNat (afterFrame (firstFrame c)) = decodeNat (firstFrame q)) ||
    anyF closesRaw (delimit (firstFrame c) ++ q) (afterFrame c)

/-- For a listed pair `p`, the transitivity step with every listed pair, read on
`delimit P ++ p` with `P` the listed pairs. -/
private def transRaw (P p : List Bool) : Bool :=
  allF transStepRaw (delimit p ++ P) P

/-- A positive deadline `e`. -/
private def posRaw (_ e : List Bool) : Bool := !e.isEmpty

/-- A start time `s` before the deadline `e`. -/
private def dueRaw (_ s e : List Bool) : Bool := decide (decodeNat s < decodeNat e)

/-- For a listed pair `p = (t, t')`, `σ(t) < σ(t')`, read on `delimit S ++ p` with `S` the start
times. -/
private def precRaw (S p : List Bool) : Bool :=
  decide (decodeNat (frameAt (firstFrame p) S) < decodeNat (frameAt (afterFrame p) S))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  !(firstFrame x).isEmpty &&
    allF pairOkRaw (afterFrame (afterFrame x)) (firstFrame (afterFrame x)) &&
    allF irreflRaw [] (firstFrame (afterFrame x)) &&
    allF transRaw (firstFrame (afterFrame x)) (firstFrame (afterFrame x)) &&
    allF posRaw [] (afterFrame (afterFrame x)) &&
    all2 dueRaw [] (firstFrame w) (afterFrame (afterFrame x)) &&
    allF precRaw (firstFrame w) (firstFrame (afterFrame x)) &&
    (!frameLt (firstFrame x) (afterFrame (afterFrame x)) ||
      (frameCountEq (firstFrame x) (afterFrame w) &&
        FrameCount.countCheck false (canonRaw (firstFrame w))
          (delimit [] ++ frameMarks (afterFrame w))))

/-! ### The raw check reads the decoded instance -/

private theorem not_isEmpty_eq (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
  cases p with
  | nil => rfl
  | cons b p =>
    have h : decodeNat (b :: p) ≠ 0 := fun h => by simpa using (decodeNat_eq_zero_iff _).mp h
    simp [Nat.pos_of_ne_zero h]

private theorem pairOkRaw_eq {D b : List Bool} {l : List ℕ} {p : ℕ × ℕ}
    (hD : bitDecode D = some l) (hb : bitDecode b = some p) :
    pairOkRaw D b = (decide (p.1 < l.length) && decide (p.2 < l.length)) := by
  obtain ⟨e₁, e₂⟩ := decodeNat_fields hb
  simp only [pairOkRaw, frameLt_decode hD, e₁, e₂]

private theorem irreflRaw_eq (c : List Bool) {b : List Bool} {p : ℕ × ℕ}
    (hb : bitDecode b = some p) : irreflRaw c b = !decide (p.1 = p.2) := by
  obtain ⟨e₁, e₂⟩ := decodeNat_fields hb
  simp only [irreflRaw, e₁, e₂]

private theorem transRaw_eq {Pw b : List Bool} {P : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (hP : bitDecode Pw = some P) (hb : bitDecode b = some p) :
    transRaw Pw b = P.all fun q =>
      !decide (p.2 = q.1) || P.any fun r => decide (r.1 = p.1) && decide (r.2 = q.2) := by
  obtain ⟨e₁, e₂⟩ := decodeNat_fields hb
  rw [transRaw]
  refine allF_decode hP fun b' q hb' => ?_
  obtain ⟨e₁', -⟩ := decodeNat_fields hb'
  simp only [transStepRaw, firstFrame_delimit, afterFrame_delimit, e₂, e₁']
  congr 1
  refine anyF_decode hP fun b'' r hb'' => ?_
  obtain ⟨e₁'', e₂''⟩ := decodeNat_fields hb''
  obtain ⟨-, e₂'⟩ := decodeNat_fields hb'
  simp only [closesRaw, firstFrame_delimit, afterFrame_delimit, e₁, e₂', e₁'', e₂'']

private theorem posRaw_eq (c : List Bool) {e : List Bool} {d : ℕ}
    (he : bitDecode (α := ℕ) e = some d) : posRaw c e = decide (0 < d) := by
  rw [posRaw, not_isEmpty_eq, Option.some.inj he]

-- The start time at a binary index, on a decoded list of start times.
private theorem decodeNat_frameAt {Sw : List Bool} {S : List ℕ} (h : bitDecode Sw = some S)
    (j : List Bool) : decodeNat (frameAt j Sw) = S.getD (decodeNat j) 0 := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [frameAt, hb]
  rw [show (0 : ℕ) = decodeNat [] from rfl, List.getD_map]

private theorem precRaw_eq {Sw b : List Bool} {S : List ℕ} {p : ℕ × ℕ}
    (hS : bitDecode Sw = some S) (hb : bitDecode b = some p) :
    precRaw Sw b = decide (S.getD p.1 0 < S.getD p.2 0) := by
  obtain ⟨e₁, e₂⟩ := decodeNat_fields hb
  simp only [precRaw, decodeNat_frameAt hS, e₁, e₂]

-- Writing every frame of a decoded list of natural numbers in canonical binary gives the
-- canonical encoding of the list.
private theorem canonRaw_eq {Sw : List Bool} {S : List ℕ} (h : bitDecode Sw = some S) :
    canonRaw Sw = bitEncode S := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [canonRaw, blocks_decode_sound hb, frameMap_frames, encode_decoded_nat_blocks]
  simp only [scan_nat]

-- The bound of the multiplicity check has one bit more than the decoded list has entries.
private theorem length_bound {Lw : List Bool} {L : List ℕ} (h : bitDecode Lw = some L) :
    (delimit [] ++ frameMarks Lw).length = L.length + 1 := by
  rw [decode_list_nat] at h
  obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hc, frameMarks_frames]
  simp [delimit]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : SchedulingWithIndividualDeadlinesInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨m, P, D⟩ := i
  obtain ⟨S, L⟩ := c
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hP, hD⟩ := decode_pair_fields hx₁
  obtain ⟨hS, hL⟩ := decode_pair_fields hw
  have em : decodeNat (firstFrame x) = m := Option.some.inj hM
  simp only [checkRaw, check]
  rw [not_isEmpty_eq, em, allF_decode hP fun b p hb => pairOkRaw_eq hD hb,
    allF_decode hP fun b p hb => irreflRaw_eq [] hb, allF_decode hP fun b p hb => transRaw_eq hP hb,
    allF_decode hD fun e d he => posRaw_eq [] he,
    all2_decode hS hD fun s e a d hs he => by
      rw [dueRaw, Option.some.inj hs, Option.some.inj he],
    allF_decode hP fun b p hb => precRaw_eq hS hb, frameLt_decode hD, em,
    frameCountEq_decode hL, em, canonRaw_eq hS, countCheck_encode, length_bound hL]

/-! ### The raw check is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hnil : IsPolyTime fun _ : List Bool => ([] : List Bool) := polyConst []
  have hPairOk : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt (hA.comp hF) hF) (polyFrameLt (hA.comp hA) hF)
  have hIrr : IsPolyTime fun s => irreflRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))
  have hCloses : IsPolyTime fun s => closesRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) ((hF.comp hF).comp hF))
      (polyNatEq (hA.comp hA) ((hF.comp hA).comp hA))
  have hStep : IsPolyTime fun s => transStepRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ((hF.comp hF).comp hA) (hA.comp hF)))
      (polyAnyF hCloses (polyPack (hF.comp hF) hA) (hF.comp hA))
  have hTrans : IsPolyTime fun s => transRaw (firstFrame s) (afterFrame s) :=
    polyAllF hStep (polyPack hA hF) hF
  have hPos : IsPolyTime fun s => posRaw (firstFrame s) (afterFrame s) :=
    polyNotB (hA.comp polyIsEmpty)
  have hDue : IsPolyTime fun s => dueRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hPrec : IsPolyTime fun s => precRaw (firstFrame s) (afterFrame s) :=
    polyNatLt (polyFrameAt (hA.comp hF) hF) (polyFrameAt (hA.comp hA) hF)
  have hM := hX.comp hF
  have hP := (hX.comp hA).comp hF
  have hD := (hX.comp hA).comp hA
  have hS := hW.comp hF
  have hL := hW.comp hA
  have hcount : IsPolyTime fun s => FrameCount.countCheck false (canonRaw (firstFrame (W s)))
      (delimit [] ++ frameMarks (afterFrame (W s))) :=
    (polyPair (hS.comp (polyFrameMap natStep natFinish none))
      (polyPack hnil (hL.comp (polyScan marksStep (fun _ => []) false)))).comp
      (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyNotB (hM.comp polyIsEmpty))
      (polyAllF hPairOk hD hP)) (polyAllF hIrr hnil hP)) (polyAllF hTrans hP hP))
      (polyAllF hPos hnil hD)) (polyAll2 hDue hnil hS hD)) (polyAllF hPrec hS hP))
    (combine Bool.or (polyNotB (polyFrameLt hM hD))
      (combine Bool.and (polyFrameCountEq hM hL) hcount))

/-! ### The certificate is short -/

-- Entrywise smaller natural numbers have a shorter encoding.
private theorem length_encode_le_of_forall₂ {a b : List ℕ} (h : List.Forall₂ (· ≤ ·) a b) :
    (bitEncode a).length ≤ (bitEncode b).length := by
  induction h with
  | nil => exact le_rfl
  | @cons x y a b hxy _ ih =>
    change (delimit (bitEncode x) ++ bitEncode a).length ≤
      (delimit (bitEncode y) ++ bitEncode b).length
    have := Nat.size_le_size hxy
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega

/-- **The certificate is short.** The certificate of a schedule that meets every deadline of an
instance decoded from `x` has at most `7 |x| + 1` bits. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : SchedulingWithIndividualDeadlinesInstance} (hx : bitDecode x = some i) {σ : Task i → ℕ}
    (hdue : ∀ t, σ t + 1 ≤ deadline i t) :
    (bitEncode (certificateOf i σ)).length ≤ 7 * x.length + 1 := by
  obtain ⟨m, P, D⟩ := i
  obtain ⟨Mw, r₁, rfl, -, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Pw, Dw, rfl, -, hDw⟩ := decoded_pair_parts hr₁
  have hDl : (bitEncode D).length ≤ 3 * Dw.length := decoded_list_nat_encode_length_le hDw
  have hn : D.length ≤ Dw.length := decoded_list_length_le hDw
  have hS : (bitEncode (List.ofFn σ)).length ≤ (bitEncode D).length := by
    apply length_encode_le_of_forall₂
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun k h₁ h₂ => ?_⟩
    have := hdue ⟨k, h₂⟩
    simp only [deadline, List.getD_eq_getElem _ _ h₂] at this
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    omega
  have hL : (bitEncode (List.replicate (min m D.length) (0 : ℕ))).length ≤ min m D.length := by
    simpa using list_nat_encode_length_le (List.replicate (min m D.length) 0) 0
      fun a ha => by simp [List.eq_of_mem_replicate ha]
  change (delimit (bitEncode (List.ofFn σ)) ++
    bitEncode (List.replicate (min m D.length) 0)).length ≤ _
  simp only [List.length_append, length_delimit]
  have := Nat.min_le_right m D.length
  omega

/-- **SCHEDULING WITH INDIVIDUAL DEADLINES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem schedulingWithIndividualDeadlines_mem_NP :
    schedulingWithIndividualDeadlinesDec ∈ Cslib.Complexity.NP := by
  have hinst : PolyDecodable SchedulingWithIndividualDeadlinesInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_list polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_list polyDecodable_nat)
  refine ⟨Polynomial.C 7 * Polynomial.X + 1,
    verify SchedulingWithIndividualDeadlinesInstance Certificate checkRaw,
    polyVerify hinst hcert polyCheckRaw, fun x => ?_⟩
  cases hx : bitDecode (α := SchedulingWithIndividualDeadlinesInstance) x with
  | none => simp [schedulingWithIndividualDeadlinesDec, hx, verify]
  | some i =>
    simp only [schedulingWithIndividualDeadlinesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hcap, hprec, hdue⟩
      refine ⟨bitEncode (certificateOf i σ), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hdue
      · rw [verify_of_decode hx (bitDecode_bitEncode _), checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hcap hprec hdue
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_of_decode hx hw, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlines
