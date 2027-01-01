/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat

/-!
# Three-machine robot flow shop with release dates and total completion time belongs to NP

The certificate lists the start times, the two transport end times, and the sum of completion
times from each job onward in input order. The sums certify the objective and distinguish jobs
when checking pairs of rows. On a well-formed yes-instance each of these numbers is at most
the encoded bound. The verifier checks the rows and the transport intervals using binary
arithmetic on the framed fields.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletion

open RobotFlowShopThreeMachinesWeightedTardiness
  (RobotFlowShopThreeMachinesWeightedTardinessInstance Job IsRobotSchedule)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)
open IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)

private abbrev Instance := RobotFlowShopThreeMachinesWeightedTardinessInstance
-- Each of the first two triples gives an operation start, a transport start and a transport end.
private abbrev Times := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ
private abbrev Row := ℕ × Times

private def zeroRow : Row := (0, (0, 0, 0), (0, 0, 0), 0)

/-- A transport occupies no time units if its end equals its start. -/
private def separate (a b c d : ℕ) : Bool :=
  !(decide (max a c < b) && decide (max a c < d))

private theorem separate_iff (a b c d : ℕ) :
    separate a b c d = true ↔ Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico]
  simp only [separate, ← Bool.decide_and, ← decide_not, decide_eq_true_eq, not_and_or, not_lt,
    min_le_iff]

private def jobOK (j : ℕ × ℕ × ℕ × ℕ) (r : Row) : Bool :=
  let (_, (a, b, B), (c, e, E), f) := r
  decide (j.2.2.2 = 1) && !decide (a < j.2.2.1) &&
    decide (a < b) && decide (b + j.1 = B) && !decide (c < B) &&
    decide (c < e) && decide (e + j.2.1 = E) && !decide (f < E)

private def legsApart (l k : ℕ × ℕ × ℕ) : Bool :=
  !decide (l.1 = k.1) && separate l.2.1 l.2.2 k.2.1 k.2.2

private def compatible (r s : Row) : Bool :=
  separate r.2.1.2.1 r.2.1.2.2 s.2.2.1.2.1 s.2.2.1.2.2 &&
    (decide (r.1 = s.1) ||
      (legsApart r.2.1 s.2.1 && legsApart r.2.2.1 s.2.2.1 && !decide (r.2.2.2 = s.2.2.2)))

private def adjacent (r s : Row) : Bool :=
  decide (s.1 + r.2.2.2 + 1 = r.1)

/-! ### Raw fields and verification -/

-- The same product decomposition supplies the field projections and the decodability test.
private structure FieldReader (α : Type) [BitstringEncoding α] where
  read : Bits → α
  correct : ∀ {s a}, bitDecode s = some a → read s = a
  decodable : PolyDecodable α

private def natReader : FieldReader ℕ where
  read := decodeNat
  correct := fun h => Option.some.inj h
  decodable := polyDecodable_nat

private def FieldReader.pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (left : FieldReader α) (right : FieldReader β) : FieldReader (α × β) where
  read s := (left.read (firstFrame s), right.read (afterFrame s))
  correct := by
    rintro s ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := decode_pair_fields h
    exact Prod.ext (left.correct ha) (right.correct hb)
  decodable := polyDecodable_prod left.decodable right.decodable

private def legReader := natReader.pair (natReader.pair natReader)
private def jobReader := natReader.pair legReader
private def rowReader : FieldReader Row :=
  natReader.pair (legReader.pair (legReader.pair natReader))

private def scheduleChecks (jobs rows : Bits) : Bool :=
  all2 (fun _ j r => jobOK (jobReader.read j) (rowReader.read r)) [] jobs rows &&
    allF (fun ws r => allF (fun a b => compatible (rowReader.read a) (rowReader.read b)) r ws)
      rows rows

private def costChecks (bound rows : Bits) : Bool :=
  let withSentinel := rows ++ delimit (bitEncode zeroRow)
  all2 (fun _ r s => adjacent (rowReader.read r) (rowReader.read s))
    [] rows (afterFrame withSentinel) &&
    !decide (decodeNat bound < decodeNat (firstFrame (firstFrame rows)))

private theorem polySeparate {a b c d : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime (fun x => separate (decodeNat (a x)) (decodeNat (b x))
      (decodeNat (c x)) (decodeNat (d x))) := by
  simpa only [separate, max_lt_iff, Bool.decide_and] using
    polyNotB (combine Bool.and (combine Bool.and (polyNatLt ha hb) (polyNatLt hc hb))
      (combine Bool.and (polyNatLt ha hd) (polyNatLt hc hd)))

private theorem polyJobOK {J R : Bits → Bits} (hj : IsPolyTime J) (hr : IsPolyTime R) :
    IsPolyTime (fun x => jobOK (jobReader.read (J x)) (rowReader.read (R x))) := by
  have hj' := hj.comp polyAfterFrame
  have hj'' := hj'.comp polyAfterFrame
  have hweight := hj''.comp polyAfterFrame
  have hrelease := hj''.comp polyFirstFrame
  have ht₁ := hj.comp polyFirstFrame
  have ht₂ := hj'.comp polyFirstFrame
  have htail := hr.comp polyAfterFrame
  have hfirst := htail.comp polyFirstFrame
  have hsecond := (htail.comp polyAfterFrame).comp polyFirstFrame
  have hf := (htail.comp polyAfterFrame).comp polyAfterFrame
  have ha := hfirst.comp polyFirstFrame
  have hb := (hfirst.comp polyAfterFrame).comp polyFirstFrame
  have hB := (hfirst.comp polyAfterFrame).comp polyAfterFrame
  have hc := hsecond.comp polyFirstFrame
  have he := (hsecond.comp polyAfterFrame).comp polyFirstFrame
  have hE := (hsecond.comp polyAfterFrame).comp polyAfterFrame
  have hsum₁ := polyNatEq (polyEncodeAdd hb ht₁) hB
  have hsum₂ := polyNatEq (polyEncodeAdd he ht₂) hE
  have h := combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and
                (combine Bool.and (polyNatEq hweight (polyConst (encodeNat 1)))
                  (polyNotB (polyNatLt ha hrelease))) (polyNatLt ha hb)) hsum₁)
            (polyNotB (polyNatLt hc hB))) (polyNatLt hc he)) hsum₂)
      (polyNotB (polyNatLt hf hE))
  convert h using 1
  funext x
  rw [Bool.eq_iff_iff]
  dsimp only [jobOK, jobReader, rowReader, legReader, FieldReader.pair, natReader,
    Function.comp_apply]
  simp only [decode_encodeNat, Bool.and_eq_true, ← decide_not, decide_eq_true_eq]

private theorem polyCompatible {R S : Bits → Bits} (hr : IsPolyTime R) (hs : IsPolyTime S) :
    IsPolyTime (fun x => compatible (rowReader.read (R x)) (rowReader.read (S x))) := by
  have first {F : Bits → Bits} (h : IsPolyTime F) :=
    (h.comp polyAfterFrame).comp polyFirstFrame
  have second {F : Bits → Bits} (h : IsPolyTime F) :=
    ((h.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have finish {F : Bits → Bits} (h : IsPolyTime F) :=
    ((h.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have start {F : Bits → Bits} (h : IsPolyTime F) := h.comp polyFirstFrame
  have move {F : Bits → Bits} (h : IsPolyTime F) :=
    (h.comp polyAfterFrame).comp polyFirstFrame
  have stop {F : Bits → Bits} (h : IsPolyTime F) :=
    (h.comp polyAfterFrame).comp polyAfterFrame
  have ha := polyNotB (polyNatEq (start (first hr)) (start (first hs)))
  have hc := polyNotB (polyNatEq (start (second hr)) (start (second hs)))
  have hf := polyNotB (polyNatEq (finish hr) (finish hs))
  have h₁ := polySeparate (move (first hr)) (stop (first hr)) (move (first hs)) (stop (first hs))
  have h₂ := polySeparate (move (second hr)) (stop (second hr))
    (move (second hs)) (stop (second hs))
  have h₁₂ := polySeparate (move (first hr)) (stop (first hr))
    (move (second hs)) (stop (second hs))
  have legs := combine Bool.and (combine Bool.and ha h₁) (combine Bool.and hc h₂)
  exact combine Bool.and h₁₂
    (combine Bool.or (polyNatEq (start hr) (start hs)) (combine Bool.and legs hf))

private theorem polyAdjacent {R S : Bits → Bits} (hr : IsPolyTime R) (hs : IsPolyTime S) :
    IsPolyTime (fun x => adjacent (rowReader.read (R x)) (rowReader.read (S x))) := by
  have hf := ((hr.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have hadd := polyEncodeAdd (hs.comp polyFirstFrame) hf
  have h := polyNatEq (polyEncodeAdd hadd (polyConst (encodeNat 1))) (hr.comp polyFirstFrame)
  convert h using 1
  funext x
  rw [Bool.eq_iff_iff]
  dsimp only [adjacent, rowReader, FieldReader.pair, natReader, Function.comp_apply]
  simp only [decode_encodeNat, decide_eq_true_eq]

private theorem polyScheduleCost {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime (fun x => scheduleChecks (firstFrame (X x)) (W x) &&
      costChecks (afterFrame (X x)) (W x)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hjob := polyJobOK (hA.comp hF) (hA.comp hA)
  have hpairs : IsPolyTime fun z =>
      allF (fun a b => compatible (rowReader.read a) (rowReader.read b))
      (afterFrame z) (firstFrame z) :=
    polyAllF (P := fun a b => compatible (rowReader.read a) (rowReader.read b))
      (polyCompatible hF hA) hA hF
  have hs := (polyAppend hw (polyConst (delimit (bitEncode zeroRow)))).comp hA
  have hj := polyAll2 (P := fun _ j r => jobOK (jobReader.read j) (rowReader.read r))
    hjob (polyConst []) (hx.comp hF) hw
  have hc := polyAllF (P := fun ws r =>
    allF (fun a b => compatible (rowReader.read a) (rowReader.read b)) r ws)
    hpairs hw hw
  have hl := polyAll2 (P := fun _ r s => adjacent (rowReader.read r) (rowReader.read s))
    (polyAdjacent (hA.comp hF) (hA.comp hA)) (polyConst []) hw hs
  exact combine Bool.and (combine Bool.and hj hc)
    (combine Bool.and hl (polyNotB (polyNatLt (hx.comp hA) ((hw.comp hF).comp hF))))

/-! ### Meaning of a passing certificate -/

private theorem jobOK_iff (j : ℕ × ℕ × ℕ × ℕ) (r : Row) : jobOK j r = true ↔
    j.2.2.2 = 1 ∧ j.2.2.1 ≤ r.2.1.1 ∧ r.2.1.1 + 1 ≤ r.2.1.2.1 ∧
    r.2.1.2.1 + j.1 = r.2.1.2.2 ∧ r.2.1.2.2 ≤ r.2.2.1.1 ∧
    r.2.2.1.1 + 1 ≤ r.2.2.1.2.1 ∧ r.2.2.1.2.1 + j.2.1 = r.2.2.1.2.2 ∧
    r.2.2.1.2.2 ≤ r.2.2.2 := by
  rcases r with ⟨s, ⟨a, b, B⟩, ⟨c, e, E⟩, f⟩
  simp [jobOK, ← decide_not, and_assoc]

private def transport (l : ℕ × ℕ × ℕ) : Finset ℕ := Finset.Ico l.2.1 l.2.2

private theorem compatible_iff (r s : Row) : compatible r s = true ↔
    (r.1 = s.1 ∨ (r.2.1.1 ≠ s.2.1.1 ∧ r.2.2.1.1 ≠ s.2.2.1.1 ∧ r.2.2.2 ≠ s.2.2.2 ∧
      Disjoint (transport r.2.1) (transport s.2.1) ∧
      Disjoint (transport r.2.2.1) (transport s.2.2.1))) ∧
    Disjoint (transport r.2.1) (transport s.2.2.1) := by
  simp only [compatible, legsApart, transport, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, separate_iff]
  tauto

private def linked (rows : List Row) : Prop :=
  ∀ q ∈ rows.zip (rows ++ [zeroRow]).tail, adjacent q.1 q.2 = true

private theorem linked_cons (r : Row) (rs : List Row) :
    linked (r :: rs) ↔ (rs.headD zeroRow).1 + r.2.2.2 + 1 = r.1 ∧ linked rs := by
  cases rs <;> simp [linked, adjacent]

private theorem linked_totals {rs : List Row} (h : linked rs) :
    (rs.headD zeroRow).1 = (rs.map (fun r => r.2.2.2 + 1)).sum ∧
      rs.Pairwise (fun r s => s.1 < r.1) := by
  induction rs with
  | nil => simp [zeroRow]
  | cons r rs ih =>
    obtain ⟨he, ht⟩ := (linked_cons r rs).mp h
    obtain ⟨hsum, hpair⟩ := ih ht
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hpair⟩⟩
    · simp only [List.headD_cons, List.map_cons, List.sum_cons]
      omega
    intro s hm
    have hb : s.1 ≤ (rs.headD zeroRow).1 := by
      cases rs with
      | nil => simp at hm
      | cons t ts =>
        obtain heq | hin := List.mem_cons.mp hm
        · simp [heq]
        · exact ((List.pairwise_cons.mp hpair).1 s hin).le
    omega

private def Good (i : Instance) (R : Job i → Row) : Prop :=
  (∀ j, jobOK (i.1.get j) (R j) = true) ∧
    (∀ j k, compatible (R j) (R k) = true) ∧ linked (List.ofFn R) ∧
    ((List.ofFn R).headD zeroRow).1 ≤ i.2

private theorem rowList {i : Instance} {rows : List Row} (h : i.1.length = rows.length) :
    ∃ R : Job i → Row, rows = List.ofFn R := by
  refine ⟨fun j => rows.get (j.cast h), List.ext_getElem (by simp [h]) ?_⟩
  intro n hn hn'
  simp [List.get_eq_getElem]

private theorem decode_successors {w : Bits} {rows : List Row} (h : bitDecode w = some rows) :
    bitDecode (afterFrame (w ++ delimit (bitEncode zeroRow))) = some (rows ++ [zeroRow]).tail ∧
      decodeNat (firstFrame (firstFrame w)) = (rows.headD zeroRow).1 := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some rows at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  have hframes := List.mapM_eq_some_iff_forall₂.mp hm
  clear hm hb
  cases hframes with
  | nil =>
    change bitDecode (afterFrame (delimit (bitEncode zeroRow))) = some [] ∧
      decodeNat (firstFrame (firstFrame [])) = 0
    constructor
    · have he := afterFrame_delimit (bitEncode zeroRow) []
      rw [List.append_nil] at he
      rw [he]
      rfl
    · rfl
  | @cons p r ps rs hp hps =>
    have hshape : (ps.map delimit).flatten ++ delimit (bitEncode zeroRow) =
        ((ps ++ [bitEncode zeroRow]).map delimit).flatten := by simp
    simp only [List.map_cons, List.flatten_cons, List.append_assoc,
      afterFrame_delimit, firstFrame_delimit, List.cons_append, List.tail_cons, List.headD_cons]
    constructor
    · rw [hshape]
      change (undelimitBlocks _).bind (List.mapM bitDecode) = _
      rw [undelimitBlocks_flatten_delimit, Option.bind_some]
      exact List.mapM_eq_some_iff_forall₂.mpr
        (List.rel_append hps (.cons (bitDecode_bitEncode zeroRow) .nil))
    · exact congrArg Prod.fst (rowReader.correct hp)

private theorem schedule_cost_iff {x w : Bits} {i : Instance} {rows : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rows) :
    (scheduleChecks (firstFrame x) w && costChecks (afterFrame x) w) = true ↔
      ∃ R : Job i → Row, rows = List.ofFn R ∧ Good i R := by
  classical
  obtain ⟨jobs, K⟩ := i
  obtain ⟨hj, hK⟩ := decode_pair_fields hx
  obtain ⟨hs, hh⟩ := decode_successors hw
  have h₁ := all2_decode hj hw (P := fun _ j r => jobOK (jobReader.read j) (rowReader.read r))
    (c := []) (Q := jobOK) (fun _ _ _ _ hj' hr => by
      rw [jobReader.correct hj', rowReader.correct hr])
  have h₂ := allF_decode hw
    (P := fun ws r => allF (fun u v => compatible (rowReader.read u) (rowReader.read v)) r ws)
    (c := w) (Q := fun r => rows.all (compatible r)) (fun _ _ hr =>
      allF_decode hw (fun _ _ hs' => by rw [rowReader.correct hr, rowReader.correct hs']))
  have h₃ := all2_decode hw hs (P := fun _ r s => adjacent (rowReader.read r) (rowReader.read s))
    (c := []) (Q := adjacent) (fun _ _ _ _ hr hs' => by
      rw [rowReader.correct hr, rowReader.correct hs'])
  have hlen : (rows ++ [zeroRow]).tail.length = rows.length := by cases rows <;> simp
  have hzip (R : Job (jobs, K) → Row) :
      jobs.zip (List.ofFn R) = List.ofFn (fun j => (jobs.get j, R j)) := by
    apply List.ext_getElem
    · simp
    · intro n h₁ h₂
      simp [List.get_eq_getElem]
  simp only [scheduleChecks, costChecks, h₁, h₂, h₃, hh,
    (Option.some.inj hK : decodeNat (afterFrame x) = K),
    hlen, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    ← decide_not, not_lt, and_assoc]
  constructor
  · rintro ⟨hl, hjobs, hpairs, hlink, hb⟩
    obtain ⟨R, rfl⟩ := rowList (i := (jobs, K)) hl
    refine ⟨R, rfl, ?_⟩
    refine ⟨?_, ?_, hlink, hb⟩
    · simpa only [hzip, List.forall_mem_ofFn_iff] using hjobs
    · simpa only [List.forall_mem_ofFn_iff] using hpairs
  · rintro ⟨R, rfl, hjobs, hpairs, hlink, hb⟩
    refine ⟨by simp only [List.length_ofFn], ?_⟩
    simp only [hzip, List.forall_mem_ofFn_iff]
    exact ⟨hjobs, hpairs, hlink, hb⟩

open scoped Classical in
private noncomputable def verify (p : Bits × Bits) : Bool :=
  match bitDecode (α := Instance) p.1, bitDecode (α := List Row) p.2 with
  | some i, some rows => decide (∃ R : Job i → Row, rows = List.ofFn R ∧ Good i R)
  | _, _ => false

private theorem polyVerify : IsPolyTime verify := by
  have inputSyntax : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_list jobReader.decodable) polyDecodable_nat
  have rowsSyntax := polyDecodable_list rowReader.decodable
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have input := polyFirstFrame.comp unframe
  have rows := polyAfterFrame.comp unframe
  refine polyFromRaw (combine Bool.and
    (combine Bool.and (inputSyntax _ input) (rowsSyntax _ rows)) (polyScheduleCost input rows)) ?_
  rintro ⟨x, w⟩
  have packed : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [packed, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]
  cases hx : bitDecode (α := Instance) x with
  | none => simp [verify, hx]
  | some i =>
    cases hw : bitDecode (α := List Row) w with
    | none => simp [verify, hx, hw]
    | some rs =>
      rw [Bool.eq_iff_iff]
      simpa only [verify, hx, hw, Option.isSome_some, Bool.true_and, decide_eq_true_eq] using
        schedule_cost_iff hx hw

private theorem sound {i : Instance} {R : Job i → Row} (h : Good i R) :
    WellFormed i ∧ RobotFlowShopThreeMachinesUnitReleaseCompletionFeasible i := by
  obtain ⟨jobs, pairs, hlink, hK⟩ := h
  have job j := (jobOK_iff (i.1.get j) (R j)).mp (jobs j)
  have weight j := (job j).1
  obtain ⟨hsum, hpair⟩ := linked_totals hlink
  have strict := List.pairwise_ofFn.mp hpair
  have distinct {j k : Job i} (hne : j ≠ k) : (R j).1 ≠ (R k).1 := by
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · exact (strict hjk).ne'
    · exact (strict hkj).ne
  have apart j k (hne : j ≠ k) :=
    ((compatible_iff _ _).mp (pairs j k)).1.resolve_left (distinct hne)
  have hend₁ j := (job j).2.2.2.1
  have hend₂ j := (job j).2.2.2.2.2.2.1
  constructor
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact weight ⟨j, hj⟩
  refine ⟨fun j => (R j).2.1.1, fun j => (R j).2.1.2.1, fun j => (R j).2.2.1.1,
    fun j => (R j).2.2.1.2.1, fun j => (R j).2.2.2, ?_, fun j => (job j).2.1, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      obtain ⟨-, -, hab, hB, hBc, hce, hE, hEf⟩ := job j
      exact ⟨hab, hB.trans_le hBc, hce, hE.trans_le hEf⟩
    · exact fun j k he => by_contra fun hn => (apart j k hn).1 he
    · exact fun j k he => by_contra fun hn => (apart j k hn).2.1 he
    · exact fun j k he => by_contra fun hn => (apart j k hn).2.2.1 he
    · intro j k hjk
      simpa only [transport, ← hend₁] using (apart j k hjk).2.2.2.1
    · intro j k hjk
      simpa only [transport, ← hend₂] using (apart j k hjk).2.2.2.2
    · intro j k
      simpa only [transport, ← hend₁, ← hend₂] using ((compatible_iff _ _).mp (pairs j k)).2
  · rw [hsum, List.map_ofFn, List.sum_ofFn] at hK
    simpa only [weight, one_mul, Function.comp_apply] using hK

private def addTotals : List Times → List Row
  | [] => []
  | t :: ts =>
    let rs := addTotals ts
    (((rs.headD zeroRow).1 + t.2.2 + 1), t) :: rs

private theorem addTotals_facts (ts : List Times) :
    (addTotals ts).map Prod.snd = ts ∧ linked (addTotals ts) := by
  induction ts with
  | nil => exact ⟨rfl, by simp [linked, addTotals]⟩
  | cons t ts ih => exact ⟨congrArg (t :: ·) ih.1, (linked_cons ..).mpr ⟨rfl, ih.2⟩⟩

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : RobotFlowShopThreeMachinesUnitReleaseCompletionFeasible i) :
    ∃ R : Job i → Row, Good i R := by
  obtain ⟨a, b, c, e, f, ⟨orders, ha, hc, hfin, hb, he, hbe⟩, hr, hK⟩ := hf
  let times (j : Job i) : Times :=
    ((a j, b j, b j + (i.1.get j).1), (c j, e j, e j + (i.1.get j).2.1), f j)
  obtain ⟨hm, hlink⟩ := addTotals_facts (List.ofFn times)
  have hn := congrArg List.length hm
  simp only [List.length_map, List.length_ofFn] at hn
  obtain ⟨R, hR⟩ := rowList (i := i) hn.symm
  rw [hR, List.map_ofFn] at hm
  rw [hR] at hlink
  have htimes (j : Job i) : (R j).2 = times j := by
    exact congrFun (List.ofFn_injective hm) j
  have weight (j : Job i) := hw _ (List.get_mem _ j)
  obtain ⟨hsum, -⟩ := linked_totals hlink
  refine ⟨R, ?_, ?_, hlink, ?_⟩
  · intro j
    obtain ⟨hab, hBc, hce, hEf⟩ := orders j
    rw [jobOK_iff, htimes]
    exact ⟨weight j, hr j, hab, rfl, hBc, hce, rfl, hEf⟩
  · intro j k
    rw [compatible_iff, htimes j, htimes k]
    refine ⟨?_, hbe j k⟩
    by_cases hjk : j = k
    · subst k
      exact Or.inl rfl
    · exact Or.inr ⟨fun h => hjk (ha h), fun h => hjk (hc h), fun h => hjk (hfin h),
        hb j k hjk, he j k hjk⟩
  · rw [hsum, List.map_ofFn, List.sum_ofFn]
    simpa only [Function.comp_apply, htimes, times, weight, one_mul] using hK

/-! ### Length bound and NP membership -/

private theorem legLength (a b c : ℕ) :
    (bitEncode ((a, b, c) : ℕ × ℕ × ℕ)).length = 2 * a.size + 1 + (2 * b.size + 1 + c.size) := by
  change (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ bitEncode c)).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]

private theorem rowLength (r : Row) (K : ℕ) (ht : r.1 ≤ K) (ha : r.2.1.1 ≤ K)
    (hb : r.2.1.2.1 ≤ K) (hB : r.2.1.2.2 ≤ K) (hc : r.2.2.1.1 ≤ K)
    (he : r.2.2.1.2.1 ≤ K) (hE : r.2.2.1.2.2 ≤ K) (hf : r.2.2.2 ≤ K) :
    (bitEncode r).length ≤ 23 * K.size + 11 := by
  rcases r with ⟨s, ⟨a, b, B⟩, ⟨c, e, E⟩, f⟩
  change (delimit (bitEncode s) ++ (delimit (bitEncode ((a, b, B) : ℕ × ℕ × ℕ)) ++
    (delimit (bitEncode ((c, e, E) : ℕ × ℕ × ℕ)) ++ bitEncode f))).length ≤ _
  simp only [List.length_append, length_delimit, legLength, BinaryNatEncoding.length_bitEncode]
  dsimp only at ht ha hb hB hc he hE hf
  have := Nat.size_le_size ht
  have := Nat.size_le_size ha
  have := Nat.size_le_size hb
  have := Nat.size_le_size hB
  have := Nat.size_le_size hc
  have := Nat.size_le_size he
  have := Nat.size_le_size hE
  have := Nat.size_le_size hf
  omega

private theorem short {x : Bits} {i : Instance} {R : Job i → Row}
    (hx : bitDecode x = some i) (h : Good i R) :
    (bitEncode (List.ofFn R)).length ≤ x.length * (46 * x.length + 23) := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le (as := i.1) (b := i.2) hx
  have hKsize : i.2.size ≤ x.length := by
    obtain ⟨p, q, hframe, -, hq⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
    have hlen := length_normalizeNat_le q
    rw [normalizeNat_eq_encode_decode, (Option.some.inj hq : decodeNat q = i.2),
      BinaryNatEncoding.length_encodeNat] at hlen
    rw [hframe, List.length_append, length_delimit]
    omega
  obtain ⟨hjobs, -, hlinks, hK⟩ := h
  obtain ⟨hsum, hpair⟩ := linked_totals hlinks
  have hrow (j : Job i) : (bitEncode (R j)).length ≤ 23 * x.length + 11 := by
    have hmem : R j ∈ List.ofFn R := List.mem_ofFn.mpr ⟨j, rfl⟩
    have ht : (R j).1 ≤ i.2 := by
      refine le_trans ?_ hK
      generalize hrows : List.ofFn R = rows at hpair hmem ⊢
      cases rows with
      | nil => simp at hmem
      | cons r rs =>
        obtain heq | hin := List.mem_cons.mp hmem
        · simp [heq]
        · exact ((List.pairwise_cons.mp hpair).1 _ hin).le
    have hf : (R j).2.2.2 + 1 ≤ i.2 := by
      rw [hsum] at hK
      exact (List.le_sum_of_mem
        (List.mem_map_of_mem (f := fun r : Row => r.2.2.2 + 1) hmem)).trans hK
    obtain ⟨-, -, hab, hB, hBc, hce, hE, hEf⟩ := (jobOK_iff _ _).mp (hjobs j)
    exact (rowLength (R j) i.2 ht (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)).trans (by omega)
  change (((List.ofFn R).map bitEncode).map delimit).flatten.length ≤ _
  rw [List.map_map, List.length_flatten]
  refine (List.sum_le_length_nsmul _ (46 * x.length + 23) ?_).trans ?_
  · intro n hm
    simp only [List.mem_map, List.mem_ofFn, Function.comp_apply] at hm
    obtain ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩ := hm
    rw [length_delimit]
    have := hrow j
    omega
  · simp only [List.length_map, List.length_ofFn, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hn

/-- **ROBOT FLOW SHOP, TOTAL COMPLETION TIME WITH RELEASE DATES `F3;R1|p_ij=1;t_ik;r_i|ΣC_i`
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem robotFlowShopThreeMachinesUnitReleaseCompletion_mem_NP :
    robotFlowShopThreeMachinesUnitReleaseCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  let p : Polynomial ℕ := Polynomial.X * (46 * Polynomial.X + 23)
  refine ⟨p, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [robotFlowShopThreeMachinesUnitReleaseCompletionDec, verify, hx]
  | some i =>
    simp only [robotFlowShopThreeMachinesUnitReleaseCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨R, h⟩ := complete hw hf
      refine ⟨bitEncode (List.ofFn R), by simpa [p] using short hx h, ?_⟩
      simpa only [verify, hx, bitDecode_bitEncode, decide_eq_true_eq] using
        (show ∃ S : Job i → Row, List.ofFn R = List.ofFn S ∧ Good i S from ⟨R, rfl, h⟩)
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hx, hw] at hv
      | some rows =>
        simp only [verify, hx, hw, decide_eq_true_eq] at hv
        obtain ⟨R, -, h⟩ := hv
        exact sound h

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletion
