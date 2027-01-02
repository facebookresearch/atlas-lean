/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Enum
import Mathlib.Data.List.OfFn

/-!
# NP membership for the three-machine robot flow shop with release dates

A certificate has one frame per job in input order. Each contains a strictly increasing job
label and the start and end of each of five steps. Checking the endpoints only needs binary
addition tests and comparisons, not a loop over the time horizon. The labels let the all-pairs
check skip a job against itself without confusing duplicate jobs. Its cross-transport test
uses all ordered pairs, including the diagonal. Empty transports occupy no time.

The parser for witness fields is total: it is the extracted numbers that must meet the checks.
For completeness we use the job indices and canonical binary encodings of endpoints, all of
which are at most the makespan bound. The input itself must pass the full instance decoder.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespan

open MetaMathlibExt BitstringEncoding Computability DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop Cslib.Complexity.PolyTimeKit

private abbrev Bits := List Bool
private abbrev Instance := RobotFlowShopThreeMachinesEqualReleaseMakespanInstance
private abbrev Span := ℕ × ℕ

private structure Visits where
  label : ℕ
  a : Span
  b : Span
  c : Span
  e : Span
  f : Span

private abbrev Row := ℕ × Span × Span × Span × Span × Span

private def pack (r : Visits) : Row := (r.label, r.a, r.b, r.c, r.e, r.f)

private def visits (r : Row) : Visits :=
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2⟩

private def fits (pk : Span) (j : ℕ × ℕ × ℕ) (r : Visits) : Bool :=
  decide (j.2.2 ≤ r.a.1) && decide (r.a.1 + pk.1 = r.a.2) && decide (r.a.2 ≤ r.b.1) &&
    decide (r.b.1 + j.1 = r.b.2) && decide (r.b.2 ≤ r.c.1) &&
    decide (r.c.1 + pk.1 = r.c.2) && decide (r.c.2 ≤ r.e.1) &&
    decide (r.e.1 + j.2.1 = r.e.2) && decide (r.e.2 ≤ r.f.1) &&
    decide (r.f.1 + pk.1 = r.f.2) && decide (r.f.2 ≤ pk.2)

private def apart (u v : Span) : Bool :=
  decide (u.2 ≤ u.1) || decide (v.2 ≤ v.1) || decide (u.2 ≤ v.1) || decide (v.2 ≤ u.1)

private theorem apart_iff (u v : Span) : apart u v = true ↔
    Disjoint (Finset.Ico u.1 u.2) (Finset.Ico v.1 v.2) := by
  simp only [apart, Bool.or_eq_true, decide_eq_true_eq, Finset.disjoint_left, Finset.mem_Ico]
  constructor
  · intro h x hx hy
    omega
  · intro h
    by_contra! hn
    exact h (a := max u.1 v.1) (by omega) (by omega)

private def compatible (r s : Visits) : Bool :=
  apart r.b s.e && (decide (r.label = s.label) ||
    (apart r.a s.a && apart r.b s.b && apart r.c s.c && apart r.e s.e && apart r.f s.f))

-- Positions identify jobs even when the input has repeated entries. The length check
-- ensures every lookup succeeds. Compare labels in the same loop as the conflicts.
private def check (i : Instance) (rs : List Row) : Bool :=
  !i.1.isEmpty && decide (0 < i.2.1) && decide (rs.length = i.1.length) &&
    rs.zipIdx.all (fun x => fits i.2 (i.1.getD x.2 (0, 0, 0)) (visits x.1)) &&
    rs.zipIdx.all fun x => rs.zipIdx.all fun y =>
      (!decide (x.2 < y.2) || decide (x.1.1 < y.1.1)) && compatible (visits x.1) (visits y.1)

private theorem check_iff {i : Instance} {rs : List Row} : check i rs = true ↔
    WellFormed i ∧ rs.length = i.1.length ∧
    (∀ x ∈ rs.zipIdx, fits i.2 (i.1.getD x.2 (0, 0, 0)) (visits x.1) = true) ∧
    ∀ x ∈ rs.zipIdx, ∀ y ∈ rs.zipIdx,
      (x.2 < y.2 → x.1.1 < y.1.1) ∧ compatible (visits x.1) (visits y.1) = true := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true,
    imp_iff_not_or, and_assoc]

-- Keep the executable certificate interface, including total field extraction, for the tests.
private def spanOf (x : Bits) : Span := (decodeNat (firstFrame x), decodeNat (afterFrame x))

private def readVisits (x : Bits) : Visits :=
  let y := afterFrame x
  let z := afterFrame y
  let u := afterFrame z
  let v := afterFrame u
  ⟨decodeNat (firstFrame x), spanOf (firstFrame y), spanOf (firstFrame z),
    spanOf (firstFrame u), spanOf (firstFrame v), spanOf (afterFrame v)⟩

private def encodeVisits (r : Visits) : Bits := bitEncode (pack r)

private def frames (bs : List Bits) : Bits := (bs.map delimit).flatten

private def verify (q : Bits × Bits) : Bool :=
  match bitDecode q.1, undelimitBlocks q.2 with
  | some i, some bs => (bs.all fun b => !b.isEmpty) && check i (bs.map fun b => pack (readVisits b))
  | _, _ => false

/-! ### Polynomial time -/

section

variable {α : Type} [BitstringEncoding α]

private theorem checkFits {p : α → Span} {j : α → ℕ × ℕ × ℕ} {r : α → Row}
    (hp : Reads p) (hj : Reads j) (hr : Reads r) :
    Checks (fun x => fits (p x) (j x) (visits (r x)) = true) := by
  have a := hr.snd.fst
  have b := hr.snd.snd.fst
  have c := hr.snd.snd.snd.fst
  have e := hr.snd.snd.snd.snd.fst
  have f := hr.snd.snd.snd.snd.snd
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  apply Checks.and (Decoded.Test.le hj.snd.snd a.fst)
  apply Checks.and (Checks.eq (Decoded.Readable.add a.fst hp.fst) a.snd)
  apply Checks.and (Decoded.Test.le a.snd b.fst)
  apply Checks.and (Checks.eq (Decoded.Readable.add b.fst hj.fst) b.snd)
  apply Checks.and (Decoded.Test.le b.snd c.fst)
  apply Checks.and (Checks.eq (Decoded.Readable.add c.fst hp.fst) c.snd)
  apply Checks.and (Decoded.Test.le c.snd e.fst)
  apply Checks.and (Checks.eq (Decoded.Readable.add e.fst hj.snd.fst) e.snd)
  apply Checks.and (Decoded.Test.le e.snd f.fst)
  apply Checks.and (Checks.eq (Decoded.Readable.add f.fst hp.fst) f.snd)
  exact Decoded.Test.le f.snd hp.snd

private theorem checkApart {u v : α → Span} (hu : Reads u) (hv : Reads v) :
    Checks (fun x => apart (u x) (v x) = true) := by
  simp only [apart, Bool.or_eq_true, decide_eq_true_eq]
  exact Checks.or (Checks.or (Checks.or (Decoded.Test.le hu.snd hu.fst)
    (Decoded.Test.le hv.snd hv.fst)) (Decoded.Test.le hu.snd hv.fst))
    (Decoded.Test.le hv.snd hu.fst)

private theorem checkCompatible {r s : α → Row} (hr : Reads r) (hs : Reads s) :
    Checks (fun x => compatible (visits (r x)) (visits (s x)) = true) := by
  simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
  apply Checks.and (checkApart hr.snd.snd.fst hs.snd.snd.snd.snd.fst)
  apply Checks.or (Checks.eq hr.fst hs.fst)
  apply Checks.and (checkApart hr.snd.fst hs.snd.fst)
  apply Checks.and (checkApart hr.snd.snd.fst hs.snd.snd.fst)
  apply Checks.and (checkApart hr.snd.snd.snd.fst hs.snd.snd.snd.fst)
  apply Checks.and (checkApart hr.snd.snd.snd.snd.fst hs.snd.snd.snd.snd.fst)
  exact checkApart hr.snd.snd.snd.snd.snd hs.snd.snd.snd.snd.snd

end

private theorem checkPoly : Checks (fun z : Instance × List Row => check z.1 z.2 = true) := by
  have z : Reads (fun z : Instance × List Row => z) := Reads.self
  have indexed : Reads (fun z : Instance × List Row => z.2.zipIdx) := by
    obtain ⟨C, hC, hc⟩ := Decodable.canon (α := List Row)
    obtain ⟨F, hF, hf⟩ := PolyRaw.zipIdx (δ := Row)
    refine ⟨_, (polyAfterFrame.comp hC).comp hF, fun h => ?_⟩
    rw [Function.comp_apply, Function.comp_apply, hc _ _ (decode_pair_fields h).2, hf,
      bitDecode_bitEncode]
  simp only [check_iff, WellFormed]
  apply Checks.and
  · apply Checks.and
    · simpa only [List.length_eq_zero_iff] using (Checks.lengthEq z.fst.fst (Reads.const 0)).not
    exact Checks.lt (Reads.const 0) z.fst.snd.fst
  apply Checks.and (Checks.lengthEq z.snd (Decoded.Readable.len z.fst.fst))
  apply Checks.and
  · apply Checks.all indexed
    exact checkFits z.fst.snd.lift (Decoded.Readable.get z.fst.fst.lift Reads.self.snd.snd
      (0, 0, 0)) Reads.self.snd.fst
  · apply Checks.all indexed
    apply Checks.all indexed.lift
    apply Checks.and ((Checks.lt Reads.self.fst.snd.snd Reads.self.snd.snd).imp
      (Checks.lt Reads.self.fst.snd.fst.fst Reads.self.snd.fst.fst))
    exact checkCompatible Reads.self.fst.snd.fst Reads.self.snd.fst

/-! ### From a passing certificate to a schedule -/

private theorem sound {i : Instance} {rs : List Row} (hw : check i rs = true) :
    WellFormed i ∧ RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible i := by
  obtain ⟨wf, len, rows, allPairs⟩ := check_iff.mp hw
  simp only [List.forall_mem_zipIdx'] at rows allPairs
  have lt (j : Job i) : j.val < rs.length := len.symm ▸ j.isLt
  let r (j : Job i) := visits (rs.get ⟨j.val, lt j⟩)
  have ord {j k : Job i} (h : j < k) : (r j).label < (r k).label :=
    (allPairs j.val (lt j) k.val (lt k)).1 h
  have pairs (j k : Job i) : compatible (r j) (r k) = true :=
    (allPairs j.val (lt j) k.val (lt k)).2
  have inj : Function.Injective fun j => (r j).label := by
    intro j k he
    rcases lt_trichotomy j k with h | h | h
    · exact False.elim ((Nat.ne_of_lt (ord h)) he)
    · exact h
    · exact False.elim ((Nat.ne_of_lt (ord h)) he.symm)
  have step (j : Job i) : fits i.2 (i.1.get j) (r j) = true := by
    simpa only [r, List.get_eq_getElem, List.getD_eq_getElem _ _ j.isLt] using rows j.val (lt j)
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at step
  have ends (j : Job i) :
      (r j).a.2 = (r j).a.1 + i.2.1 ∧ (r j).b.2 = (r j).b.1 + firstTransport i j ∧
      (r j).c.2 = (r j).c.1 + i.2.1 ∧ (r j).e.2 = (r j).e.1 + secondTransport i j ∧
      (r j).f.2 = (r j).f.1 + i.2.1 := by
    obtain ⟨-, a, -, b, -, c, -, e, -, f, -⟩ := step j
    exact ⟨a.symm, b.symm, c.symm, e.symm, f.symm⟩
  have separate (j k : Job i) (hjk : j ≠ k) := by
    have h := pairs j k
    have hn : (r j).label ≠ (r k).label := fun e => hjk (inj e)
    simp only [compatible, hn, decide_false, Bool.false_or, Bool.and_eq_true, apart_iff,
      and_assoc] at h
    exact h.2
  refine ⟨wf, fun j => (r j).a.1, fun j => (r j).b.1, fun j => (r j).c.1,
    fun j => (r j).e.1, fun j => (r j).f.1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    obtain ⟨ha, hb, hc, he, -⟩ := ends j
    rw [← ha, ← hb, ← hc, ← he]
    obtain ⟨-, -, ab, -, bc, -, ce, -, ef, -⟩ := step j
    exact ⟨ab, bc, ce, ef⟩
  · intro j k h
    rw [← (ends j).1, ← (ends k).1]
    exact (separate j k h).1
  · intro j k h
    rw [← (ends j).2.2.1, ← (ends k).2.2.1]
    exact (separate j k h).2.2.1
  · intro j k h
    rw [← (ends j).2.2.2.2, ← (ends k).2.2.2.2]
    exact (separate j k h).2.2.2.2
  · intro j k h
    rw [← (ends j).2.1, ← (ends k).2.1]
    exact (separate j k h).2.1
  · intro j k h
    rw [← (ends j).2.2.2.1, ← (ends k).2.2.2.1]
    exact (separate j k h).2.2.2.1
  · intro j k
    rw [← (ends j).2.1, ← (ends k).2.2.2.1]
    exact (apart_iff _ _).mp (Bool.and_eq_true_iff.mp (pairs j k)).1
  · exact fun j => (step j).1
  · intro j
    rw [← (ends j).2.2.2.2]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, deadline⟩ := step j
    exact deadline

/-! ### Constructing a short certificate -/

private def record (i : Instance) (a b c e f : Job i → ℕ) (j : Job i) : Visits :=
  ⟨j.val, (a j, a j + i.2.1), (b j, b j + firstTransport i j), (c j, c j + i.2.1),
    (e j, e j + secondTransport i j), (f j, f j + i.2.1)⟩

private theorem frame_bound {i : Instance} {a b c e f : Job i → ℕ} {m : ℕ}
    (hn : i.1.length ≤ m) (hk : i.2.2.size ≤ m + 1) (j : Job i)
    (hs : a j + i.2.1 ≤ b j ∧ b j + firstTransport i j ≤ c j ∧
      c j + i.2.1 ≤ e j ∧ e j + secondTransport i j ≤ f j) (hd : f j + i.2.1 ≤ i.2.2) :
    (bitEncode (pack (record i a b c e f j))).length ≤ 44 * (m + 1) := by
  have hlabel := (size_le_self j.val).trans (j.isLt.le.trans hn)
  have hsizes (u v : ℕ) (h : u + v ≤ i.2.2) : u.size ≤ m + 1 ∧ (u + v).size ≤ m + 1 :=
    ⟨(Nat.size_le_size (by omega : u ≤ i.2.2)).trans hk, (Nat.size_le_size h).trans hk⟩
  have ha := hsizes (a j) i.2.1 (by omega)
  have hb := hsizes (b j) (firstTransport i j) (by omega)
  have hc := hsizes (c j) i.2.1 (by omega)
  have he := hsizes (e j) (secondTransport i j) (by omega)
  have hf := hsizes (f j) i.2.1 hd
  simp only [pack, record, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

private theorem complete {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (wf : WellFormed i) (hf : RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible i) :
    ∃ rs : List Row, check i rs = true ∧ (bitEncode rs).length ≤ 90 * (x.length + 1) ^ 2 := by
  obtain ⟨a, b, c, e, f, ⟨hs, ha, hb₃, hf, hb, he, hbe⟩, hr, hd⟩ := hf
  let rs := fun j => pack (record i a b c e f j)
  refine ⟨List.ofFn rs, check_iff.mpr ⟨wf, List.length_ofFn, ?_, ?_⟩, ?_⟩
  · simp only [List.forall_mem_zipIdx', List.length_ofFn, List.getElem_ofFn]
    intro k hk
    rw [List.getD_eq_getElem _ _ hk]
    let j : Job i := ⟨k, hk⟩
    obtain ⟨hab, hbc, hce, hef⟩ := hs j
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    exact ⟨hr j, rfl, hab, rfl, hbc, rfl, hce, rfl, hef, rfl, hd j⟩
  · simp only [List.forall_mem_zipIdx', List.length_ofFn, List.getElem_ofFn]
    intro j hj k hk
    refine ⟨fun h => h, ?_⟩
    let u : Job i := ⟨j, hj⟩
    let v : Job i := ⟨k, hk⟩
    simp only [rs, visits, pack, compatible, record, Bool.and_eq_true, Bool.or_eq_true,
      apart_iff, and_assoc]
    refine ⟨hbe u v, ?_⟩
    by_cases h : u = v
    · exact Or.inl (decide_eq_true (show j = k from congrArg Fin.val h))
    · exact Or.inr ⟨ha u v h, hb u v h, hb₃ u v h, he u v h, hf u v h⟩
  · have hn := decoded_fst_list_length_le hx
    have hk : i.2.2.size ≤ x.length + 1 := by
      obtain ⟨y, z, rfl, -, hz⟩ := decoded_pair_parts hx
      obtain ⟨p, k, rfl, -, hd'⟩ := decoded_pair_parts hz
      have hv : decodeNat k = i.2.2 := Option.some.inj hd'
      rw [← hv, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      have := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
      simp only [List.length_append]
      omega
    have hrow : ∀ r ∈ List.ofFn rs, (bitEncode r).length ≤ 44 * (x.length + 1) := by
      intro r h
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      exact frame_bound hn hk j (hs j) (hd j)
    refine (length_bitEncode_list_le hrow).trans ?_
    rw [List.length_ofFn, pow_two, Nat.mul_left_comm 90]
    exact Nat.mul_le_mul (by omega) (by omega)

/-- **ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAKESPAN WITH RELEASE DATES
`F3;R1|p_ij=p;t_ik;r_i|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem robotFlowShopThreeMachinesEqualReleaseMakespan_mem_NP :
    robotFlowShopThreeMachinesEqualReleaseMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧
      RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible i)
    (check := fun i c => check i c = true)
    (fun _ h => h.comp (Decodable.isSome (α := Instance)))
    (fun _ h => h.comp (Decodable.isSome (α := List Row)))
    (Polynomial.C 90 * (Polynomial.X + 1) ^ 2) (fun x => ?_) checkPoly
    (fun _ _ h => sound h) ?_
  · cases hx : bitDecode (α := Instance) x <;>
      simp [robotFlowShopThreeMachinesEqualReleaseMakespanDec, hx]
  · rintro x i hx ⟨wf, hf⟩
    obtain ⟨rs, h, hb⟩ := complete hx wf hf
    exact ⟨rs, h, by simpa using hb⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespan
