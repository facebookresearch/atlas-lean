/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobsDefs
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Multiprocessor-task open shop with three jobs belongs to NP

`multiprocessorTaskOpenShopThreeJobs_mem_NP` uses a table of binary start times. The verifier
scans a certificate-supplied list of indices, checks that it covers the input's job and task
positions, and tests the deadline and the nonoverlap constraints at those positions.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobs

section Helpers

open BitstringEncoding Computability ComplexityTheory
open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible MPMWellFormed)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)

private abbrev Bits := List Bool
private abbrev Task := ℕ × List ℕ
private abbrev Certificate := List ℕ × List (List ℕ)

private def pack (x y : Bits) : Bits := delimit x ++ y

@[simp] private theorem first_pack (x y : Bits) : firstFrame (pack x y) = x :=
  firstFrame_delimit x y

@[simp] private theorem after_pack (x y : Bits) : afterFrame (pack x y) = y :=
  afterFrame_delimit x y

private def addBits (a b : Bits) : Bits := encodeNat (decodeNat a + decodeNat b)

private def coverStep (c j : Bits) : Bool :=
  let next := addBits j [true]
  !frameLt next (firstFrame c) || natMemRaw (afterFrame c) next

-- Check that the supplied indices contain zero when needed and are closed under successor
-- up to the length of the indexed list.
private def covers (ids xs : Bits) : Bool :=
  (!frameLt [] xs || natMemRaw ids []) && allF coverStep (pack xs ids) ids

private theorem poly_covers {ids xs : Bits → Bits} (hi : IsPolyTime ids) (hx : IsPolyTime xs) :
    IsPolyTime fun s => covers (ids s) (xs s) := by
  have hn := polyEncodeAdd polyAfterFrame (polyConst [true])
  have hstep : IsPolyTime fun s => coverStep (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine Bool.or (polyNotB (polyFrameLt hn (polyFirstFrame.comp polyFirstFrame)))
      (polyNatMemRaw (polyFirstFrame.comp polyAfterFrame) hn)
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.or (polyNotB (polyFrameLt (polyConst []) hx))
      (polyNatMemRaw hi (polyConst [])))
    (polyAllF hstep (polyPack hx hi) hi)

private theorem covers_decode {α : Type} [BitstringEncoding α]
    {ids xs : Bits} {ns : List ℕ} {as : List α}
    (hi : bitDecode ids = some ns) (hx : bitDecode xs = some as) :
    covers ids xs = true ↔ ∀ j < as.length, j ∈ ns := by
  have hstep (b : Bits) (j : ℕ) (hb : bitDecode b = some j) :
      coverStep (pack xs ids) b = (!decide (j + 1 < as.length) ||
        decide (j + 1 ∈ ns)) := by
    change some (decodeNat b) = some j at hb
    simp only [coverStep, first_pack, after_pack, addBits, Option.some.inj hb]
    rw [frameLt_decode hx]
    change (!decide (decodeNat (encodeNat (j + 1)) < as.length) ||
      natMemRaw ids (encodeNat (j + 1))) = _
    simp [natMemRaw_eq hi, decode_encodeNat]
  rw [covers, allF_decode hi hstep, frameLt_decode hx]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, natMemRaw_eq hi, List.contains_iff_mem]
  change ((¬ 0 < as.length ∨ 0 ∈ ns) ∧
    ∀ j ∈ ns, ¬ j + 1 < as.length ∨ j + 1 ∈ ns) ↔ _
  constructor
  · rintro ⟨hzero, hsucc⟩ j
    induction j with
    | zero => exact fun hj => hzero.resolve_left (fun hn => hn hj)
    | succ j ih =>
      intro hj
      exact (hsucc j (ih (by omega))).resolve_left (by omega)
  · intro h
    exact ⟨or_iff_not_imp_left.mpr (fun hj => h 0 (by omega)),
      fun j _ => or_iff_not_imp_left.mpr (fun hj => h (j + 1) (by omega))⟩

-- Apply the predicate to each in-range index and its frame, passing the caller's context.
private def allIndexed (P : Bits → Bits → Bits → Bool) (c ids xs : Bits) : Bool :=
  allF (fun z j => !frameLt j (firstFrame z) ||
    P (afterFrame z) j (frameAt j (firstFrame z))) (pack xs c) ids

private theorem poly_allIndexed {P : Bits → Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)))
    {c ids xs : Bits → Bits} (hc : IsPolyTime c) (hi : IsPolyTime ids) (hx : IsPolyTime xs) :
    IsPolyTime fun s => allIndexed P (c s) (ids s) (xs s) := by
  have hrow := polyFirstFrame.comp polyFirstFrame
  have htest := (polyPack (polyFirstFrame.comp polyAfterFrame)
    (polyPack polyAfterFrame (polyFrameAt polyAfterFrame hrow))).comp hP
  apply polyAllF _ (polyPack hx hc) hi
  simpa only [Function.comp_apply, pack, firstFrame_delimit, afterFrame_delimit] using
    IsPolyTime.combine Bool.or (polyNotB (polyFrameLt polyAfterFrame hrow)) htest

private theorem allIndexed_decode {α : Type} [BitstringEncoding α]
    {P : Bits → Bits → Bits → Bool} {c ids xs : Bits}
    {ns : List ℕ} {as : List α} (hi : bitDecode ids = some ns) (hx : bitDecode xs = some as)
    (hc : ∀ k < as.length, k ∈ ns) (Q : Fin as.length → Prop)
    (hP : ∀ (b : Bits) (h : decodeNat b < as.length),
      P c b (frameAt b xs) = true ↔ Q ⟨decodeNat b, h⟩) :
    allIndexed P c ids xs = true ↔ ∀ k, Q k := by
  classical
  let q (j : ℕ) : Bool := if h : j < as.length then decide (Q ⟨j, h⟩) else true
  have hstep (b : Bits) (j : ℕ) (hb : bitDecode b = some j) :
      (!frameLt b (firstFrame (pack xs c)) ||
        P (afterFrame (pack xs c)) b (frameAt b (firstFrame (pack xs c)))) = q j := by
    change some (decodeNat b) = some j at hb
    rw [← Option.some.inj hb]
    rw [first_pack, after_pack, frameLt_decode hx]
    by_cases hlt : decodeNat b < as.length
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_or, q, dite_eq_left]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact hP b hlt
    · simp [q, hlt]
  rw [allIndexed, allF_decode hi hstep, List.all_eq_true]
  constructor
  · intro h ⟨j, hj⟩
    simpa [q, hj] using h j (hc j hj)
  · intro h j _
    by_cases hj : j < as.length
    · simpa [q, hj] using h ⟨j, hj⟩
    · simp [q, hj]

private def allTasks (P : Bits → Bits → Bits → Bits → Bool) (c ids jobs : Bits) : Bool :=
  allIndexed (fun z j job =>
    allIndexed (fun v k task => P (firstFrame v) (afterFrame v) k task)
      (pack (firstFrame z) j) (afterFrame z) job) (pack c ids) ids jobs

private theorem poly_allTasks {P : Bits → Bits → Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (firstFrame (afterFrame (afterFrame s))) (afterFrame (afterFrame (afterFrame s))))
    {c ids jobs : Bits → Bits} (hc : IsPolyTime c) (hi : IsPolyTime ids)
    (hj : IsPolyTime jobs) : IsPolyTime fun s => allTasks P (c s) (ids s) (jobs s) := by
  have hinner := (polyPack (polyFirstFrame.comp polyFirstFrame)
    (polyPack (polyFirstFrame.comp polyAfterFrame) polyAfterFrame)).comp hP
  have houter := poly_allIndexed (P := fun v k task => P (firstFrame v) (afterFrame v) k task)
    (by simpa only [Function.comp_def, pack, firstFrame_delimit, afterFrame_delimit]
      using hinner)
    (polyPack (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)
  exact poly_allIndexed houter (polyPack hc hi) hi hj

private theorem allTasks_decode {P : Bits → Bits → Bits → Bits → Bool}
    {c ids jobs : Bits} {ns : List ℕ} {i : MPMJobShopInstance}
    (hi : bitDecode ids = some ns) (hj : bitDecode jobs = some i.2.1)
    (hjobs : ∀ j < i.2.1.length, j ∈ ns)
    (htasks : ∀ job ∈ i.2.1, ∀ k < job.length, k ∈ ns) (Q : Operation i → Prop)
    (hP : ∀ (j : Bits) (hj' : decodeNat j < i.2.1.length)
      (k : Bits) (hk : decodeNat k < i.2.1[decodeNat j].length),
      P c j k (frameAt k (frameAt j jobs)) = true ↔ Q ⟨⟨decodeNat j, hj'⟩, ⟨decodeNat k, hk⟩⟩) :
    allTasks P c ids jobs = true ↔ ∀ t, Q t := by
  rw [allTasks, allIndexed_decode hi hj hjobs (fun j => ∀ k, Q ⟨j, k⟩)]
  · exact ⟨fun h t => h t.1 t.2, fun h j k => h ⟨j, k⟩⟩
  · intro j hj'
    simp only [first_pack, after_pack]
    have hdj := frameAt_decode hj hj'
    exact allIndexed_decode hi hdj (htasks _ (List.getElem_mem _)) _
      (fun k hk => by simpa using hP j hj' k hk)

-- Missing entries in the table give zero, since an out-of-range frame lookup returns `[]`.
private def timing (starts j k : Bits) : Bits :=
  frameAt k (frameAt j starts)

private theorem poly_timing {starts j k : Bits → Bits}
    (hs : IsPolyTime starts) (hj : IsPolyTime j) (hk : IsPolyTime k) :
    IsPolyTime fun s => timing (starts s) (j s) (k s) :=
  polyFrameAt hk (polyFrameAt hj hs)

private def machineOK (m machines : Bits) : Bool :=
  !machines.isEmpty && allF (fun b a =>
    decide (0 < decodeNat a) && !decide (decodeNat b < decodeNat a)) m machines

private theorem poly_machineOK {m machines : Bits → Bits}
    (hm : IsPolyTime m) (hs : IsPolyTime machines) :
    IsPolyTime fun s => machineOK (m s) (machines s) :=
  IsPolyTime.combine Bool.and (polyNotB (hs.comp polyIsEmpty))
    (polyAllF (IsPolyTime.combine Bool.and (polyNatLt (polyConst []) polyAfterFrame)
      (polyNotB (polyNatLt polyFirstFrame polyAfterFrame))) hm hs)

private def taskOK (c j k task : Bits) : Bool :=
  let finish := addBits (timing (afterFrame (afterFrame c)) j k) (firstFrame task)
  machineOK (firstFrame c) (afterFrame task) &&
    !decide (decodeNat (firstFrame (afterFrame c)) < decodeNat finish)

private theorem poly_taskOK :
    IsPolyTime fun s => taskOK (firstFrame s) (firstFrame (afterFrame s))
      (firstFrame (afterFrame (afterFrame s))) (afterFrame (afterFrame (afterFrame s))) := by
  have hc := polyFirstFrame
  have hj := polyAfterFrame.comp polyFirstFrame
  have hk := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ht := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hs := poly_timing ((hc.comp polyAfterFrame).comp polyAfterFrame) hj hk
  exact IsPolyTime.combine Bool.and (poly_machineOK (hc.comp polyFirstFrame)
    (ht.comp polyAfterFrame)) (polyNotB (polyNatLt ((hc.comp polyAfterFrame).comp polyFirstFrame)
      (polyEncodeAdd hs (ht.comp polyFirstFrame))))

private def intersects (a b : Bits) : Bool :=
  anyF natMemRaw b a

private theorem poly_intersects {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => intersects (a s) (b s) :=
  polyAnyF (P := natMemRaw) (polyNatMemRaw polyFirstFrame polyAfterFrame) hb ha

private def pairOK (c j' k' task' : Bits) : Bool :=
  let starts := firstFrame c
  let d := afterFrame c
  let j := firstFrame d
  let k := firstFrame (afterFrame d)
  let task := afterFrame (afterFrame d)
  let p := firstFrame task
  let p' := firstFrame task'
  let s := timing starts j k
  let s' := timing starts j' k'
  let sameJob := decide (decodeNat j = decodeNat j')
  let sameTask := sameJob && decide (decodeNat k = decodeNat k')
  sameTask || !(sameJob || intersects (afterFrame task) (afterFrame task')) ||
    p.isEmpty || p'.isEmpty ||
    !decide (decodeNat s' < decodeNat (addBits s p)) ||
    !decide (decodeNat s < decodeNat (addBits s' p'))

private theorem poly_pairOK :
    IsPolyTime fun s => pairOK (firstFrame s) (firstFrame (afterFrame s))
      (firstFrame (afterFrame (afterFrame s))) (afterFrame (afterFrame (afterFrame s))) := by
  have hc := polyFirstFrame
  have hj' := polyAfterFrame.comp polyFirstFrame
  have hk' := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ht' := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hd := hc.comp polyAfterFrame
  have hs := hc.comp polyFirstFrame
  have hj := hd.comp polyFirstFrame
  have hk := (hd.comp polyAfterFrame).comp polyFirstFrame
  have ht := (hd.comp polyAfterFrame).comp polyAfterFrame
  have hp := ht.comp polyFirstFrame
  have hp' := ht'.comp polyFirstFrame
  have ha := poly_timing hs hj hk
  have ha' := poly_timing hs hj' hk'
  have he := polyNatEq hj hj'
  have hself := IsPolyTime.combine Bool.and he (polyNatEq hk hk')
  have hconf := polyNotB (IsPolyTime.combine Bool.or he
    (poly_intersects (ht.comp polyAfterFrame) (ht'.comp polyAfterFrame)))
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or
      (IsPolyTime.combine Bool.or
        (IsPolyTime.combine Bool.or
          (IsPolyTime.combine Bool.or hself hconf) (hp.comp polyIsEmpty)) (hp'.comp polyIsEmpty))
      (polyNotB (polyNatLt ha' (polyEncodeAdd ha hp))))
    (polyNotB (polyNatLt ha (polyEncodeAdd ha' hp')))

-- The outer scan supplies one task. The inner scan compares it with every task in the instance.
private def checkPairs (c j k task : Bits) : Bool :=
  allTasks pairOK
    (pack (afterFrame (afterFrame c)) (pack j (pack k task)))
    (firstFrame (afterFrame c)) (firstFrame c)

private theorem poly_checkPairs :
    IsPolyTime fun s => checkPairs (firstFrame s) (firstFrame (afterFrame s))
      (firstFrame (afterFrame (afterFrame s))) (afterFrame (afterFrame (afterFrame s))) := by
  have hc := polyFirstFrame
  have hj := polyAfterFrame.comp polyFirstFrame
  have hk := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ht := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  exact poly_allTasks poly_pairOK
    (polyPack ((hc.comp polyAfterFrame).comp polyAfterFrame) (polyPack hj (polyPack hk ht)))
    ((hc.comp polyAfterFrame).comp polyFirstFrame) (hc.comp polyFirstFrame)

private def jobOK (ids job : Bits) : Bool :=
  !job.isEmpty && covers ids job

private theorem poly_jobOK : IsPolyTime fun s => jobOK (firstFrame s) (afterFrame s) :=
  IsPolyTime.combine Bool.and (polyNotB (polyAfterFrame.comp polyIsEmpty))
    (poly_covers polyFirstFrame polyAfterFrame)

private def check (x ids starts : Bits) : Bool :=
  let m := firstFrame x
  let jobs := firstFrame (afterFrame x)
  let deadline := afterFrame (afterFrame x)
  frameCountEq (encodeNat 3) jobs && covers ids jobs && allF jobOK ids jobs &&
    allTasks taskOK (pack m (pack deadline starts)) ids jobs &&
    allTasks checkPairs (pack jobs (pack ids starts)) ids jobs

private theorem poly_check {x ids starts : Bits → Bits} (hx : IsPolyTime x)
    (hi : IsPolyTime ids) (hs : IsPolyTime starts) :
    IsPolyTime fun s => check (x s) (ids s) (starts s) := by
  have hm := hx.comp polyFirstFrame
  have hj := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hd := (hx.comp polyAfterFrame).comp polyAfterFrame
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and (polyFrameCountEq (polyConst (encodeNat 3)) hj)
          (poly_covers hi hj)) (polyAllF poly_jobOK hi hj))
      (poly_allTasks poly_taskOK (polyPack hm (polyPack hd hs)) hi hj))
    (poly_allTasks poly_checkPairs (polyPack hj (polyPack hi hs)) hi hj)

private theorem list_empty {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (h : bitDecode x = some xs) : x.isEmpty = xs.isEmpty := by
  cases xs with
  | nil => rw [ListChecks.eq_nil_of_bitDecode_eq_nil h]; rfl
  | cons a xs =>
    have hl := decoded_list_length_le h
    cases x <;> simp_all

private theorem jobOK_decode {ids job : Bits} {ns : List ℕ} {ts : List Task}
    (hi : bitDecode ids = some ns) (ht : bitDecode job = some ts) :
    jobOK ids job = true ↔ ts ≠ [] ∧ ∀ k < ts.length, k ∈ ns := by
  rw [jobOK, Bool.and_eq_true, list_empty ht, covers_decode hi ht]
  cases ts <;> simp

private theorem machineOK_decode {m machines : Bits} {ms : List ℕ}
    (hd : bitDecode machines = some ms) :
    machineOK m machines = true ↔ ms ≠ [] ∧ ∀ a ∈ ms, 1 ≤ a ∧ a ≤ decodeNat m := by
  have h (p : Bits) (a : ℕ) (hp : bitDecode p = some a) :
      (decide (0 < decodeNat p) && !decide (decodeNat m < decodeNat p)) =
        (decide (0 < a) && !decide (decodeNat m < a)) :=
    congrArg (fun k => decide (0 < k) && !decide (decodeNat m < k)) (Option.some.inj hp)
  rw [machineOK, list_empty hd, allF_decode hd h]
  cases ms <;> simp [List.all_eq_true, Nat.succ_le_iff]

private theorem intersects_decode {a b : Bits} {as bs : List ℕ}
    (ha : bitDecode a = some as) (hb : bitDecode b = some bs) :
    intersects a b = true ↔ ∃ m ∈ as, m ∈ bs := by
  rw [intersects, anyF_decode ha (Q := fun n => decide (n ∈ bs))]
  · simp [List.any_eq_true]
  · intro p n hp
    apply Bool.eq_iff_iff.mpr
    rw [natMemRaw_eq hb, List.contains_iff_mem, decide_eq_true_eq]
    change some (decodeNat p) = some n at hp
    rw [Option.some.inj hp]

private def readSchedule {i : MPMJobShopInstance} (starts : Bits) (t : Operation i) : ℕ :=
  decodeNat (timing starts (encodeNat t.1.val) (encodeNat t.2.val))

private theorem timing_eq {i : MPMJobShopInstance} {t : Operation i} {j k : Bits}
    (hj : decodeNat j = t.1.val) (hk : decodeNat k = t.2.val) (s : Bits) :
    decodeNat (timing s j k) = readSchedule s t := by
  simp [timing, readSchedule, frameAt, decode_encodeNat, hj, hk]

private theorem task_fields {i : MPMJobShopInstance} {t : Operation i} {task : Bits}
    (h : bitDecode task = some ((i.2.1.get t.1).get t.2)) :
    decodeNat (firstFrame task) = opLength i t ∧
      bitDecode (afterFrame task) = some (eligible i t) := by
  generalize he : (i.2.1.get t.1).get t.2 = v at h
  obtain ⟨p, ms⟩ := v
  obtain ⟨hp, hm⟩ := decode_pair_fields h
  have hp' : decodeNat (firstFrame task) = p := Option.some.inj hp
  unfold opLength eligible
  rw [he]
  exact ⟨hp', hm⟩

private def ValidMachines (i : MPMJobShopInstance) (t : Operation i) : Prop :=
  eligible i t ≠ [] ∧ ∀ a ∈ eligible i t, 1 ≤ a ∧ a ≤ i.1

private theorem taskOK_decode {i : MPMJobShopInstance} {t : Operation i}
    {m d s j k task : Bits} (hm : decodeNat m = i.1) (hd : decodeNat d = i.2.2)
    (hj : decodeNat j = t.1.val) (hk : decodeNat k = t.2.val)
    (ht : bitDecode task = some ((i.2.1.get t.1).get t.2)) :
    taskOK (pack m (pack d s)) j k task = true ↔
      ValidMachines i t ∧ readSchedule s t + opLength i t ≤ i.2.2 := by
  obtain ⟨hp, hs⟩ := task_fields ht
  simp only [taskOK, first_pack, after_pack, Bool.and_eq_true, addBits, decode_encodeNat,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, machineOK_decode hs, hp,
    timing_eq hj hk, hd, hm, ValidMachines]

private theorem task_eq_iff {i : MPMJobShopInstance} (t u : Operation i) :
    t = u ↔ t.1.val = u.1.val ∧ t.2.val = u.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rcases t with ⟨j, k⟩
    rcases u with ⟨j', k'⟩
    rintro ⟨hj, hk⟩
    have he : j = j' := Fin.ext hj
    subst j'
    rw [show k = k' from Fin.ext hk]

private theorem pairOK_decode {i : MPMJobShopInstance} {t u : Operation i}
    {s j k task j' k' task' : Bits}
    (hj : decodeNat j = t.1.val) (hk : decodeNat k = t.2.val)
    (hj' : decodeNat j' = u.1.val) (hk' : decodeNat k' = u.2.val)
    (ht : bitDecode task = some ((i.2.1.get t.1).get t.2))
    (hu : bitDecode task' = some ((i.2.1.get u.1).get u.2)) :
    pairOK (pack s (pack j (pack k task))) j' k' task' = true ↔
      (t ≠ u → ((∃ a ∈ eligible i t, a ∈ eligible i u) ∨ t.1 = u.1) →
        0 < opLength i t → 0 < opLength i u →
        readSchedule s t + opLength i t ≤ readSchedule s u ∨
          readSchedule s u + opLength i u ≤ readSchedule s t) := by
  classical
  obtain ⟨hp, ha⟩ := task_fields ht
  obtain ⟨hp', ha'⟩ := task_fields hu
  have hz (p : Bits) : p.isEmpty = true ↔ decodeNat p = 0 := by
    rw [decodeNat_eq_zero_iff]
    cases p <;> simp
  have hjob : t.1.val = u.1.val ↔ t.1 = u.1 := ⟨Fin.ext, congrArg Fin.val⟩
  have hconf : (!(decide (t.1.val = u.1.val) ||
      intersects (afterFrame task) (afterFrame task'))) = true ↔
      ¬ ((∃ a ∈ eligible i t, a ∈ eligible i u) ∨ t.1 = u.1) := by
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.or_eq_true, decide_eq_true_eq,
      hjob, intersects_decode ha ha', or_comm]
  simp only [pairOK, first_pack, after_pack, Bool.or_eq_true, Bool.and_eq_true,
    hz, hp, hp', addBits, decode_encodeNat, timing_eq hj hk, timing_eq hj' hk',
    hj, hk, hj', hk', hconf, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq, ← task_eq_iff t u, Nat.pos_iff_ne_zero]
  by_cases hself : t = u <;>
    by_cases hshared : (∃ a ∈ eligible i t, a ∈ eligible i u) ∨ t.1 = u.1 <;>
    by_cases hzero : opLength i t = 0 <;>
    by_cases hzero' : opLength i u = 0 <;>
    simp [hself, hshared, hzero, hzero']

private theorem allTaskPairs_decode {i : MPMJobShopInstance} {jobs ids s : Bits} {ns : List ℕ}
    (hi : bitDecode ids = some ns) (hj : bitDecode jobs = some i.2.1)
    (hjobs : ∀ j < i.2.1.length, j ∈ ns)
    (htasks : ∀ job ∈ i.2.1, ∀ k < job.length, k ∈ ns) :
    allTasks checkPairs (pack jobs (pack ids s)) ids jobs = true ↔
      IsMPTOpenShopSchedule i (readSchedule s) := by
  unfold IsMPTOpenShopSchedule
  apply allTasks_decode hi hj hjobs htasks
  intro j hja k hka
  simp only [checkPairs, first_pack, after_pack]
  have ht := frameAt_decode (frameAt_decode hj hja) hka
  apply allTasks_decode hi hj hjobs htasks
  intro j' hjb k' hkb
  have hu := frameAt_decode (frameAt_decode hj hjb) hkb
  exact pairOK_decode (hj := rfl) (hk := rfl) (hj' := rfl) (hk' := rfl) ht hu

private theorem wellFormed_iff {i : MPMJobShopInstance} :
    WellFormed i ↔ i.2.1.length = 3 ∧ (∀ job ∈ i.2.1, job ≠ []) ∧
      ∀ t, ValidMachines i t := by
  constructor
  · rintro ⟨⟨_, hn, hm, hr⟩, hl⟩
    refine ⟨hl, hn, ?_⟩
    intro ⟨j, k⟩
    exact ⟨hm _ (List.get_mem _ _) _ (List.get_mem _ _),
      hr _ (List.get_mem _ _) _ (List.get_mem _ _)⟩
  · rintro ⟨hl, hn, h⟩
    have ht job (hj : job ∈ i.2.1) task (hk : task ∈ job) :
        task.2 ≠ [] ∧ ∀ a ∈ task.2, 1 ≤ a ∧ a ≤ i.1 := by
      obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hj
      obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hk
      exact h ⟨⟨j, hj'⟩, ⟨k, hk'⟩⟩
    exact ⟨⟨rfl, hn, fun j hj t ht' => (ht j hj t ht').1,
      fun j hj t ht' => (ht j hj t ht').2⟩, hl⟩

private theorem check_decode {x ids : Bits} {i : MPMJobShopInstance} {ns : List ℕ}
    (hx : bitDecode x = some i) (hi : bitDecode ids = some ns) (s : Bits) :
    check x ids s = true ↔
      WellFormed i ∧ (∀ j < i.2.1.length, j ∈ ns) ∧
      (∀ job ∈ i.2.1, ∀ k < job.length, k ∈ ns) ∧
      IsMPTOpenShopSchedule i (readSchedule s) ∧
        ∀ t, readSchedule s t + opLength i t ≤ i.2.2 := by
  rcases i with ⟨m, jobs, d⟩
  obtain ⟨hm, hr⟩ := decode_pair_fields hx
  obtain ⟨hj, hd⟩ := decode_pair_fields hr
  have hm' : decodeNat (firstFrame x) = m := Option.some.inj hm
  have hd' : decodeNat (afterFrame (afterFrame x)) = d := Option.some.inj hd
  let rawJobs := firstFrame (afterFrame x)
  change check x ids s = true ↔
    WellFormed (m, jobs, d) ∧ (∀ j < jobs.length, j ∈ ns) ∧
      (∀ job ∈ jobs, ∀ k < job.length, k ∈ ns) ∧
      IsMPTOpenShopSchedule (m, jobs, d) (readSchedule s) ∧
        ∀ t, readSchedule s t + opLength (m, jobs, d) t ≤ d
  have hJob b job (hb : bitDecode b = some job) :
      jobOK ids b = decide (job ≠ [] ∧ ∀ k < (job : List Task).length, k ∈ ns) :=
    Bool.eq_iff_iff.mpr (by simpa using jobOK_decode hi hb)
  have hEach (hjc : ∀ j < jobs.length, j ∈ ns)
      (htc : ∀ job ∈ jobs, ∀ k < job.length, k ∈ ns) :
      allTasks taskOK (pack (firstFrame x) (pack (afterFrame (afterFrame x)) s)) ids rawJobs =
        true ↔ ∀ t : Operation (m, jobs, d),
          ValidMachines (m, jobs, d) t ∧ readSchedule s t + opLength (m, jobs, d) t ≤ d := by
    apply allTasks_decode hi hj hjc htc
    intro j hj' k hk
    exact taskOK_decode hm' hd' rfl rfl (frameAt_decode (frameAt_decode hj hj') hk)
  have hAllJobs := allF_decode (P := jobOK) hj hJob
  simp only [check, Bool.and_eq_true,
    frameCountEq_decode hj, decode_encodeNat, decide_eq_true_eq, covers_decode hi hj,
    hAllJobs, List.all_eq_true, wellFormed_iff]
  change (((jobs.length = 3 ∧ (∀ j < jobs.length, j ∈ ns)) ∧
    (∀ job ∈ jobs, job ≠ [] ∧ ∀ k < job.length, k ∈ ns)) ∧ _) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨⟨⟨h3, hc⟩, hjc⟩, he⟩, hp⟩
    have htc job hj' := (hjc job hj').2
    have ht := (hEach hc htc).mp he
    exact ⟨⟨h3, fun job hj' => (hjc job hj').1, fun t => (ht t).1⟩,
      hc, htc, (allTaskPairs_decode hi hj hc htc).mp hp, fun t => (ht t).2⟩
  · rintro ⟨⟨h3, hn, hm⟩, hc, htc, hp, htime⟩
    exact ⟨⟨⟨⟨h3, hc⟩, fun job hj' => ⟨hn job hj', htc job hj'⟩⟩,
      (hEach hc htc).mpr (fun t => ⟨hm t, htime t⟩)⟩,
      (allTaskPairs_decode hi hj hc htc).mpr hp⟩

private def scheduleRows (i : MPMJobShopInstance) (σ : Operation i → ℕ) : List (List ℕ) :=
  List.ofFn fun j => List.ofFn fun k => σ ⟨j, k⟩

private theorem readSchedule_encode {i : MPMJobShopInstance} (σ : Operation i → ℕ) :
    readSchedule (bitEncode (scheduleRows i σ)) = σ := by
  funext ⟨j, k⟩
  have hj : decodeNat (encodeNat j.val) < (scheduleRows i σ).length := by
    simp [decode_encodeNat, scheduleRows]
  have h1 := frameAt_decode (bitDecode_bitEncode (scheduleRows i σ)) hj
  have hr : (scheduleRows i σ)[decodeNat (encodeNat j.val)] =
      List.ofFn (fun k => σ ⟨j, k⟩) := by
    simp [scheduleRows, decode_encodeNat]
  rw [hr] at h1
  have hk : decodeNat (encodeNat k.val) <
      (List.ofFn (fun k => σ ⟨j, k⟩)).length := by
    simp [decode_encodeNat]
  have h2 := frameAt_decode h1 hk
  change some (readSchedule (bitEncode (scheduleRows i σ)) ⟨j, k⟩) = _ at h2
  simpa [decode_encodeNat] using Option.some.inj h2

private theorem raw_bounds {x : Bits} {i : MPMJobShopInstance} (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length + 1 ∧
      (∀ l ∈ i.2.1, l.length ≤ x.length + 1) ∧ i.2.2.size ≤ x.length + 1 := by
  rcases i with ⟨m, jobs, d⟩
  obtain ⟨_, r, rfl, _, hr⟩ := decoded_pair_parts hx
  obtain ⟨rawJobs, rawD, rfl, hj, hd⟩ := decoded_pair_parts hr
  have hlen := decoded_list_length_le hj
  have hd' : decodeNat rawD = d := Option.some.inj hd
  have hsize := Cslib.Complexity.FramedCNF.length_normalizeNat_le rawD
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hd',
    BinaryNatEncoding.length_encodeNat] at hsize
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, ?_, by omega⟩
  intro job hj'
  have hsum := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hj
  have hjob := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hj')
  omega

private theorem certificate_length {i : MPMJobShopInstance} (σ : Operation i → ℕ)
    (hs : ∀ t, σ t + opLength i t ≤ i.2.2) (h3 : i.2.1.length = 3) (n : ℕ)
    (hl : ∀ row ∈ i.2.1, row.length ≤ n) (hd : i.2.2.size ≤ n) :
    (bitEncode ((List.range n, scheduleRows i σ) : Certificate)).length ≤
      8 * (n * (2 * n + 1)) + 4 := by
  have hids := bounded_nat_list_encode_length_le (List.range n) n (by simp)
    (fun a ha => List.mem_range.mp ha)
  have hrows : (bitEncode (scheduleRows i σ)).length ≤
      3 * (2 * (n * (2 * n + 1)) + 1) := by
    rw [← h3, ← show (scheduleRows i σ).length = i.2.1.length from List.length_ofFn]
    refine length_bitEncode_list_le (m := n * (2 * n + 1)) ?_
    intro row hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    refine (list_nat_encode_length_le _ n ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro s hs'
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs'
      exact (Nat.size_le_size (Nat.le_trans (Nat.le_add_right _ _) (hs ⟨j, k⟩))).trans hd
    · rw [List.length_ofFn]
      exact hl _ (List.get_mem _ _)
  rw [length_bitEncode_prod]
  dsimp only
  omega

private theorem membership : multiprocessorTaskOpenShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable MPMJobShopInstance := polyDecodable_prod hn (polyDecodable_prod
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hl))) hn)
  have hc : PolyDecodable Certificate := polyDecodable_prod hl (polyDecodable_list hl)
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopThreeJobsFeasible i)
    (check := fun i c => WellFormed i ∧ (∀ j < i.2.1.length, j ∈ c.1) ∧
      (∀ job ∈ i.2.1, ∀ k < job.length, k ∈ c.1) ∧
      IsMPTOpenShopSchedule i (readSchedule (bitEncode c.2)) ∧
        ∀ t, readSchedule (bitEncode c.2) t + opLength i t ≤ i.2.2)
    hi hc (Polynomial.C 8 * ((Polynomial.X + 1) * (Polynomial.C 2 * (Polynomial.X + 1) + 1)) +
      Polynomial.C 4) (fun x => ?_) ?_ ?_ ?_
  · cases hx : bitDecode (α := MPMJobShopInstance) x <;>
      simp [multiprocessorTaskOpenShopThreeJobsDec, hx]
  · -- Only the schedule reader uses the canonical encoding of a field.
    obtain ⟨C, hC, he⟩ := polyCanonical_list (polyCanonical_list polyCanonical_nat)
    refine ⟨_, poly_check polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp hC), ?_⟩
    intro s p h
    obtain ⟨hx, hw⟩ := decode_pair_fields h
    obtain ⟨hi, hr⟩ := decode_pair_fields hw
    simp only [Function.comp_apply, he _ _ hr]
    exact check_decode hx hi _
  · rintro i c ⟨hf, _, _, hs, ht⟩
    exact ⟨hf, readSchedule (bitEncode c.2), hs, ht⟩
  · rintro x i hx ⟨hf, σ, hs, hd⟩
    obtain ⟨hj, ht, hbits⟩ := raw_bounds hx
    let n := x.length + 1
    refine ⟨(List.range n, scheduleRows i σ), ?_, by
      simpa [n] using certificate_length σ hd hf.2 n ht hbits⟩
    dsimp only
    rw [readSchedule_encode σ]
    exact ⟨hf, fun j h => List.mem_range.mpr (h.trans_le hj),
      fun job hm k h => List.mem_range.mpr (h.trans_le (ht job hm)), hs, hd⟩

end Helpers

/-- **MULTIPROCESSOR-TASK OPEN SHOP OMPT|n=3|Cmax belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopThreeJobs_mem_NP :
    multiprocessorTaskOpenShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  exact membership

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobs
