/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Pairwise

/-!
# Multipurpose parallel machines with a makespan bound: membership in NP

One entry per job gives a positive tag, a machine and both endpoints of the processing
interval. Strictly increasing tags distinguish even identical jobs. A shifted comparison
checks this order, so a double loop over entries can skip self-comparisons by tag.
The verifier compares binary machine numbers and times without enumerating either range.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespan

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible)
open MultipurposeParallelTwoMachinesMakespan (MultipurposeParallelTwoMachinesMakespanFeasible)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Entry := ℕ × ℕ × ℕ × ℕ
private abbrev Job := List (ℕ × List ℕ)
private def marker : Entry := (0, 0, 0, 0)

private def step (p q : Entry) : Bool := decide (q.1 = 0) || decide (p.1 < q.1)

private def ordered (p : Entry) (c : List Entry) : Bool :=
  c.all (fun e => decide (0 < e.1)) &&
    ((p :: c).zip (c ++ [marker])).all fun t => step t.1 t.2

private theorem ordered_iff (p : Entry) (c : List Entry) :
    ordered p c = true ↔ (p :: c).Pairwise (fun a b => a.1 < b.1) := by
  induction c generalizing p with
  | nil => simp [ordered, step, marker]
  | cons e c ih =>
    have h : ordered p (e :: c) = true ↔ p.1 < e.1 ∧ ordered e c = true := by
      simp only [ordered, List.all_cons, List.cons_append, List.zip_cons_cons, step,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      grind
    rw [h, ih, List.pairwise_cons (a := p)]
    constructor
    · rintro ⟨hp, ht⟩
      refine ⟨?_, ht⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact hp.trans ((List.pairwise_cons.mp ht).1 q hq)
    · exact fun h => ⟨h.1 e List.mem_cons_self, h.2⟩

private def compatible (e f : Entry) : Bool :=
  decide (e.1 = f.1) || !decide (e.2.1 = f.2.1) ||
    decide (e.2.2.1 = e.2.2.2) || decide (f.2.2.1 = f.2.2.2) ||
    !decide (f.2.2.1 < e.2.2.2) || !decide (e.2.2.1 < f.2.2.2)

private theorem compatible_iff (e f : Entry) : compatible e f = true ↔
    (e.1 ≠ f.1 → e.2.1 = f.2.1 → e.2.2.1 ≠ e.2.2.2 → f.2.2.1 ≠ f.2.2.2 →
      e.2.2.2 ≤ f.2.2.1 ∨ f.2.2.2 ≤ e.2.2.1) := by
  simp [compatible]
  grind

private def jobOK (m k : ℕ) (job : Job) (e : Entry) : Bool :=
  decide (job.length = 1) && job.all fun o =>
    (o.2.all fun a => decide (0 < a) && !decide (m < a)) &&
    (o.2.any fun a => decide (a = e.2.1)) &&
    decide (e.2.2.1 + o.1 = e.2.2.2) && !decide (k < e.2.2.2)

private theorem jobOK_iff (m k : ℕ) (job : Job) (e : Entry) :
    jobOK m k job e = true ↔ job.length = 1 ∧ ∀ o ∈ job,
      (∀ a ∈ o.2, 1 ≤ a ∧ a ≤ m) ∧ e.2.1 ∈ o.2 ∧
      e.2.2.1 + o.1 = e.2.2.2 ∧ e.2.2.2 ≤ k := by
  simp [jobOK, List.all_eq_true, List.any_eq_true, and_assoc, Nat.succ_le_iff]

private def check (i : MPMJobShopInstance) (c : List Entry) : Bool :=
  decide (0 < i.1) && (decide (i.2.1.length = c.length) &&
    (i.2.1.zip c).all fun p => jobOK i.1 i.2.2 p.1 p.2) &&
    ordered marker c && c.all fun e => c.all (compatible e)

private theorem sound {i : MPMJobShopInstance} {c : List Entry} (h : check i c = true) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesMakespanFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ordered_iff,
    compatible_iff] at h
  obtain ⟨⟨⟨hm, hl, hj⟩, ho⟩, hc⟩ := h
  let get (j : Fin i.2.1.length) := c.get (j.cast hl)
  have rows (j : Fin i.2.1.length) := by
    have hj' := List.forall_mem_iff_getElem.mp hj j.val (by simp [← hl])
    rw [List.getElem_zip] at hj'
    exact (jobOK_iff i.1 i.2.2 (i.2.1.get j) (get j)).mp hj'
  have one : ∀ job ∈ i.2.1, job.length = 1 :=
    List.forall_mem_iff_get.mpr fun j => (rows j).1
  have row (t : Operation i) := (rows t.1).2 _ (List.get_mem _ t.2)
  refine ⟨⟨⟨rfl, fun l hl' => List.ne_nil_of_length_pos (by rw [one l hl']; decide),
    ?_, ?_⟩, hm, one⟩, fun t => (get t.1).2.1, fun t => (get t.1).2.2.1,
    ⟨fun t => (row t).2.1, ?_, ?_⟩, ?_⟩
  · rw [List.forall_mem_iff_get]
    exact fun j o hmem => List.ne_nil_of_mem ((rows j).2 o hmem).2.1
  · rw [List.forall_mem_iff_get]
    exact fun j o hmem => ((rows j).2 o hmem).1
  · intro t u hne he ht hu
    have hd : t.1 ≠ u.1 := by
      obtain ⟨j, a⟩ := t
      obtain ⟨l, b⟩ := u
      change j ≠ l
      rintro rfl
      have hlen := (rows j).1
      exact hne (by rw [show a = b from Fin.ext (by omega)])
    have htag : (get t.1).1 ≠ (get u.1).1 := by
      have hs := (List.pairwise_cons.mp ho).2
      rcases lt_or_gt_of_ne hd with hlt | hgt
      · exact Nat.ne_of_lt (hs.rel_get_of_lt (a := t.1.cast hl) (b := u.1.cast hl) hlt)
      · exact Nat.ne_of_gt (hs.rel_get_of_lt (a := u.1.cast hl) (b := t.1.cast hl) hgt)
    have et : (get t.1).2.2.1 + opLength i t = (get t.1).2.2.2 := (row t).2.2.1
    have eu : (get u.1).2.2.1 + opLength i u = (get u.1).2.2.2 := (row u).2.2.1
    rw [et, eu]
    exact hc (get t.1) (List.get_mem _ _) (get u.1) (List.get_mem _ _) htag he
      (by omega) (by omega)
  · intro j a b hab
    have := (rows j).1
    omega
  · intro t
    exact (row t).2.2.1.le.trans (row t).2.2.2

private def onlyOp {i : MPMJobShopInstance} (h : WellFormed i) (j : Fin i.2.1.length) :
    Operation i := ⟨j, 0, by rw [h.2.2 _ (List.get_mem _ _)]; decide⟩

private def recordOf {i : MPMJobShopInstance} (h : WellFormed i) (a s : Operation i → ℕ)
    (j : Fin i.2.1.length) : Entry :=
  let t := onlyOp h j
  (j.val + 1, a t, s t, s t + opLength i t)

private theorem complete {i : MPMJobShopInstance} (h : WellFormed i) {a s : Operation i → ℕ}
    (hs : MultiPurposeJobShopThreeJobs.IsMPMJobShopSchedule i a s)
    (hk : ∀ t, s t + opLength i t ≤ i.2.2) : check i (List.ofFn (recordOf h a s)) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ordered_iff,
    compatible_iff, List.length_ofFn]
  refine ⟨⟨⟨h.2.1, trivial, ?_⟩, ?_⟩, ?_⟩
  · rw [List.forall_mem_iff_getElem]
    intro n hn
    rw [List.getElem_zip, List.getElem_ofFn, jobOK_iff]
    have hj : n < i.2.1.length := by simpa using hn
    let j : Fin i.2.1.length := ⟨n, hj⟩
    have hone := h.2.2 _ (List.get_mem i.2.1 j)
    refine ⟨hone, fun o ho => ?_⟩
    have he : o = (i.2.1.get j).get (onlyOp h j).2 := by
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp (show o ∈ i.2.1.get j from ho)
      congr 1
      exact Fin.ext (by omega)
    refine ⟨h.1.2.2.2 _ (List.get_mem _ j) _ ho, ?_⟩
    rw [he]
    exact ⟨hs.1 (onlyOp h j), rfl, hk (onlyOp h j)⟩
  · rw [List.pairwise_cons]
    constructor
    · intro e he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      exact Nat.succ_pos _
    · apply List.pairwise_iff_getElem.mpr
      intro n m hn hm hnm
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact Nat.succ_lt_succ hnm
  · intro e he f hf
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hf
    simp only [recordOf]
    intro hne heq hj hl
    apply hs.2.1 _ _ _ heq (by omega) (by omega)
    exact fun he => hne (congrArg (fun t : Operation i => t.1.val + 1) he)

/-! ### Reading the certificate directly from frames -/

private abbrev Bits := List Bool

private def entry (w : Bits) : Entry :=
  (decodeNat (firstFrame w), decodeNat (firstFrame (afterFrame w)),
    decodeNat (firstFrame (afterFrame (afterFrame w))),
    decodeNat (afterFrame (afterFrame (afterFrame w))))

private theorem entry_eq {w : Bits} {e : Entry} (hw : bitDecode w = some e) : entry w = e := by
  obtain ⟨a, b, c, d⟩ := e
  obtain ⟨ha, h⟩ := decode_pair_fields hw
  obtain ⟨hb, h⟩ := decode_pair_fields h
  obtain ⟨hc, hd⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Prod.ext (Option.some.inj hb)
    (Prod.ext (Option.some.inj hc) (Option.some.inj hd)))

-- The full mask selects both summands. Normalizing the three fields makes the test
-- work also for inputs that decode but are not the canonical encoding of their value.
open Cslib.Complexity FramedCNF Karp in
private def endpoints (start duration finish : Bits) : Bool :=
  SSVerify.ssCheck (delimit (normalizeNat finish) ++
    (delimit (normalizeNat start) ++ delimit (normalizeNat duration))) [true, true]

open Cslib.Complexity FramedCNF Karp in
private theorem endpoints_eq (u p v : Bits) :
    endpoints u p v = decide (decodeNat u + decodeNat p = decodeNat v) := by
  rw [Bool.eq_iff_iff, endpoints]
  simp only [normalizeNat_eq_encode_decode]
  have h := SSVerify.ssCheck_encode [decodeNat u, decodeNat p] (decodeNat v) [true, true]
  simpa [encodeSS, SSVerify.pick] using h

private def opRaw (ctx op : Bits) : Bool :=
  let x := firstFrame ctx
  let w := afterFrame ctx
  let times := afterFrame (afterFrame w)
  allF (fun m a => decide (0 < decodeNat a) && !decide (decodeNat m < decodeNat a))
      (firstFrame x) (afterFrame op) &&
    anyF (fun b a => decide (decodeNat a = decodeNat b))
      (firstFrame (afterFrame w)) (afterFrame op) &&
    endpoints (firstFrame times) (firstFrame op) (afterFrame times) &&
    !decide (decodeNat (afterFrame (afterFrame x)) < decodeNat (afterFrame times))

private def jobRaw (x job w : Bits) : Bool :=
  frameCountEq [true] job && allF opRaw (delimit x ++ w) job

private def orderRaw (w : Bits) : Bool :=
  allF (fun _ b => decide (0 < (entry b).1)) [] w &&
    all2 (fun _ p q => step (entry p) (entry q)) [] (delimit (bitEncode marker) ++ w)
      (w ++ delimit (bitEncode marker))

private def checkRaw (x w : Bits) : Bool :=
  decide (0 < decodeNat (firstFrame x)) && all2 jobRaw x (firstFrame (afterFrame x)) w &&
    orderRaw w && allF (fun c b => allF (fun p q => compatible (entry p) (entry q)) b c) w w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := MPMJobShopInstance) q.1).isSome &&
    (bitDecode (α := List Entry) q.2).isSome && checkRaw q.1 q.2

private theorem jobRaw_eq {x job w : Bits} {m k : ℕ} {jobs : List Job} {j : Job} {e : Entry}
    (hx : bitDecode x = some (m, jobs, k)) (hj : bitDecode job = some j)
    (hw : bitDecode w = some e) : jobRaw x job w = jobOK m k j e := by
  obtain ⟨hm, h⟩ := decode_pair_fields hx
  obtain ⟨-, hk⟩ := decode_pair_fields h
  have hm' : decodeNat (firstFrame x) = m := Option.some.inj hm
  have hk' : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hk
  rw [jobRaw, jobOK, frameCountEq_decode hj, show decodeNat [true] = 1 from rfl, ← entry_eq hw]
  congr 1
  apply allF_decode hj
  rintro b ⟨p, l⟩ hb
  obtain ⟨hp, hl⟩ := decode_pair_fields hb
  have hp' : decodeNat (firstFrame b) = p := Option.some.inj hp
  simp only [opRaw, firstFrame_delimit, afterFrame_delimit, endpoints_eq, hp', hk', entry]
  rw [allF_decode (Q := fun a => decide (0 < a) && !decide (m < a)) hl (fun d a hd => by
    rw [hm', show decodeNat d = a from Option.some.inj hd]),
    anyF_decode (Q := fun a => decide (a = decodeNat (firstFrame (afterFrame w)))) hl
      (fun d a hd => by rw [show decodeNat d = a from Option.some.inj hd])]
  rfl

private theorem append_marker {w : Bits} {c : List Entry} (h : bitDecode w = some c) :
    bitDecode (w ++ delimit (bitEncode marker)) = some (c ++ [marker]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some c at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have he : w ++ delimit (bitEncode marker) =
      ((bs ++ [bitEncode marker]).map delimit).flatten := by
    simp [blocks_decode_sound hb]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [he, undelimitBlocks_flatten_delimit]
  simp [List.mapM_append, hm]

private theorem orderRaw_eq {w : Bits} {c : List Entry} (hw : bitDecode w = some c) :
    orderRaw w = ordered marker c := by
  have hpre : bitDecode (delimit (bitEncode marker) ++ w) = some (marker :: c) := by
    simp [decode_list_delimit, hw]
  rw [orderRaw, ordered, allF_decode (Q := fun e => decide (0 < e.1)) hw
    (fun _ _ h => by rw [entry_eq h]), all2_decode (Q := step) hpre (append_marker hw)
    (fun _ _ _ _ hp hq => by rw [entry_eq hp, entry_eq hq])]
  simp

private theorem verify_eq {x w : Bits} {i : MPMJobShopInstance} {c : List Entry}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  obtain ⟨m, jobs, k⟩ := i
  obtain ⟨hm, h⟩ := decode_pair_fields hx
  obtain ⟨hj, -⟩ := decode_pair_fields h
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, check]
  rw [show decodeNat (firstFrame x) = m from Option.some.inj hm,
    all2_decode (Q := jobOK m k) hj hw (fun _ _ _ _ h₁ h₂ => jobRaw_eq hx h₁ h₂),
    orderRaw_eq hw, allF_decode (Q := fun e => c.all (compatible e)) hw (fun _ e he => by
      rw [allF_decode (Q := compatible e) hw (fun _ _ hf => by rw [entry_eq he, entry_eq hf])])]

/-! ### Polynomial time on all bit strings, including malformed inputs -/

private theorem polyOp : IsPolyTime fun z => opRaw (firstFrame z) (afterFrame z) := by
  have x := polyFirstFrame.comp polyFirstFrame
  have w := polyFirstFrame.comp polyAfterFrame
  have times := (w.comp polyAfterFrame).comp polyAfterFrame
  have machines := polyAfterFrame.comp polyAfterFrame
  have rangeCheck := polyAllF
    (P := fun m a => decide (0 < decodeNat a) && !decide (decodeNat m < decodeNat a))
    (combine Bool.and (polyNatLt (polyConst []) polyAfterFrame)
      (polyNotB (polyNatLt polyFirstFrame polyAfterFrame))) (x.comp polyFirstFrame) machines
  have contains := polyAnyF (P := fun b a => decide (decodeNat a = decodeNat b))
    (polyNatEq polyAfterFrame polyFirstFrame) ((w.comp polyAfterFrame).comp polyFirstFrame) machines
  have norm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have numbers := polyPack ((times.comp polyAfterFrame).comp norm)
    (polyPack ((times.comp polyFirstFrame).comp norm)
      (((polyAfterFrame.comp polyFirstFrame).comp norm).comp polyDelimit))
  have adds := (polyPair numbers (polyConst [true, true])).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and rangeCheck contains) adds)
    (polyNotB (polyNatLt ((x.comp polyAfterFrame).comp polyAfterFrame) (times.comp polyAfterFrame)))

private theorem polyJob : IsPolyTime fun z => jobRaw (firstFrame z) (firstFrame (afterFrame z))
    (afterFrame (afterFrame z)) := by
  have j := polyAfterFrame.comp polyFirstFrame
  exact combine Bool.and (polyFrameCountEq (polyConst [true]) j)
    (polyAllF (P := opRaw) polyOp (polyPack polyFirstFrame (polyAfterFrame.comp polyAfterFrame)) j)

private theorem polyOrder {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime fun z => orderRaw (w z) := by
  have tag := polyAfterFrame.comp polyFirstFrame
  have pos := polyAllF (P := fun _ b => decide (0 < (entry b).1))
    (polyNatLt (polyConst []) tag) (polyConst []) hw
  have left := tag.comp polyFirstFrame
  have right := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have next := polyAll2 (P := fun _ p q => step (entry p) (entry q))
    (combine Bool.or (polyNatEq right (polyConst [])) (polyNatLt left right))
    (polyConst []) (polyPack (polyConst (bitEncode marker)) hw)
    (polyAppend hw (polyConst (delimit (bitEncode marker))))
  exact combine Bool.and pos next

private theorem polyCompatible : IsPolyTime fun z =>
    compatible (entry (firstFrame z)) (entry (afterFrame z)) := by
  have p := polyFirstFrame.comp polyAfterFrame
  have q := polyAfterFrame.comp polyAfterFrame
  have pt := p.comp polyAfterFrame
  have qt := q.comp polyAfterFrame
  have same := polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame)
  have diff := polyNotB (polyNatEq (p.comp polyFirstFrame) (q.comp polyFirstFrame))
  have ep := polyNatEq (pt.comp polyFirstFrame) (pt.comp polyAfterFrame)
  have eq := polyNatEq (qt.comp polyFirstFrame) (qt.comp polyAfterFrame)
  have pq := polyNotB (polyNatLt (qt.comp polyFirstFrame) (pt.comp polyAfterFrame))
  have qp := polyNotB (polyNatLt (pt.comp polyFirstFrame) (qt.comp polyAfterFrame))
  exact combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
    (combine Bool.or same diff) ep) eq) pq) qp

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have n := polyDecodable_nat
  have input : PolyDecodable MPMJobShopInstance :=
    polyDecodable_prod n (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod n (polyDecodable_list n)))) n)
  have cert : PolyDecodable (List Entry) :=
    polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n (polyDecodable_prod n n)))
  have rows := polyAll2 (P := jobRaw) polyJob x ((x.comp polyAfterFrame).comp polyFirstFrame) w
  have pairs := polyAllF (P := fun c b => allF (fun p q => compatible (entry p) (entry q)) b c)
    (polyAllF (P := fun p q => compatible (entry p) (entry q)) polyCompatible
      polyAfterFrame polyFirstFrame) w w
  have positive := polyNatLt (polyConst []) (x.comp polyFirstFrame)
  have raw := combine Bool.and
    (combine Bool.and (combine Bool.and positive rows) (polyOrder w)) pairs
  refine polyFromRaw (combine Bool.and (combine Bool.and (input _ x) (cert _ w)) raw) ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### The witness uses at most quadratically many bits -/

private theorem length_records (c : List Entry) (n : ℕ)
    (h : ∀ e ∈ c, e.1.size ≤ n ∧ e.2.1.size ≤ n ∧ e.2.2.1.size ≤ n ∧ e.2.2.2.size ≤ n) :
    (bitEncode c).length ≤ c.length * (14 * n + 7) := by
  induction c with
  | nil => exact Nat.zero_le _
  | cons e c ih =>
    have he := h e List.mem_cons_self
    have hc := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    change (delimit (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++
      (delimit (bitEncode e.2.2.1) ++ bitEncode e.2.2.2))) ++ bitEncode c).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem short {x : Bits} {i : MPMJobShopInstance} (hx : bitDecode x = some i)
    (h : WellFormed i) {a s : Operation i → ℕ} (ha : ∀ t, a t ∈ eligible i t)
    (hk : ∀ t, s t + opLength i t ≤ i.2.2) :
    (bitEncode (List.ofFn (recordOf h a s))).length ≤ x.length * (14 * (x.length + 1) + 7) := by
  have size (b : Bits) (v : ℕ) (hb : bitDecode b = some v) (hl : b.length ≤ x.length) :
      v.size ≤ x.length + 1 := by
    have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le b
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, show decodeNat b = v from Option.some.inj hb] at hn
    exact hn.trans (Nat.succ_le_succ hl)
  have hlen : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  obtain ⟨hm, hr⟩ := decode_pair_fields hx
  have machines := size _ _ hm (by have := length_frames x; omega)
  have bound := size _ _ (decode_pair_fields hr).2
    ((length_afterFrame_le _).trans (length_afterFrame_le _))
  refine (length_records _ (x.length + 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    let t := onlyOp h j
    have hm' := (h.1.2.2.2 _ (List.get_mem _ t.1) _ (List.get_mem _ t.2) _ (ha t)).2
    have htag : (j.val + 1).size ≤ j.val + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
    exact ⟨htag.trans (by omega), (Nat.size_le_size hm').trans machines,
      (Nat.size_le_size ((Nat.le_add_right _ _).trans (hk t))).trans bound,
      (Nat.size_le_size (hk t)).trans bound⟩
  · rwa [List.length_ofFn]

/-- **`PMPM||C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelMachinesMakespan_mem_NP :
    multipurposeParallelMachinesMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 14 * (Polynomial.X + 1) + Polynomial.C 7),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MPMJobShopInstance) x with
  | none => simp [multipurposeParallelMachinesMakespanDec, hx, verify]
  | some i =>
    simp only [multipurposeParallelMachinesMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨h, a, s, hs, hk⟩
      refine ⟨bitEncode (List.ofFn (recordOf h a s)), ?_, ?_⟩
      · simpa using short hx h hs.1 hk
      · rw [verify_eq hx (bitDecode_bitEncode _)]
        exact complete h hs hk
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Entry) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound ((verify_eq hx hw).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespan
