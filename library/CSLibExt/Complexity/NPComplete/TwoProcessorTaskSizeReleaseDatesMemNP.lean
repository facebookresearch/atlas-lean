/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDatesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# TWO-PROCESSOR TASKS WITH RELEASE DATES `P2|r_i;size_i|Cmax` belongs to NP

A certificate lists the size of every task and, for every task `j`, a record `(s_j, c_j, M_j)`:
its start time `s_j`, its completion time `c_j` and a list `M_j` of one bit per task. The check
`check i T` asks that

* `c_j = s_j + p_j`, `r_j ≤ s_j` and `c_j ≤ K` for every task `j`;
* the size listed for each task is its size, and is `1` or `2`;
* for every task `j`, bit `k` of `M_j` says whether `s_k ≤ s_j < c_k`, that is, whether task `k`
  runs at time `s_j`, and the sizes of the marked tasks sum to at most `2`.

The capacity needs checking only at the start times: if some tasks run at a time `t`, let `j` be
one of them with the latest start time; every task running at `t` started by `s_j` and is still
running at `s_j ≤ t`, so the tasks running at `t` all run at `s_j`. So a passing certificate gives a
feasible schedule (`check_sound`), and a feasible schedule gives a passing certificate
(`check_complete`) of at most `25 (|x| + 1)²` bits on an encoding `x`
(`length_certificateOf_le_of_decode`).

The verifier reads the instance and the certificate as raw bit strings, with the polynomial-time
loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`). The
SUBSET-SUM certificate check `Cslib.Complexity.Karp.SSVerify.ssCheck` does the arithmetic: it
checks `s_j + p_j = c_j` on the canonical binary forms of the three numbers
(`Cslib.Complexity.FramedCNF.normalizeNat`), and it checks that the sizes selected by `M_j` sum to
`0`, `1` or `2`. A passing raw check gives the check on the decoded instance and certificate
(`checkRaw_sound`), and on the encoding of a certificate the two agree (`checkRaw_encode`).

* `twoProcessorTaskSizeReleaseDates_mem_NP`: TWO-PROCESSOR TASKS WITH RELEASE DATES belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDates

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)
open Cslib.Complexity.FramedCNF (normalizeNat)

/-! ### The check on decoded instances -/

/-- The certificate: the size of every task, and for every task its start time, its completion
time and one bit per task. -/
private abbrev Certificate := List ℕ × List (ℕ × ℕ × List Bool)

/-- A task whose record `q` starts at `q.1` and completes at `q.2.1` runs at time `t`. -/
private def runsAt (t : ℕ) (q : ℕ × ℕ × List Bool) : Bool :=
  decide (q.1 ≤ t) && decide (t < q.2.1)

/-- The record `q` of a task `(p, size, r)` completes `p` after it starts, starts no earlier than
`r` and completes by `K`. -/
private def taskOk (K : ℕ) (task : ℕ × ℕ × ℕ) (q : ℕ × ℕ × List Bool) : Bool :=
  decide (q.1 + task.1 = q.2.1) && decide (task.2.2 ≤ q.1) && decide (q.2.1 ≤ K)

/-- The size `z` listed for a task is its size, and is `1` or `2`. -/
private def sizeOk (task : ℕ × ℕ × ℕ) (z : ℕ) : Bool :=
  decide (task.2.1 = z) && decide (1 ≤ z) && decide (z ≤ 2)

/-- The bits of the record `q` mark the tasks running at its start time, and the sizes `zs` of
the marked tasks sum to at most `2`. -/
private def probeOk (zs : List ℕ) (recs : List (ℕ × ℕ × List Bool)) (q : ℕ × ℕ × List Bool) :
    Bool :=
  (decide (q.2.2.length = recs.length) && (q.2.2.zip recs).all fun p => p.1 == runsAt q.1 p.2) &&
    decide ((pick zs q.2.2).sum ≤ 2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : TwoProcessorTaskSizeReleaseDatesInstance) (T : Certificate) : Bool :=
  (decide (i.1.length = T.2.length) && (i.1.zip T.2).all fun p => taskOk i.2 p.1 p.2) &&
    (decide (i.1.length = T.1.length) && (i.1.zip T.1).all fun p => sizeOk p.1 p.2) &&
    T.2.all (probeOk T.1 T.2)

private theorem zip_all_iff {α β : Type} {f : α → β → Bool} {as : List α} {bs : List β} :
    (decide (as.length = bs.length) && (as.zip bs).all fun p => f p.1 p.2) = true ↔
      as.length = bs.length ∧
        ∀ (k : ℕ) (h₁ : k < as.length) (h₂ : k < bs.length), f as[k] bs[k] = true := by
  have h := List.forall₂_iff_get (R := fun a b => f a b = true) (l₁ := as) (l₂ := bs)
  rw [List.forall₂_iff_zip] at h
  simp only [List.get_eq_getElem] at h
  rw [← h, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun hab => h _ hab⟩
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun p hp => h hp⟩

/-- The numbers selected by a mask, summed over the positions of the list. -/
private theorem sum_pick_eq (zs : List ℕ) (w : List Bool) :
    (pick zs w).sum = ∑ j ∈ Finset.range zs.length, if w.getD j false then zs.getD j 0 else 0 := by
  induction zs generalizing w with
  | nil => rfl
  | cons a zs ih =>
    rw [Cslib.Complexity.Karp.SSVerify.sum_pick_cons, ih, List.length_cons,
      Finset.sum_range_succ', add_comm]
    cases w <;> simp

/-- The sizes picked by a mask that marks the tasks running at time `t` sum to the load at `t`. -/
private theorem pick_sum_eq_load {tasks : List (ℕ × ℕ × ℕ)} {zs : List ℕ} {w : List Bool}
    (s : Fin tasks.length → ℕ) (t : ℕ) (hz : zs.length = tasks.length)
    (hzs : ∀ (k : ℕ) (h₁ : k < zs.length) (h₂ : k < tasks.length), zs[k] = tasks[k].2.1)
    (hw : w.length = tasks.length)
    (hws : ∀ (j : Fin tasks.length) (h : j.1 < w.length),
      w[j.1] = (decide (s j ≤ t) && decide (t < s j + (tasks.get j).1))) :
    (pick zs w).sum = ∑ j ∈ Finset.univ.filter (fun j => s j ≤ t ∧ t < s j + (tasks.get j).1),
      (tasks.get j).2.1 := by
  rw [sum_pick_eq, Finset.sum_filter, hz, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
    hws j (by omega), hzs j (by omega) j.2, List.get_eq_getElem]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible schedule. -/
private theorem check_sound {i : TwoProcessorTaskSizeReleaseDatesInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ TwoProcessorTaskSizeReleaseDatesFeasible i := by
  simp only [check] at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨htask, hsize⟩, hprobe⟩ := h
  obtain ⟨hlr, htask⟩ := zip_all_iff.1 htask
  obtain ⟨hlz, hsize⟩ := zip_all_iff.1 hsize
  rw [List.all_eq_true] at hprobe
  have hzs : ∀ (k : ℕ) (h₁ : k < T.1.length) (h₂ : k < i.1.length), T.1[k] = i.1[k].2.1 := by
    intro k h₁ h₂
    have := hsize k h₂ h₁
    simp only [sizeOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.symm
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ht
    have := hsize k hk (by omega)
    simp only [sizeOk, Bool.and_eq_true, decide_eq_true_eq] at this
    omega
  · -- The start times of the records.
    let s : Fin i.1.length → ℕ := fun j => (T.2[j.1]'(by omega)).1
    have hc : ∀ j : Fin i.1.length, (T.2[j.1]'(by omega)).2.1 = s j + (i.1.get j).1 := by
      intro j
      have := htask j j.2 (by omega)
      simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [s, List.get_eq_getElem]
      omega
    refine ⟨s, fun j => ?_, fun t => ?_⟩
    · have := htask j j.2 (by omega)
      simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [s, List.get_eq_getElem]
      omega
    · -- The load at `t` is at most the load at the latest start time of a running task.
      set F : ℕ → Finset (Fin i.1.length) := fun t =>
        Finset.univ.filter (fun j => s j ≤ t ∧ t < s j + (i.1.get j).1) with hF
      change ∑ j ∈ F t, (i.1.get j).2.1 ≤ 2
      by_cases hne : (F t).Nonempty
      · obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (F t) s hne
        have hsub : F t ⊆ F (s k) := by
          intro j hj
          have hjk := hmax j hj
          simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk ⊢
          omega
        have hq := hprobe (T.2[k.1]'(by omega)) (List.getElem_mem _)
        simp only [probeOk] at hq
        rw [Bool.and_eq_true, decide_eq_true_eq] at hq
        obtain ⟨hbits, hle⟩ := hq
        obtain ⟨hlw, hbits⟩ :=
          (zip_all_iff (f := fun b q => b == runsAt (T.2[k.1]'(by omega)).1 q)).1 hbits
        have hload := pick_sum_eq_load (w := (T.2[k.1]'(by omega)).2.2) s (s k) (by omega) hzs
          (by omega) (fun j hj => by
            have := hbits j hj (by omega)
            rw [beq_iff_eq] at this
            rw [this, runsAt, hc j])
        calc ∑ j ∈ F t, (i.1.get j).2.1 ≤ ∑ j ∈ F (s k), (i.1.get j).2.1 :=
              Finset.sum_le_sum_of_subset hsub
          _ = (pick T.1 (T.2[k.1]'(by omega)).2.2).sum := hload.symm
          _ ≤ 2 := hle
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]

/-- The certificate of a schedule: the sizes, and for every task its start time, its completion
time and the tasks running at its start time. -/
private def certificateOf (tasks : List (ℕ × ℕ × ℕ)) (s : Fin tasks.length → ℕ) : Certificate :=
  (tasks.map fun t => t.2.1, List.ofFn fun j => (s j, s j + (tasks.get j).1,
    List.ofFn fun k => decide (s k ≤ s j) && decide (s j < s k + (tasks.get k).1)))

/-- **Completeness.** A well-formed instance with a feasible schedule passes the certificate of the
schedule. -/
private theorem check_complete {i : TwoProcessorTaskSizeReleaseDatesInstance} (hw : WellFormed i)
    (s : Fin i.1.length → ℕ) (hs : ∀ j, (i.1.get j).2.2 ≤ s j ∧ s j + (i.1.get j).1 ≤ i.2)
    (hcap : ∀ t : ℕ, ∑ j ∈ Finset.univ.filter (fun j => s j ≤ t ∧ t < s j + (i.1.get j).1),
      (i.1.get j).2.1 ≤ 2) :
    check i (certificateOf i.1 s) = true := by
  simp only [check, certificateOf]
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine zip_all_iff.2 ⟨by simp, fun k h₁ h₂ => ?_⟩
    have := hs ⟨k, h₁⟩
    simpa [List.getElem_ofFn, taskOk, List.get_eq_getElem] using this
  · refine zip_all_iff.2 ⟨by simp, fun k h₁ h₂ => ?_⟩
    have := hw i.1[k] (List.getElem_mem _)
    simpa [List.getElem_map, sizeOk] using this
  · rw [List.all_eq_true]
    intro q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq
    simp only [probeOk]
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨(zip_all_iff (f := fun b q => b == runsAt (s j) q)).2 ⟨by simp, fun k h₁ h₂ => ?_⟩,
      ?_⟩
    · simp [runsAt, List.getElem_ofFn]
    · rw [pick_sum_eq_load s (s j) (by simp) (fun k h₁ h₂ => by simp) (by simp)
        (fun k h => by simp)]
      exact hcap (s j)

/-! ### The check on raw bit strings -/

-- Other membership proofs for scheduling problems need the same addition check; it stays private.
/-- `s + p = c` for the numbers that `S`, `P` and `C` decode to, read with the SUBSET-SUM
verifier on their canonical binary forms. -/
private def natAddRaw (S P C : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat C) ++ (delimit (normalizeNat S) ++ delimit (normalizeNat P)))
    [true, true]

/-- The numbers listed by `z` and selected by the mask `m` sum to `0`, `1` or `2`, read with the
SUBSET-SUM verifier. -/
private def sumLeTwoRaw (z m : List Bool) : Bool :=
  ssCheck (delimit [] ++ z) m || ssCheck (delimit [true] ++ z) m ||
    ssCheck (delimit [false, true] ++ z) m

/-- A task `t` and its record `q`, read on `delimit k ++ (delimit t ++ q)` for the bound `k`. -/
private def taskOkRaw (k t q : List Bool) : Bool :=
  natAddRaw (firstFrame q) (firstFrame t) (firstFrame (afterFrame q)) &&
    !decide (decodeNat (firstFrame q) < decodeNat (afterFrame (afterFrame t))) &&
    !decide (decodeNat k < decodeNat (firstFrame (afterFrame q)))

/-- A task `t` and the size `z` listed for it. -/
private def sizeOkRaw (t z : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame t)) = decodeNat z) && !z.isEmpty &&
    decide (decodeNat z < decodeNat [true, true])

/-- A mask bit `b` and a record `q`, read on `delimit s ++ (delimit b ++ q)` for the start time
`s`. -/
private def runBitRaw (s b q : List Bool) : Bool :=
  b.headD false == (!decide (decodeNat s < decodeNat (firstFrame q)) &&
    decide (decodeNat s < decodeNat (firstFrame (afterFrame q))))

/-- A record `q`, read on `delimit w ++ q` for the raw certificate `w`. -/
private def probeOkRaw (w q : List Bool) : Bool :=
  all2 runBitRaw (firstFrame q) (afterFrame (afterFrame q)) (afterFrame w) &&
    sumLeTwoRaw (firstFrame w) (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits
      (afterFrame (afterFrame q)))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  all2 taskOkRaw (afterFrame x) (firstFrame x) (afterFrame w) &&
    all2 (fun _ t z => sizeOkRaw t z) [] (firstFrame x) (firstFrame w) &&
    allF probeOkRaw w (afterFrame w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TwoProcessorTaskSizeReleaseDatesInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem natAddRaw_eq (S P C : List Bool) :
    natAddRaw S P C = decide (decodeNat S + decodeNat P = decodeNat C) := by
  have he : delimit (normalizeNat C) ++ (delimit (normalizeNat S) ++ delimit (normalizeNat P)) =
      encodeSS [decodeNat S, decodeNat P] (decodeNat C) := by
    simp [encodeSS, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  rw [natAddRaw, he]
  apply Bool.eq_iff_iff.2
  rw [Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [pick]

private theorem sumLeTwoRaw_encode (zs : List ℕ) (m : List Bool) :
    sumLeTwoRaw (bitEncode zs) m = decide ((pick zs m).sum ≤ 2) := by
  have h (t : ℕ) : delimit (encodeNat t) ++ bitEncode zs = encodeSS zs t := by
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, encodeSS]
    rfl
  have h0 : delimit [] ++ bitEncode zs = encodeSS zs 0 := h 0
  have h1 : delimit [true] ++ bitEncode zs = encodeSS zs 1 := h 1
  have h2 : delimit [false, true] ++ bitEncode zs = encodeSS zs 2 := h 2
  rw [sumLeTwoRaw, h0, h1, h2]
  apply Bool.eq_iff_iff.2
  simp only [Bool.or_eq_true, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, decide_eq_true_eq]
  omega

private theorem sumLeTwoRaw_sound {z m : List Bool} {zs : List ℕ}
    (hz : bitDecode (α := List ℕ) z = some zs) (h : sumLeTwoRaw z m = true) :
    (pick zs m).sum ≤ 2 := by
  have key (T : ℕ) (hT : ssCheck (delimit (encodeNat T) ++ z) m = true) :
      (pick zs m).sum = T := by
    unfold ssCheck at hT
    split at hT
    · rename_i as t hd
      rw [Cslib.Complexity.Karp.SSVerify.decodeSS_eq_some, encodeSS] at hd
      have hu := congrArg undelimit hd
      rw [undelimit_delimit, undelimit_delimit] at hu
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨ht, hzeq⟩ := hu
      have htT : t = T := by rw [← decode_encodeNat t, ht, decode_encodeNat]
      have hzas : bitDecode (α := List ℕ) z = some as := by
        have he := bitDecode_bitEncode as
        rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap] at he
        rw [← hzeq]
        exact he
      rw [hz, Option.some.injEq] at hzas
      subst hzas htT
      simpa using hT
    · simp at hT
  simp only [sumLeTwoRaw, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · have := key 0 h
    omega
  · have := key 1 h
    omega
  · have := key 2 h
    omega

private theorem unframeBits_of_decode {m : List Bool} {M : List Bool}
    (h : bitDecode (α := List Bool) m = some M) :
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits m = M := by
  change (undelimitBlocks m).bind (List.mapM bitDecode) = some M at h
  obtain ⟨bs, hb, hM⟩ := Option.bind_eq_some_iff.mp h
  have key : ∀ {cs : List (List Bool)} {N : List Bool},
      List.Forall₂ (fun c a => bitDecode (α := Bool) c = some a) cs N → cs = N.map bitEncode := by
    intro cs N hf
    induction hf with
    | nil => rfl
    | cons hca _ ih => rw [ih, bool_eq_of_decode hca]; rfl
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    key (List.mapM_eq_some_iff_forall₂.mp hM)]
  exact Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode M

private theorem taskOkRaw_eq (k t q : List Bool) {task : ℕ × ℕ × ℕ} {r : ℕ × ℕ × List Bool}
    (ht : bitDecode t = some task) (hq : bitDecode q = some r) :
    taskOkRaw k t q = taskOk (decodeNat k) task r := by
  obtain ⟨p, sz, rel⟩ := task
  obtain ⟨st, c, M⟩ := r
  obtain ⟨hp, ht'⟩ := decode_pair_fields ht
  obtain ⟨-, hrel⟩ := decode_pair_fields ht'
  obtain ⟨hst, hq'⟩ := decode_pair_fields hq
  obtain ⟨hc, -⟩ := decode_pair_fields hq'
  simp only [taskOkRaw, taskOk, natAddRaw_eq, decodeNat_eq_of_decode hp,
    decodeNat_eq_of_decode hrel, decodeNat_eq_of_decode hst, decodeNat_eq_of_decode hc,
    ← decide_not, not_lt]

private theorem sizeOkRaw_eq (t z : List Bool) {task : ℕ × ℕ × ℕ} {v : ℕ}
    (ht : bitDecode t = some task) (hz : bitDecode (α := ℕ) z = some v) :
    sizeOkRaw t z = sizeOk task v := by
  obtain ⟨p, sz, rel⟩ := task
  obtain ⟨-, ht'⟩ := decode_pair_fields ht
  obtain ⟨hsz, -⟩ := decode_pair_fields ht'
  have ev := decodeNat_eq_of_decode hz
  have hne : (!z.isEmpty) = decide (1 ≤ v) := by
    rw [← ev]
    cases z with
    | nil => rfl
    | cons b z =>
      have : decodeNat (b :: z) ≠ 0 := fun h0 => by simp [decodeNat_eq_zero_iff] at h0
      simp only [List.isEmpty_cons, Bool.not_false]
      exact (decide_eq_true (by omega)).symm
  have e3 : decodeNat [true, true] = 3 := rfl
  have hlt : decide (v < 3) = decide (v ≤ 2) := decide_eq_decide.2 (by omega)
  simp only [sizeOkRaw, sizeOk, decodeNat_eq_of_decode hsz, ev, hne, e3, hlt]

private theorem runBitRaw_eq (s b q : List Bool) {bv : Bool} {r : ℕ × ℕ × List Bool}
    (hb : bitDecode b = some bv) (hq : bitDecode q = some r) :
    runBitRaw s b q = (bv == runsAt (decodeNat s) r) := by
  obtain ⟨st, c, M⟩ := r
  obtain ⟨hst, hq'⟩ := decode_pair_fields hq
  obtain ⟨hc, -⟩ := decode_pair_fields hq'
  simp only [runBitRaw, runsAt, bool_eq_of_decode hb, List.headD_cons,
    decodeNat_eq_of_decode hst, decodeNat_eq_of_decode hc, ← decide_not, not_lt]

private theorem probeOkRaw_eq (w q : List Bool) {recs : List (ℕ × ℕ × List Bool)}
    {r : ℕ × ℕ × List Bool} (hR : bitDecode (afterFrame w) = some recs)
    (hq : bitDecode q = some r) :
    probeOkRaw w q = ((decide (r.2.2.length = recs.length) &&
      (r.2.2.zip recs).all fun p => p.1 == runsAt r.1 p.2) &&
        sumLeTwoRaw (firstFrame w) r.2.2) := by
  obtain ⟨st, c, M⟩ := r
  obtain ⟨hst, hq'⟩ := decode_pair_fields hq
  obtain ⟨-, hM⟩ := decode_pair_fields hq'
  rw [probeOkRaw, unframeBits_of_decode hM,
    all2_decode hM hR (fun b q' bv r' hb hr => runBitRaw_eq _ b q' hb hr),
    decodeNat_eq_of_decode hst]

/-- On a decoded instance and certificate, a passing raw check gives the check. -/
private theorem checkRaw_sound {x w : List Bool} {i : TwoProcessorTaskSizeReleaseDatesInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T)
    (h : checkRaw x w = true) : check i T = true := by
  obtain ⟨tasks, K⟩ := i
  obtain ⟨zs, recs⟩ := T
  obtain ⟨hT, hK⟩ := decode_pair_fields hx
  obtain ⟨hZ, hR⟩ := decode_pair_fields hw
  simp only [checkRaw] at h
  rw [all2_decode hT hR (fun t q task r ht hq => taskOkRaw_eq _ t q ht hq),
    all2_decode hT hZ (fun t z task v ht hz => sizeOkRaw_eq t z ht hz),
    allF_decode hR (fun q r hq => probeOkRaw_eq w q hR hq), decodeNat_eq_of_decode hK] at h
  simp only [check]
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  rw [List.all_eq_true] at h ⊢
  intro r hr
  have := h.2 r hr
  simp only [probeOk, Bool.and_eq_true] at this ⊢
  exact ⟨this.1, decide_eq_true (sumLeTwoRaw_sound hZ this.2)⟩

/-- On a decoded instance and the encoding of a certificate, the raw check is the check. -/
private theorem checkRaw_encode {x : List Bool} {i : TwoProcessorTaskSizeReleaseDatesInstance}
    (hx : bitDecode x = some i) (T : Certificate) : checkRaw x (bitEncode T) = check i T := by
  obtain ⟨tasks, K⟩ := i
  obtain ⟨zs, recs⟩ := T
  obtain ⟨hT, hK⟩ := decode_pair_fields hx
  have hw : bitDecode (bitEncode (zs, recs)) = some (zs, recs) := bitDecode_bitEncode _
  obtain ⟨hZ, hR⟩ := decode_pair_fields hw
  have hzw : firstFrame (bitEncode (zs, recs)) = bitEncode zs := firstFrame_delimit _ _
  simp only [checkRaw, check]
  rw [all2_decode hT hR (fun t q task r ht hq => taskOkRaw_eq _ t q ht hq),
    all2_decode hT hZ (fun t z task v ht hz => sizeOkRaw_eq t z ht hz),
    allF_decode hR (fun q r hq => probeOkRaw_eq _ q hR hq), decodeNat_eq_of_decode hK]
  simp only [hzw, sumLeTwoRaw_encode]
  rfl

private theorem verify_of_decode {x w : List Bool} {i : TwoProcessorTaskSizeReleaseDatesInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = checkRaw x w := by
  simp [verify, hx, hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := TwoProcessorTaskSizeReleaseDatesInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polySsCheck {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => ssCheck (X s) (W s) :=
  (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hX hW).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyNatAddRaw {S P C : List Bool → List Bool} (hS : IsPolyTime S)
    (hP : IsPolyTime P) (hC : IsPolyTime C) : IsPolyTime fun s => natAddRaw (S s) (P s) (C s) := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  exact polySsCheck (polyPack (hC.comp hN) (polyPack (hS.comp hN)
    ((hP.comp hN).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)))
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])

private theorem polySumLeTwoRaw {Z M : List Bool → List Bool} (hZ : IsPolyTime Z)
    (hM : IsPolyTime M) : IsPolyTime fun s => sumLeTwoRaw (Z s) (M s) := by
  have hc := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  exact combine Bool.or (combine Bool.or (polySsCheck (polyPack (hc []) hZ) hM)
    (polySsCheck (polyPack (hc [true]) hZ) hM)) (polySsCheck (polyPack (hc [false, true]) hZ) hM)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hTask : IsPolyTime fun s => taskOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and
      (polyNatAddRaw ((hA.comp hA).comp hF) ((hA.comp hF).comp hF) (((hA.comp hA).comp hA).comp hF))
      (polyNotB (polyNatLt ((hA.comp hA).comp hF) (((hA.comp hF).comp hA).comp hA))))
      (polyNotB (polyNatLt hF (((hA.comp hA).comp hA).comp hF)))
  have hSize : IsPolyTime fun s => sizeOkRaw (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and
      (polyNatEq (((hA.comp hF).comp hA).comp hF) (hA.comp hA))
      (polyNotB ((hA.comp hA).comp polyIsEmpty)))
      (polyNatLt (hA.comp hA) (hc [true, true]))
  have hRun : IsPolyTime fun s => runBitRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (fun a b => a == b) (polyHead (hA.comp hF))
      (combine Bool.and (polyNotB (polyNatLt hF ((hA.comp hA).comp hF)))
        (polyNatLt hF (((hA.comp hA).comp hA).comp hF)))
  have hProbe : IsPolyTime fun s => probeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAll2 hRun (hA.comp hF) ((hA.comp hA).comp hA) (hF.comp hA))
      (polySumLeTwoRaw (hF.comp hF) (((hA.comp hA).comp hA).comp hu))
  exact combine Bool.and (combine Bool.and
    (polyAll2 hTask (hX.comp hA) (hX.comp hF) (hW.comp hA))
    (polyAll2 (P := fun _ t z => sizeOkRaw t z) hSize (hc []) (hX.comp hF) (hW.comp hF)))
    (polyAllF hProbe hW (hW.comp hA))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable TwoProcessorTaskSizeReleaseDatesInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_bool))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (B : ℕ) :
    ∀ l : List α, (∀ a ∈ l, (bitEncode a).length ≤ B) →
      (bitEncode l).length ≤ l.length * (2 * B + 1)
  | [], _ => by
    change (0 : ℕ) ≤ _
    exact Nat.zero_le _
  | a :: l, h => by
    have ha := h a (by simp)
    have hl := length_bitEncode_list_le B l fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

/-- **The certificate is short.** The certificate of a schedule that meets the bound `K` is at most
`25 (|x| + 1)²` bits long on an encoding `x` of a well-formed instance. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : TwoProcessorTaskSizeReleaseDatesInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (s : Fin i.1.length → ℕ)
    (hs : ∀ j, (i.1.get j).2.2 ≤ s j ∧ s j + (i.1.get j).1 ≤ i.2) :
    (bitEncode (certificateOf i.1 s)).length ≤ 25 * (x.length + 1) ^ 2 := by
  obtain ⟨tasks, K⟩ := i
  dsimp only at hw s hs ⊢
  have hn : tasks.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  obtain ⟨-, hK⟩ := decode_pair_fields hx
  have hsK : K.size ≤ x.length + 1 := by
    rw [← decodeNat_eq_of_decode hK]
    exact (size_decodeNat_le _).trans (by have := length_afterFrame_le x; omega)
  -- The sizes.
  have hz : (bitEncode (tasks.map fun t => t.2.1)).length ≤ tasks.length * 5 := by
    have := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
      (tasks.map fun t => t.2.1) 2 (fun a ha => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        exact Nat.size_le.2 (by have := (hw t ht).2; omega))
    simpa using this
  -- The records.
  have hr : (bitEncode (List.ofFn fun j => (s j, s j + (tasks.get j).1,
      List.ofFn fun k => decide (s k ≤ s j) && decide (s j < s k + (tasks.get k).1)))).length ≤
      tasks.length * (2 * (4 * (x.length + 1) + 2 + 3 * tasks.length) + 1) := by
    refine (length_bitEncode_list_le (4 * (x.length + 1) + 2 + 3 * tasks.length) _
      fun a ha => ?_).trans (by simp)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    have h₁ := Nat.size_le_size (show s j ≤ K by have := (hs j).2; omega)
    have h₂ := Nat.size_le_size (hs j).2
    change (delimit (encodeNat (s j)) ++ (delimit (encodeNat (s j + (tasks.get j).1)) ++
      bitEncode (List.ofFn fun k => decide (s k ≤ s j) &&
        decide (s j < s k + (tasks.get k).1)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
      length_bitEncode_bits, List.length_ofFn]
    omega
  change (delimit (bitEncode (tasks.map fun t => t.2.1)) ++ bitEncode (List.ofFn fun j =>
    (s j, s j + (tasks.get j).1, List.ofFn fun k =>
      decide (s k ≤ s j) && decide (s j < s k + (tasks.get k).1)))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **TWO-PROCESSOR TASKS WITH RELEASE DATES `P2|r_i;size_i|Cmax` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorTaskSizeReleaseDates_mem_NP :
    twoProcessorTaskSizeReleaseDatesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 25 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TwoProcessorTaskSizeReleaseDatesInstance) x with
  | none =>
    simp [twoProcessorTaskSizeReleaseDatesDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [twoProcessorTaskSizeReleaseDatesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, s, hs, hcap⟩
      refine ⟨bitEncode (certificateOf i.1 s), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hw s hs
      · rw [verify_of_decode hx (bitDecode_bitEncode _), checkRaw_encode hx]
        exact check_complete hw s hs hcap
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact (check_sound (checkRaw_sound hx hw hv))

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDates
