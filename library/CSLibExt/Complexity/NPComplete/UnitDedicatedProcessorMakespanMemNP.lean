/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with makespan bound belongs to NP

A certificate is a list of rows, one per task: the row of task `j` lists the processors `k` of
`fixⱼ`, in order, each paired with the start time `s j` of the task. The check `check i W` asks
that `0 < m` and `0 < K`, that every task has at least one processor and only processors below
`m`, that there is one row per task, that each row lists the processors of its task with one
common start time below `K`, and that no pair `(k, t)` occurs twice among all the rows. As each row
pairs the processors of its task with the start time of the task, a processor listed twice in one
set, or two different tasks with a common processor `k` and a common start time `t`, make a pair
`(k, t)` occur twice; so, with the other conditions, the last one says both that no set repeats a
processor and that two different tasks with a common processor start at different times.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  feasible schedule, and a well-formed instance with a feasible schedule `s` passes the
  certificate of `s` (`certificateOf`), which has at most `9 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le_of_decode`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. The pairs are compared by the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` with bound two, once a finite-state
  scan mapped over the frames of the rows (`Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`)
  has written each pair in its canonical encoding (`entryCodes`).
* `unitDedicatedProcessorMakespan_mem_NP`: UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with makespan
  bound belongs to NP.

## Implementation notes

The verifier and its proofs follow `ConjunctiveBooleanQueryMemNP.lean`. Its private declarations
`verify`, `verify_of_decode`, `verify_of_decode_none_left`, `verify_of_decode_none_right`,
`decodeNat_eq_of_decode`, `size_decodeNat_le` and `length_encode_pairs_le` are copied here with
this problem's types, and `polyVerify`, `polyCheckRaw`, `checkRaw_eq`, `pairOkRaw_eq`,
`agreesRaw_eq`, `rowOkRaw_eq` and `taskOkRaw_eq` (after its `…Raw_eq` lemmas),
`length_certificateOf_le_of_decode` and the proof of `unitDedicatedProcessorMakespan_mem_NP` are
adapted from it; `length_encode_rows_le` adapts its `length_encode_pairs_le`.
From `KAnonymityMemNP.lean`, `unframeBits_frames` is a copy of its private lemma
of that name, the scan `pairStep` and `scan_pairStep_after` adapt its normalizing scan `natStep`
and `scan_nat_aux`, and `countCheck_entryCodes` adapts its `canon_iff`. `list_parts` adapts the
private `blocks_of_decode` of `PolynomialEncoding/FrameLoop.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded instances -/

/-- The certificate: for each task, its processors in order, each paired with a start time. -/
private abbrev Certificate := List (List (ℕ × ℕ))

/-- A task has at least one processor, and its processors are below `m`. -/
private def taskOk (m : ℕ) (f : List ℕ) : Bool :=
  decide (0 < f.length) && f.all fun k => decide (k < m)

/-- An entry `q` of a row pairs the processor `k` with a start time below `K`. -/
private def pairOk (K k : ℕ) (q : ℕ × ℕ) : Bool :=
  decide (k = q.1) && decide (q.2 < K)

/-- The row `r` of a task with processors `f` lists the processors of `f` in order, each with a
start time below `K`, and all its start times agree. -/
private def rowOk (K : ℕ) (f : List ℕ) (r : List (ℕ × ℕ)) : Bool :=
  (decide (f.length = r.length) && (f.zip r).all fun p => pairOk K p.1 p.2) &&
    r.all fun q => r.all fun q' => decide (q.2 = q'.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : UnitDedicatedProcessorInstance) (W : Certificate) : Bool :=
  decide (0 < i.1) && decide (0 < i.2.2) && i.2.1.all (taskOk i.1) &&
    (decide (i.2.1.length = W.length) && (i.2.1.zip W).all fun p => rowOk i.2.2 p.1 p.2) &&
    decide W.flatten.Nodup

/-- A row that passes `rowOk` for a task with at least one processor pairs each processor with
the start time of its first entry, which is below `K`. -/
private theorem row_eq_of_rowOk {K : ℕ} {f : List ℕ} {r : List (ℕ × ℕ)}
    (h : rowOk K f r = true) (hf : 0 < f.length) :
    r = f.map (fun k => (k, (r.headD (0, 0)).2)) ∧ (r.headD (0, 0)).2 < K := by
  simp only [rowOk, pairOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hl, hz⟩, hs⟩ := h
  have hr : 0 < r.length := hl ▸ hf
  have hhead : r.headD (0, 0) = r[0] := by
    cases r with
    | nil => simp at hr
    | cons q r => rfl
  have hentry : ∀ i (hi : i < r.length), (r[i]).1 = f[i]'(hl ▸ hi) ∧ (r[i]).2 < K := by
    intro i hi
    have hmem : (f[i]'(hl ▸ hi), r[i]) ∈ f.zip r := by
      have hz' : i < (f.zip r).length := by simp only [List.length_zip]; omega
      simpa [List.getElem_zip] using List.getElem_mem hz'
    obtain ⟨h₁, h₂⟩ := hz _ hmem
    exact ⟨h₁.symm, h₂⟩
  refine ⟨List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_, ?_⟩
  · rw [List.getElem_map]
    refine Prod.ext (hentry i h₁).1 ?_
    change r[i].2 = (r.headD (0, 0)).2
    rw [hhead]
    exact hs _ (List.getElem_mem h₁) _ (List.getElem_mem hr)
  · rw [hhead]
    exact (hentry 0 hr).2

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible schedule. -/
private theorem check_sound {i : UnitDedicatedProcessorInstance} {W : Certificate}
    (h : check i W = true) : WellFormed i ∧ UnitDedicatedProcessorMakespanFeasible i := by
  obtain ⟨m, fs, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hm, hK⟩, htask⟩, hlen, hrows⟩, hnd⟩ := h
  simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htask
  have hrow : ∀ j (hj : j < fs.length),
      W[j]'(hlen ▸ hj) = fs[j].map (fun k => (k, ((W[j]'(hlen ▸ hj)).headD (0, 0)).2)) ∧
        ((W[j]'(hlen ▸ hj)).headD (0, 0)).2 < K := by
    intro j hj
    refine row_eq_of_rowOk (hrows (fs[j], W[j]'(hlen ▸ hj)) ?_) (htask _ (List.getElem_mem hj)).1
    have hz : j < (fs.zip W).length := by simp only [List.length_zip]; omega
    simpa [List.getElem_zip] using List.getElem_mem hz
  obtain ⟨hnd₁, hnd₂⟩ := List.nodup_flatten.mp hnd
  refine ⟨⟨hm, fun f hf => ?_, hK⟩, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    refine ⟨List.ne_nil_of_length_pos (htask _ hf).1, ?_, (htask _ hf).2⟩
    have h₁ := hnd₁ _ (List.getElem_mem (hlen ▸ hj))
    rw [(hrow j hj).1] at h₁
    exact h₁.of_map _
  · refine ⟨fun j => ((W[j.1]'(hlen ▸ j.2)).headD (0, 0)).2, fun j => (hrow j j.2).2,
      fun j j' hne hk => ?_⟩
    obtain ⟨k, hk, hk'⟩ := hk
    simp only [List.get_eq_getElem] at hk hk'
    dsimp only
    obtain ⟨hWj, -⟩ := hrow j j.2
    obtain ⟨hWj', -⟩ := hrow j' j'.2
    generalize ((W[j.1]'(hlen ▸ j.2)).headD (0, 0)).2 = t at hWj ⊢
    generalize ((W[j'.1]'(hlen ▸ j'.2)).headD (0, 0)).2 = t' at hWj' ⊢
    by_contra hcon
    obtain rfl : t = t' := by omega
    have h₁ : (k, t) ∈ W[j.1]'(hlen ▸ j.2) := by
      rw [hWj]
      exact List.mem_map_of_mem (f := fun k => (k, t)) hk
    have h₂ : (k, t) ∈ W[j'.1]'(hlen ▸ j'.2) := by
      rw [hWj']
      exact List.mem_map_of_mem (f := fun k => (k, t)) hk'
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact List.pairwise_iff_getElem.mp hnd₂ _ _ _ _ hlt h₁ h₂
    · exact List.pairwise_iff_getElem.mp hnd₂ _ _ _ _ hlt h₂ h₁

/-- The certificate of a schedule `s`: each task's processors, each with the task's start time. -/
private def certificateOf (fs : List (List ℕ)) (s : Fin fs.length → ℕ) : Certificate :=
  List.ofFn fun j => fs[j].map fun k => (k, s j)

private theorem rowOk_map (K t : ℕ) (f : List ℕ) (ht : t < K) :
    rowOk K f (f.map fun k => (k, t)) = true := by
  simp only [rowOk, pairOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.length_map, true_and, List.mem_map]
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    simp [ht]
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
    rfl

/-- **Completeness.** A well-formed instance with a feasible schedule `s` passes the certificate
of `s`. -/
private theorem check_complete {i : UnitDedicatedProcessorInstance} (hw : WellFormed i)
    {s : Fin i.2.1.length → ℕ} (hK : ∀ j, s j + 1 ≤ i.2.2)
    (hd : ∀ j j', j ≠ j' → (∃ k ∈ i.2.1.get j, k ∈ i.2.1.get j') →
      s j + 1 ≤ s j' ∨ s j' + 1 ≤ s j) :
    check i (certificateOf i.2.1 s) = true := by
  obtain ⟨m, fs, K⟩ := i
  obtain ⟨hm, hfs, hK0⟩ := hw
  dsimp only at hm hfs hK0 hK hd ⊢
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨hm, hK0⟩, fun f hf => ?_⟩, by simp [certificateOf], fun p hp => ?_⟩, ?_⟩
  · simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨List.length_pos_of_ne_nil (hfs f hf).1, (hfs f hf).2.2⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hj' : j < fs.length := by simpa [certificateOf] using hj
    simp only [List.getElem_zip, certificateOf, List.getElem_ofFn]
    exact rowOk_map K _ _ (by have := hK ⟨j, hj'⟩; omega)
  · rw [List.nodup_flatten]
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      exact (hfs _ (List.getElem_mem j.2)).2.1.map fun a b h => (Prod.mk.inj h).1
    · rw [certificateOf, List.pairwise_ofFn]
      intro j j' hlt q hq hq'
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      obtain ⟨k', hk', he⟩ := List.mem_map.mp hq'
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, hs⟩ := he
      have := hd j j' (ne_of_lt hlt) ⟨k', by simpa using hk, by simpa using hk'⟩
      omega

/-! ### The check on raw bit strings -/

/-- An entry `q` of a row pairing the processor `k` with a start time below `K`, read on
`delimit K ++ delimit k ++ q`. -/
private def pairOkRaw (K k q : List Bool) : Bool :=
  decide (decodeNat k = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame q) < decodeNat K)

/-- Two entries `q` and `q'` with the same start time, read on `delimit q ++ q'`. -/
private def sameTimeRaw (q q' : List Bool) : Bool :=
  decide (decodeNat (afterFrame q) = decodeNat (afterFrame q'))

/-- An entry `q` whose start time is that of every entry of the row `r`, read on
`delimit r ++ q`. -/
private def agreesRaw (r q : List Bool) : Bool :=
  allF sameTimeRaw q r

/-- The row `r` of a task with processors `f`, read on `delimit K ++ delimit f ++ r`. -/
private def rowOkRaw (K f r : List Bool) : Bool :=
  all2 pairOkRaw K f r && allF agreesRaw r r

/-- A task with processors `f`, read on `delimit M ++ f`. -/
private def taskOkRaw (M f : List Bool) : Bool :=
  frameLt [] f && allF (fun M k => decide (decodeNat k < decodeNat M)) M f

/-- One transition of the scan that writes an entry `delimit a ++ b` as
`delimit (normalizeNat a) ++ normalizeNat b`. The state records whether the first frame is over,
whether a payload bit of the frame is due, and the last bit of the current number. -/
private def pairStep : Bool × Bool × Option Bool → Bool → (Bool × Bool × Option Bool) × List Bool
  | (true, _, _), b => ((true, false, some b), [b])
  | (false, true, _), b => ((false, false, some b), [true, b])
  | (false, false, l), true => ((false, true, l), [])
  | (false, false, l), false =>
    ((true, false, none), (if l = some false then [true, true] else []) ++ [false])

-- The final output of the scan: `true` after a last `false` of the second number.
private def pairFinish : Bool × Bool × Option Bool → List Bool
  | (true, _, l) => if l = some false then [true] else []
  | (false, _, _) => []

/-- The entries of all the rows of a raw certificate, each written in its canonical encoding and
framed. -/
private def entryCodes (w : List Bool) : List Bool :=
  frameMap pairStep pairFinish (false, false, none) (unframeBits w)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    allF taskOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    all2 rowOkRaw (afterFrame (afterFrame x)) (firstFrame (afterFrame x)) w &&
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (entryCodes w) [true, true]

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := UnitDedicatedProcessorInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem pairOkRaw_eq (K k q : List Bool) {n : ℕ} {e : ℕ × ℕ}
    (hk : bitDecode (α := ℕ) k = some n) (hq : bitDecode q = some e) :
    pairOkRaw K k q = pairOk (decodeNat K) n e := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hq
  simp only [pairOkRaw, pairOk, decodeNat_eq_of_decode hk, decodeNat_eq_of_decode h₁,
    decodeNat_eq_of_decode h₂]

private theorem agreesRaw_eq (r q : List Bool) {rl : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (hr : bitDecode r = some rl) (hq : bitDecode q = some e) :
    agreesRaw r q = rl.all fun e' => decide (e.2 = e'.2) := by
  rw [agreesRaw, allF_decode hr fun q' e' hq' => ?_]
  obtain ⟨-, h₂⟩ := decode_pair_fields hq
  obtain ⟨-, h₂'⟩ := decode_pair_fields hq'
  simp only [sameTimeRaw, decodeNat_eq_of_decode h₂, decodeNat_eq_of_decode h₂']

private theorem rowOkRaw_eq (K f r : List Bool) {fl : List ℕ} {rl : List (ℕ × ℕ)}
    (hf : bitDecode f = some fl) (hr : bitDecode r = some rl) :
    rowOkRaw K f r = rowOk (decodeNat K) fl rl := by
  simp only [rowOkRaw, rowOk]
  rw [all2_decode hf hr fun k q n e hk hq => pairOkRaw_eq K k q hk hq,
    allF_decode hr fun q e hq => agreesRaw_eq r q hr hq]

private theorem taskOkRaw_eq (M f : List Bool) {fl : List ℕ} (hf : bitDecode f = some fl) :
    taskOkRaw M f = taskOk (decodeNat M) fl := by
  simp only [taskOkRaw, taskOk, frameLt_decode hf, (decodeNat_eq_zero_iff []).mpr rfl]
  rw [allF_decode hf fun k n hk => by rw [decodeNat_eq_of_decode hk]]

-- A decoded list is the concatenation of the frames of raw payloads that decode to its elements.
private theorem list_parts {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, blocks_decode_sound hbs, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem unframeBits_frames (zs : List (List Bool)) :
    unframeBits (zs.map delimit).flatten = zs.flatten := by
  induction zs with
  | nil => simp [unframeBits]
  | cons z zs ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

-- After the first frame of an entry, the scan copies the bits and writes `true` after a last
-- `false`.
private theorem scan_pairStep_after (r : List Bool) (l : Option Bool) :
    scan pairStep pairFinish (true, false, l) r =
      r ++ pairFinish (true, false, r.getLast?.or l) := by
  induction r generalizing l with
  | nil => rfl
  | cons b r ih =>
    simp only [scan, pairStep, ih, List.cons_append, List.nil_append]
    cases r <;> simp [List.getLast?_cons]

-- On the first frame of an entry, the scan writes the frame of its payload, with `true` added
-- after a last `false`.
private theorem scan_pairStep_frame (a r : List Bool) (l : Option Bool) :
    scan pairStep pairFinish (false, false, l) (delimit a ++ r) =
      a.flatMap (fun c => [true, c]) ++
        ((if a.getLast?.or l = some false then [true, true] else []) ++
          (false :: scan pairStep pairFinish (true, false, none) r)) := by
  induction a generalizing l with
  | nil =>
    simp only [delimit, List.cons_append, List.nil_append, scan, pairStep, List.flatMap_nil,
      List.getLast?_nil, Option.none_or, List.append_assoc]
    rfl
  | cons c a ih =>
    simp only [delimit, List.cons_append, scan, pairStep, ih, List.nil_append,
      List.flatMap_cons]
    cases a <;> simp [List.getLast?_cons]

-- The scan writes a decoded entry in its canonical encoding.
private theorem scan_pairStep {c : List Bool} {e : ℕ × ℕ} (h : bitDecode c = some e) :
    scan pairStep pairFinish (false, false, none) c = bitEncode e := by
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
  rw [scan_pairStep_frame, scan_pairStep_after]
  change _ = delimit (encodeNat e.1) ++ encodeNat e.2
  rw [← decodeNat_eq_of_decode hp, ← decodeNat_eq_of_decode hr,
    ← normalizeNat_eq_encode_decode, ← normalizeNat_eq_encode_decode]
  simp only [normalizeNat, Option.or_none, pairFinish]
  split_ifs <;> simp [Cslib.Complexity.DenseSAT.Converter.delimit_eq, List.flatMap_append]

-- On a decoded certificate, the entry codes are the frames of the canonical encodings of all the
-- entries, row after row.
private theorem entryCodes_eq {w : List Bool} {W : Certificate} (hw : bitDecode w = some W) :
    entryCodes w = (W.flatten.map fun e => delimit (bitEncode e)).flatten := by
  obtain ⟨rs, rfl, hrs⟩ := list_parts hw
  have key : ∃ cs : List (List Bool), rs.flatten = (cs.map delimit).flatten ∧
      List.Forall₂ (fun c e => bitDecode (α := ℕ × ℕ) c = some e) cs W.flatten := by
    clear hw
    induction hrs with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons hr _ ih =>
      obtain ⟨cs, hcs, hf⟩ := ih
      obtain ⟨ds, rfl, hds⟩ := list_parts hr
      exact ⟨ds ++ cs, by simp [hcs], List.rel_append hds hf⟩
  obtain ⟨cs, hcs, hf⟩ := key
  rw [entryCodes, unframeBits_frames, hcs, frameMap_frames]
  clear hcs hw
  generalize W.flatten = es at hf ⊢
  induction hf with
  | nil => rfl
  | cons hc _ ih => simp [scan_pairStep hc, ih]

-- On a decoded certificate, the multiplicity check with bound two says that no entry occurs
-- twice among all the rows.
private theorem countCheck_entryCodes {w : List Bool} {W : Certificate}
    (hw : bitDecode w = some W) :
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (entryCodes w)
      [true, true] = decide W.flatten.Nodup := by
  rw [entryCodes_eq hw]
  have hm : (W.flatten.map fun e => delimit (bitEncode e)) =
      (W.flatten.map bitEncode).map delimit := by
    simp [List.map_map, Function.comp_def]
  have hinj : Function.Injective (bitEncode : ℕ × ℕ → List Bool) :=
    Computability.Encoding.encode_injective _
  rw [hm]
  simp only [Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck,
    undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ W.flatten.map bitEncode
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : UnitDedicatedProcessorInstance}
    {W : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some W) :
    checkRaw x w = check i W := by
  obtain ⟨m, fs, K⟩ := i
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hF, hK⟩ := decode_pair_fields hx₁
  simp only [checkRaw, check, (decodeNat_eq_zero_iff []).mpr rfl]
  rw [allF_decode hF fun f fl hf => taskOkRaw_eq _ f hf,
    all2_decode hF hw fun f r fl rl hf hr => rowOkRaw_eq _ f r hf hr, countCheck_entryCodes hw,
    decodeNat_eq_of_decode hM, decodeNat_eq_of_decode hK]

private theorem verify_of_decode {x w : List Bool} {i : UnitDedicatedProcessorInstance}
    {W : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some W) :
    verify (x, w) = check i W := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := UnitDedicatedProcessorInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hPair : IsPolyTime fun s =>
      pairOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (polyNatEq (hA.comp hF) ((hA.comp hA).comp hF))
      (polyNatLt ((hA.comp hA).comp hA) hF)
  have hSame : IsPolyTime fun s => sameTimeRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (hF.comp hA) (hA.comp hA)
  have hAgree : IsPolyTime fun s => agreesRaw (firstFrame s) (afterFrame s) :=
    polyAllF hSame hA hF
  have hRow : IsPolyTime fun s =>
      rowOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (polyAll2 hPair hF (hA.comp hF) (hA.comp hA))
      (polyAllF hAgree (hA.comp hA) (hA.comp hA))
  have hTask : IsPolyTime fun s => taskOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt (polyConst []) hA)
      (polyAllF (P := fun M k => decide (decodeNat k < decodeNat M)) (polyNatLt hA hF) hF hA)
  have hM := hX.comp hF
  have hFs := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hCodes : IsPolyTime fun s => entryCodes (W s) :=
    hW.comp ((polyBlocks _ _ _).comp (polyFrameMap _ _ _))
  have hCount : IsPolyTime fun s =>
      Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (entryCodes (W s))
        [true, true] :=
    (polyPair hCodes (polyConst [true, true])).comp
      (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (polyConst []) hM) (polyNatLt (polyConst []) hK)) (polyAllF hTask hM hFs))
    (polyAll2 hRow hK hFs hW)) hCount

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable UnitDedicatedProcessorInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

private theorem length_encode_pairs_le (T : List (ℕ × ℕ)) (a b : ℕ)
    (h : ∀ p ∈ T, p.1.size ≤ a ∧ p.2.size ≤ b) :
    (bitEncode T).length ≤ T.length * (4 * a + 2 * b + 3) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons p T ih =>
    have hp := h p (by simp)
    have hT := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode p) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

private theorem length_encode_rows_le (W : Certificate) (a b : ℕ)
    (h : ∀ r ∈ W, ∀ p ∈ r, p.1.size ≤ a ∧ p.2.size ≤ b) :
    (bitEncode W).length ≤ 2 * ((W.map List.length).sum * (4 * a + 2 * b + 3)) + W.length := by
  induction W with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons r W ih =>
    have hr := length_encode_pairs_le r a b (h r (by simp))
    have hW := ih fun r' hr' => h r' (by simp [hr'])
    change (delimit (bitEncode r) ++ bitEncode W).length ≤ _
    simp only [List.length_append, length_delimit, List.map_cons, List.sum_cons,
      List.length_cons, Nat.add_mul]
    omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le p

/-- **The certificate is short.** The certificate of a schedule within the bound `K` of a
well-formed instance is at most `9 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : UnitDedicatedProcessorInstance} (hx : bitDecode x = some i) (hw : WellFormed i)
    {s : Fin i.2.1.length → ℕ} (hs : ∀ j, s j + 1 ≤ i.2.2) :
    (bitEncode (certificateOf i.2.1 s)).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨m, fs, K⟩ := i
  obtain ⟨Mp, r₁, rfl, hMp, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Fp, Kp, rfl, hFp, hKp⟩ := decoded_pair_parts hr₁
  have em : decodeNat Mp = m := decodeNat_eq_of_decode hMp
  have ek : decodeNat Kp = K := decodeNat_eq_of_decode hKp
  dsimp only at hw hs ⊢
  have hsm := size_decodeNat_le Mp
  have hsk := size_decodeNat_le Kp
  rw [em] at hsm
  rw [ek] at hsk
  have hsize : ∀ r ∈ certificateOf fs s, ∀ p ∈ r, p.1.size ≤ Mp.length + 1 ∧
      p.2.size ≤ Kp.length + 1 := by
    intro r hr p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    have hkm := (hw.2.1 _ (List.getElem_mem j.2)).2.2 k hk
    exact ⟨(Nat.size_le_size hkm.le).trans hsm,
      (Nat.size_le_size (by have := hs j; omega : s j ≤ K)).trans hsk⟩
  have hl := length_encode_rows_le _ _ _ hsize
  have hmap : (certificateOf fs s).map List.length = fs.map List.length := by
    simp [certificateOf, List.map_ofFn, Function.comp_def, List.ofFn_getElem_eq_map]
  have hsum : ((certificateOf fs s).map List.length).sum ≤ Fp.length := by
    rw [hmap]
    exact sum_le_of_decode List.length (fun b a hb => decoded_list_length_le hb) hFp
  have hn : (certificateOf fs s).length ≤ Fp.length := by
    simpa [certificateOf] using decoded_list_length_le hFp
  simp only [List.length_append, length_delimit]
  have h₁ : ((certificateOf fs s).map List.length).sum * (4 * (Mp.length + 1) +
      2 * (Kp.length + 1) + 3) ≤ Fp.length * (4 * (Mp.length + 1) + 2 * (Kp.length + 1) + 3) :=
    Nat.mul_le_mul_right _ hsum
  nlinarith

/-- **UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with makespan bound (`P|fixⱼ, pⱼ = 1|C_max`)
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem unitDedicatedProcessorMakespan_mem_NP :
    unitDedicatedProcessorMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := UnitDedicatedProcessorInstance) x with
  | none =>
    simp [unitDedicatedProcessorMakespanDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [unitDedicatedProcessorMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, s, hs, hd⟩
      refine ⟨bitEncode (certificateOf i.2.1 s), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hw hs
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hs hd
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some W =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan
