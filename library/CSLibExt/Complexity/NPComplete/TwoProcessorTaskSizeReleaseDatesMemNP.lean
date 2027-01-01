/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDatesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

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

`checkPoly` compares tasks, records and masks with polynomial-time tests on decoded lists.
For the capacity test, `checksLoad` canonicalizes the size list with a target prepended before
using the SUBSET-SUM verifier. Thus the check agrees with `check` even on noncanonical encodings.

* `twoProcessorTaskSizeReleaseDates_mem_NP`: TWO-PROCESSOR TASKS WITH RELEASE DATES belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDates

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.Karp.SSVerify (pick ssCheck_encode bitEncode_cons_eq_encodeSS)
open DecodedInputTests (Checks mem_NP_of_checks)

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

/-- The sizes picked by a mask that marks the tasks running at time `t` sum to the load at `t`. -/
private theorem pick_sum_eq_load {tasks : List (ℕ × ℕ × ℕ)} {zs : List ℕ} {w : List Bool}
    (s : Fin tasks.length → ℕ) (t : ℕ) (hz : zs.length = tasks.length)
    (hzs : ∀ (k : ℕ) (h₁ : k < zs.length) (h₂ : k < tasks.length), zs[k] = tasks[k].2.1)
    (hw : w.length = tasks.length)
    (hws : ∀ (j : Fin tasks.length) (h : j.1 < w.length),
      w[j.1] = (decide (s j ≤ t) && decide (t < s j + (tasks.get j).1))) :
    (pick zs w).sum = ∑ j ∈ Finset.univ.filter (fun j => s j ≤ t ∧ t < s j + (tasks.get j).1),
      (tasks.get j).2.1 := by
  rw [ListChecks.sum_pick_eq_sum_range, Finset.sum_filter, hz, ← Fin.sum_univ_eq_sum_range]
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

/-! ### Polynomial-time tests on decoded inputs -/

-- SUBSET-SUM expects a canonical target and list, but the mask itself is a plain bit string.
private theorem checksLoad {α : Type} [enc : BitstringEncoding α] {zs : α → List ℕ}
    {mask : α → List Bool} (hz : Reads zs) (hm : Reads mask) :
    Checks (fun a => (pick (zs a) (mask a)).sum ≤ 2) := by
  have target (t : ℕ) : Checks (fun a => (pick (zs a) (mask a)).sum = t) := by
    obtain ⟨_, hL, eL⟩ := (fixed t).cons hz
    obtain ⟨_, hM, eM⟩ := hm
    obtain ⟨_, hC, eC⟩ := polyCanonical_list polyCanonical_nat
    have hB := PolyRaw.decodeElim (polyCanonical_list polyCanonical_bool)
      (polyDecodable_list polyDecodable_bool) PolyRaw.id []
    refine ⟨_, (StreamScan.polyPair (hL.comp hC) (hM.comp hB)).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck, ?_⟩
    intro s a ha
    simp only [Function.comp_apply, eC _ _ (eL s a ha), eM s a ha, Option.elim_some,
      bitEncode_cons_eq_encodeSS, ssCheck_encode]
  have h (n : ℕ) : n ≤ 2 ↔ (n = 0 ∨ n = 1) ∨ n = 2 := by omega
  simp only [h]
  exact ((target 0).or (target 1)).or (target 2)

private theorem checkPoly : Checks (fun z : TwoProcessorTaskSizeReleaseDatesInstance ×
    Certificate => check z.1 z.2 = true) := by
  let Input := TwoProcessorTaskSizeReleaseDatesInstance × Certificate
  let Rec := ℕ × ℕ × List Bool
  have input : Reads (fun z : Input => z) := source
  have tasks := input.left.left
  have bound := input.left.right
  have sizes := input.right.left
  have records := input.right.right
  have task : Reads (fun z : Input × (ℕ × ℕ × ℕ) × Rec => z.2.1) := source.right.left
  have recd : Reads (fun z : Input × (ℕ × ℕ × ℕ) × Rec => z.2.2) := source.right.right
  have ht := BusRouting.Reads.zip tasks records (p := fun z t q => taskOk z.1.2 t q = true) (by
    simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq]
    exact (((recd.left.add task.left).eq recd.right.left).both
      (task.right.right.le recd.left)).both (recd.right.left.le bound.up))
  have sz : Reads (fun z : Input × (ℕ × ℕ × ℕ) × ℕ => z.2.1.2.1) := source.right.left.right.left
  have num : Reads (fun z : Input × (ℕ × ℕ × ℕ) × ℕ => z.2.2) := source.right.right
  have hs := BusRouting.Reads.zip tasks sizes (p := fun _ t n => sizeOk t n = true) (by
    simp only [sizeOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ((sz.eq num).both ((fixed 1).le num)).both (num.le (fixed 2)))
  -- At each start time compare the mask with the running tasks, then check its load.
  have q : Reads (fun z : Input × Rec => z.2) := source.right
  have b : Reads (fun z : (Input × Rec) × Bool × Rec => z.2.1) := source.right.left
  have r : Reads (fun z : (Input × Rec) × Bool × Rec => z.2.2) := source.right.right
  have bits := BusRouting.Reads.zip q.right.right records.up
    (p := fun z bit a => bit = runsAt z.2.1 a) (by
      have hb : Tests (fun z : (Input × Rec) × Bool × Rec => z.2.1 = true) := by
        obtain ⟨_, h, e⟩ := b
        exact ⟨_, polyHead h, fun s z hz => by rw [bool_eq_of_decode (e s z hz), List.headD_cons]⟩
      have hr := (r.left.le q.left.up).both (q.left.up.lt r.right.left)
      have eq (bit : Bool) (t : ℕ) (a : Rec) :
          bit = runsAt t a ↔ (bit = true ↔ a.1 ≤ t ∧ t < a.2.1) := by
        rw [Bool.eq_iff_iff, runsAt, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      simp only [eq, iff_iff_implies_and_implies]
      exact (hb.imp hr).both (hr.imp hb))
  have probes := records.all (R := fun z a => probeOk z.2.1 z.2.2 a = true) (by
    simpa only [probeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
      List.forall₂_iff_zip, Prod.forall] using Tests.both bits (checksLoad sizes.up q.right.right))
  simpa only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall₂_iff_zip,
    Prod.forall] using (Checks.and ht hs).and probes

/-! ### The certificate is short -/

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
  have hsK : K.size ≤ x.length + 1 := by
    have h := MaximumWeightConnectedSubgraph.size_decodeNat_le (afterFrame x)
    rw [Option.some.inj (decode_pair_fields hx).2] at h
    exact h.trans (Nat.add_le_add_right (length_afterFrame_le x) 1)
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
    refine (length_bitEncode_list_le (m := 4 * (x.length + 1) + 2 + 3 * tasks.length)
      fun a ha => ?_).trans (by simp)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    have h₁ := Nat.size_le_size (show s j ≤ K by have := (hs j).2; omega)
    have h₂ := Nat.size_le_size (hs j).2
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode,
      length_bitEncode_bits, List.length_ofFn]
    omega
  simp only [certificateOf, length_bitEncode_prod]
  nlinarith

/-- **TWO-PROCESSOR TASKS WITH RELEASE DATES `P2|r_i;size_i|Cmax` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorTaskSizeReleaseDates_mem_NP :
    twoProcessorTaskSizeReleaseDatesDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hi : PolyDecodable TwoProcessorTaskSizeReleaseDatesInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn))) hn
  have hc : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list hn)
    (polyDecodable_list (polyDecodable_prod hn
      (polyDecodable_prod hn (polyDecodable_list polyDecodable_bool))))
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ TwoProcessorTaskSizeReleaseDatesFeasible i)
    (check := fun i c => check i c = true) hi hc (Polynomial.C 25 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ => check_sound) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := TwoProcessorTaskSizeReleaseDatesInstance) x <;>
      simp [twoProcessorTaskSizeReleaseDatesDec, hx]
  · obtain ⟨hw, s, hs, hcap⟩ := hg
    exact ⟨certificateOf i.1 s, check_complete hw s hs hcap,
      by simpa using length_certificateOf_le_of_decode hx hw s hs⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDates
