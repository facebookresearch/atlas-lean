/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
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
* `checkPoly`: decoded-input tests check tasks and rows in lockstep. Removing the outer
  row frames lets the distinct-pairs test of `MinimumEquivalentDigraph` check the whole
  certificate, including pairs written with noncanonical binary encodings.
* `unitDedicatedProcessorMakespan_mem_NP`: UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with makespan
  bound belongs to NP.

The certificate length argument adapts the pair bound of `ConjunctiveBooleanQueryMemNP.lean`
by summing over the rows.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open DecodedInputTests
open ConjunctiveBooleanQuery (length_encode_pairs_le)
open MinimumEquivalentDigraph (size_decodeNat_le)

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

/-! ### Polynomial-time tests on decoded inputs -/

-- Removing the row frames leaves the raw encodings of all the pairs, in order.
private theorem checkDistinct : Checks (fun z : UnitDedicatedProcessorInstance × Certificate =>
    z.2.flatten.Nodup) := by
  obtain ⟨_, hp, spec⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine ⟨_, (polyAfterFrame.comp hu).comp hp, ?_⟩
  intro s z hz
  apply spec
  obtain ⟨rs, he, hrs⟩ := (KAnonymity.bitDecode_list_iff _ _).mp (decode_pair_fields hz).2
  rw [Function.comp_apply, he, KAnonymity.unframeBits_frames, KAnonymity.bitDecode_list_iff]
  clear he hz
  generalize z.2 = W at hrs ⊢
  induction hrs with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons hr _ ih =>
    obtain ⟨cs, hcs, hf⟩ := ih
    obtain ⟨ds, rfl, hds⟩ := (KAnonymity.bitDecode_list_iff _ _).mp hr
    exact ⟨ds ++ cs, by simp [hcs], List.rel_append hds hf⟩

private theorem checkPoly : Checks (fun z : UnitDedicatedProcessorInstance × Certificate =>
    check z.1 z.2 = true) := by
  have h := Reads.self (α := UnitDedicatedProcessorInstance × Certificate)
  have hm := h.fst.fst
  have hK := h.fst.snd.snd
  have hfs := h.fst.snd.fst
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall,
    ← List.forall₂_iff_zip, and_assoc]
  apply Checks.and (Checks.lt (Reads.const 0) hm)
  apply Checks.and (Checks.lt (Reads.const 0) hK)
  apply Checks.and
  · apply Checks.all hfs
    simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    apply Checks.and (Decoded.Reads.ltLen (Reads.const 0) Reads.self.snd)
    apply Checks.all Reads.self.snd
    exact Checks.lt Reads.self.snd hm.lift.lift
  refine Checks.and ?_ checkDistinct
  apply BusRouting.Reads.zip hfs h.snd
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  apply Checks.and
  · simp only [@Prod.forall ℕ (ℕ × ℕ), ← List.forall₂_iff_zip]
    apply BusRouting.Reads.zip Reads.self.snd.fst Reads.self.snd.snd
    simp only [pairOk, Bool.and_eq_true, decide_eq_true_eq]
    exact (Checks.eq Reads.self.snd.fst Reads.self.snd.snd.fst).and
      (Checks.lt Reads.self.snd.snd.snd hK.lift.lift)
  · apply Checks.all Reads.self.snd.snd
    apply Checks.all Reads.self.fst.snd.snd
    exact Checks.eq Reads.self.fst.snd.snd Reads.self.snd.snd

/-! ### The certificate is short -/

private theorem length_encode_rows_le (W : Certificate) (a b : ℕ)
    (h : ∀ r ∈ W, ∀ p ∈ r, p.1.size ≤ a ∧ p.2.size ≤ b) :
    (bitEncode W).length ≤ 2 * ((W.map List.length).sum * (4 * a + 2 * b + 3)) + W.length := by
  induction W with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons r W ih =>
    have hr := length_encode_pairs_le r a b (h r (by simp))
    have hW := ih fun r' hr' => h r' (by simp [hr'])
    rw [Cslib.Complexity.PolyTimeKit.length_bitEncode_cons]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
    omega

/-- **The certificate is short.** The certificate of a schedule within the bound `K` of a
well-formed instance is at most `9 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : UnitDedicatedProcessorInstance} (hx : bitDecode x = some i) (hw : WellFormed i)
    {s : Fin i.2.1.length → ℕ} (hs : ∀ j, s j + 1 ≤ i.2.2) :
    (bitEncode (certificateOf i.2.1 s)).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨m, fs, K⟩ := i
  obtain ⟨Mp, r₁, rfl, hMp, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Fp, Kp, rfl, hFp, hKp⟩ := decoded_pair_parts hr₁
  have em : decodeNat Mp = m := Option.some.inj hMp
  have ek : decodeNat Kp = K := Option.some.inj hKp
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
  have hn := polyDecodable_nat
  have hrows := polyDecodable_list (polyDecodable_list hn)
  have hi : PolyDecodable UnitDedicatedProcessorInstance :=
    polyDecodable_prod hn (polyDecodable_prod hrows hn)
  have hc : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hn))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ UnitDedicatedProcessorMakespanFeasible i)
    (check := fun i W => check i W = true) hi hc (Polynomial.C 9 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := UnitDedicatedProcessorInstance) x <;>
      simp [unitDedicatedProcessorMakespanDec, hx]
  · obtain ⟨hw, s, hs, hd⟩ := hg
    exact ⟨certificateOf i.2.1 s, check_complete hw hs hd,
      by simpa using length_certificateOf_le_of_decode hx hw hs⟩

end MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan
