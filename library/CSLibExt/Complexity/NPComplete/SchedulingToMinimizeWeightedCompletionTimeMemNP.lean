/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP

A certificate is a pair `(rows, Ps)`. The row of a task `t` holds its start `σ(t)`, its completion
`C(t)`, its weighted completion `P(t)` and a mask of the tasks running at time `σ(t)` (`1` for a
running task, `0` for another); `Ps` lists the weighted completions. The check `accepts` asks that
the instance is well formed, that `C(t) = σ(t) + l(t)` and `P(t) = C(t) · w(t)` for every task, that
`Ps` lists the weighted completions of the rows, that every mask marks exactly the tasks running at
the start of its task and adds up to at most `m`, and that the weighted completions add up to at
most `K`.

* `accepts_sound`: a passing certificate gives a well-formed instance with an `m`-processor
  schedule of weighted completion time at most `K`. At a time `u` the running tasks are among
  those running at the latest start `σ(t)` of one of them, which the mask of `t` counts.
* `accepts_certificateOf`: a well-formed instance with such a schedule passes the certificate of
  the schedule, which has at most `80 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf`), since every start, completion and weighted completion is at most `K`.
* `acceptsRaw`: the check on raw bit strings, with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`; `rowRaw` checks a task and its row. Sums and
  products of two binary numbers are `polyEncodeAdd` and `polyEncodeMul`, comparisons are
  `polyNatEq` and `polyNatLt`, and the sum of a list of binary numbers is the target that the
  PARTITION-to-SUBSET-SUM map `MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum`
  writes in its first frame. `acceptsRaw_eq` reads the raw check on decoded components, and
  `polyAcceptsRaw` says that it is polynomial-time.

The verifier is written out in the proof of `schedulingToMinimizeWeightedCompletionTime_mem_NP`,
which follows `polyVerify` and the proof of `conjunctiveBooleanQuery_mem_NP` in
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.Complexity.NPComplete.Partition (reduceToSubsetSum)

/-! ### Lists read by index -/

private theorem all_zip_iff {α β : Type} {f : α × β → Bool} (a : α) (b : β) :
    ∀ (L : List α) (M : List β), L.length = M.length →
      ((L.zip M).all f = true ↔ ∀ k < L.length, f (L.getD k a, M.getD k b) = true) := by
  intro L M h
  rw [List.all_eq_true]
  constructor
  · intro H k hk
    have hz : k < (L.zip M).length := by simp only [List.length_zip, h, Nat.min_self]; omega
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (h ▸ hk)]
    exact H _ (List.mem_iff_getElem.2 ⟨k, hz, List.getElem_zip⟩)
  · intro H p hp
    obtain ⟨k, hz, rfl⟩ := List.mem_iff_getElem.1 hp
    have hk : k < L.length := by simp only [List.length_zip, h, Nat.min_self] at hz; omega
    have := H k hk
    rwa [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (h ▸ hk), ← List.getElem_zip] at this

private theorem sum_fin_getD (L : List ℕ) {n : ℕ} (hn : L.length = n) :
    ∑ j : Fin n, L.getD j 0 = L.sum := by
  subst hn
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp

/-! ### The check on decoded instances -/

/-- A row of the certificate for a task `t`: its start `σ(t)`, its completion `C(t)`, its weighted
completion `P(t)` and a mask of the tasks running at time `σ(t)` (`1` for a running task, `0` for
another). -/
private abbrev Row := ℕ × ℕ × ℕ × List ℕ

/-- The check of a certificate `(rows, Ps)`: the instance is well formed; the rows correspond to the
tasks, and the row `(σ, C, P, M)` of a task `(l, w)` has `C = σ + l` and `P = C · w`, and its mask
`M` has one entry per row, `1` at the rows `(σ', C', …)` with `σ' ≤ σ < C'` and `0` at the others,
with sum at most `m`; `Ps` lists the weighted completions `P` of the rows; and they add up to at
most `K`. -/
private def accepts (i : SchedulingToMinimizeWeightedCompletionTimeInstance)
    (c : List Row × List ℕ) : Bool :=
  decide (0 < i.1) && decide (0 < i.2.2) &&
    i.2.1.all (fun p => decide (0 < p.1) && decide (0 < p.2)) &&
    (decide (i.2.1.length = c.1.length) && (i.2.1.zip c.1).all fun p =>
      decide (p.2.2.1 = p.2.1 + p.1.1) && decide (p.2.2.2.1 = p.2.2.1 * p.1.2) &&
        (decide (c.1.length = p.2.2.2.2.length) && (c.1.zip p.2.2.2.2).all fun q =>
          decide (q.2 = if q.1.1 ≤ p.2.1 ∧ p.2.1 < q.1.2.1 then 1 else 0)) &&
        !decide (i.1 < p.2.2.2.2.sum)) &&
    (decide (c.1.length = c.2.length) && (c.1.zip c.2).all fun p => decide (p.1.2.2.1 = p.2)) &&
    !decide (i.2.2 < c.2.sum)

/-! #### Soundness -/

/-- A passing certificate gives a well-formed instance with a feasible schedule: the starts of its
rows. -/
private theorem accepts_sound {i : SchedulingToMinimizeWeightedCompletionTimeInstance}
    {c : List Row × List ℕ} (h : accepts i c = true) :
    WellFormed i ∧ SchedulingToMinimizeWeightedCompletionTimeFeasible i := by
  obtain ⟨m, tasks, K⟩ := i
  obtain ⟨rows, Ps⟩ := c
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, Nat.not_lt] at h
  obtain ⟨⟨⟨⟨⟨hm, hK⟩, hpos⟩, hlr, hrow⟩, hlp, hPs⟩, hobj⟩ := h
  have hrow' := (all_zip_iff (0, 0) (0, 0, 0, []) tasks rows hlr).1 hrow
  have hPs' := (all_zip_iff (0, 0, 0, []) 0 rows Ps hlp).1 hPs
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.not_lt] at hrow' hPs'
  rw [List.all_eq_true] at hpos
  refine ⟨⟨hm, fun p hp => by simpa using hpos p hp, hK⟩, ?_⟩
  -- The rows of the tasks.
  set d : Row := (0, 0, 0, []) with hd
  have hcomp : ∀ t : Fin tasks.length,
      (rows.getD t d).2.1 = (rows.getD t d).1 + taskLength (m, tasks, K) t := fun t => by
    rw [(hrow' t t.isLt).1.1.1]
    simp [taskLength]
  have hprod : ∀ t : Fin tasks.length,
      (rows.getD t d).2.2.1 = (rows.getD t d).2.1 * weight (m, tasks, K) t := fun t => by
    rw [(hrow' t t.isLt).1.1.2]
    simp [weight]
  refine ⟨fun t => (rows.getD t d).1, fun u => ?_, ?_⟩
  · -- At most `m` tasks run at `u`: they all run at the latest start among them.
    by_cases hne : (running (m, tasks, K) (fun t => (rows.getD t d).1) u).Nonempty
    · obtain ⟨t, ht, hmax⟩ :=
        Finset.exists_max_image _ (fun t : Fin tasks.length => (rows.getD t d).1) hne
      have hsub : running (m, tasks, K) (fun t => (rows.getD t d).1) u ⊆
          running (m, tasks, K) (fun t => (rows.getD t d).1) (rows.getD t d).1 := by
        intro j hj
        have hj' := hmax j hj
        simp only [running, Finset.mem_filter, Finset.mem_univ, true_and] at ht hj hj' ⊢
        omega
      obtain ⟨⟨-, hlM, hmask⟩, hcount⟩ := hrow' t t.isLt
      have hmask' := (all_zip_iff d 0 rows (rows.getD t d).2.2.2 hlM).1 hmask
      simp only [decide_eq_true_eq] at hmask'
      have hcard : (running (m, tasks, K) (fun t => (rows.getD t d).1) (rows.getD t d).1).card =
          (rows.getD t d).2.2.2.sum := by
        rw [running, Finset.card_filter,
          ← sum_fin_getD (rows.getD t d).2.2.2 (by rw [← hlM, ← hlr])]
        apply Finset.sum_congr rfl
        intro j _
        rw [hmask' j (by rw [← hlr]; exact j.isLt), hcomp j]
      calc (running (m, tasks, K) (fun t => (rows.getD t d).1) u).card
          ≤ (running (m, tasks, K) (fun t => (rows.getD t d).1) (rows.getD t d).1).card :=
            Finset.card_le_card hsub
        _ = (rows.getD t d).2.2.2.sum := hcard
        _ ≤ m := hcount
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp
  · -- The weighted completion time is at most `K`.
    have hl : rows.length = tasks.length := hlr.symm
    calc weightedCompletionTime (m, tasks, K) (fun t => (rows.getD t d).1)
        = ∑ t : Fin tasks.length, Ps.getD t 0 := by
          apply Finset.sum_congr rfl
          intro t _
          rw [← hcomp t, ← hprod t, hPs' t (by rw [hl]; exact t.isLt)]
      _ = Ps.sum := sum_fin_getD Ps (by omega)
      _ ≤ K := hobj

/-! #### Completeness -/

/-- The certificate of a schedule `σ`: the row of a task `t` holds `σ(t)`, `σ(t) + l(t)`,
`(σ(t) + l(t)) · w(t)` and the mask of the tasks running at time `σ(t)`. -/
private def certificateOf (i : SchedulingToMinimizeWeightedCompletionTimeInstance)
    (σ : Task i → ℕ) : List Row × List ℕ :=
  (List.ofFn fun t => (σ t, σ t + taskLength i t, (σ t + taskLength i t) * weight i t,
      List.ofFn fun j : Task i => if σ j ≤ σ t ∧ σ t < σ j + taskLength i j then 1 else 0),
    List.ofFn fun t => (σ t + taskLength i t) * weight i t)

/-- A well-formed instance with a feasible schedule passes the certificate of the schedule. -/
private theorem accepts_certificateOf {i : SchedulingToMinimizeWeightedCompletionTimeInstance}
    (hw : WellFormed i) {σ : Task i → ℕ} (hcap : ∀ u, (running i σ u).card ≤ i.1)
    (hK : weightedCompletionTime i σ ≤ i.2.2) : accepts i (certificateOf i σ) = true := by
  obtain ⟨m, tasks, K⟩ := i
  obtain ⟨hm, hpos, hK0⟩ := hw
  have hget : ∀ (k : ℕ) (hk : k < tasks.length), tasks.getD k (0, 0) =
      (taskLength (m, tasks, K) ⟨k, hk⟩, weight (m, tasks, K) ⟨k, hk⟩) := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk]
    rfl
  unfold accepts certificateOf
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.not_lt, List.length_ofFn, true_and]
  refine ⟨⟨⟨⟨⟨hm, hK0⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro p hp
    simpa using hpos p hp
  · rw [all_zip_iff (0, 0) (0, 0, 0, []) _ _ (by simp)]
    intro k hk
    rw [hget k hk, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      Nat.not_lt, List.length_ofFn, and_true, true_and]
    constructor
    · -- The mask of the task `k` marks the tasks running at its start.
      rw [all_zip_iff (0, 0, 0, []) 0 _ _ (by simp)]
      intro j hj
      simp only [List.length_ofFn] at hj
      rw [List.getD_eq_getElem _ _ (by simpa using hj),
        List.getD_eq_getElem _ _ (by simpa using hj)]
      simp
    · -- Its entries count the tasks running at its start.
      rw [List.sum_ofFn, ← Finset.card_filter]
      exact hcap _
  · rw [all_zip_iff (0, 0, 0, []) 0 _ _ (by simp)]
    intro k hk
    simp only [List.length_ofFn] at hk
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk),
      List.getElem_ofFn, List.getElem_ofFn]
    simp
  · rw [← sum_fin_getD (n := tasks.length) _ (by simp)]
    have he : ∑ t : Fin tasks.length,
        (List.ofFn fun t => (σ t + taskLength (m, tasks, K) t) * weight (m, tasks, K) t).getD
          t 0 = weightedCompletionTime (m, tasks, K) σ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [he]
    exact hK

/-- The certificate of a schedule of weighted completion time at most `K` has at most
`80 (|x| + 1)²` bits on an encoding `x` of the instance: every start, completion and weighted
completion is at most `K`, and every mask has one entry, `0` or `1`, per task. -/
private theorem length_certificateOf {x : List Bool}
    {i : SchedulingToMinimizeWeightedCompletionTimeInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {σ : Task i → ℕ} (hK : weightedCompletionTime i σ ≤ i.2.2) :
    (bitEncode (certificateOf i σ)).length ≤ 80 * (x.length + 1) ^ 2 := by
  obtain ⟨m, tasks, K⟩ := i
  obtain ⟨-, hpos, -⟩ := hw
  dsimp only at hK
  obtain ⟨-, hrest⟩ := decode_pair_fields hx
  obtain ⟨-, hKx⟩ := decode_pair_fields hrest
  have hKsize : K.size ≤ x.length + 1 := by
    rw [← Option.some.inj hKx, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame (afterFrame x))
    have := length_afterFrame_le (afterFrame x)
    have := length_afterFrame_le x
    omega
  have hn : tasks.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  set B := x.length + 1 with hB
  set n := tasks.length with hn'
  have hmem : ∀ t : Task (m, tasks, K), (taskLength (m, tasks, K) t, weight (m, tasks, K) t) ∈
      tasks := fun t => List.get_mem tasks t
  have hw1 : ∀ t : Task (m, tasks, K), 1 ≤ weight (m, tasks, K) t := fun t => (hpos _ (hmem t)).2
  have hterm : ∀ t : Task (m, tasks, K),
      (σ t + taskLength (m, tasks, K) t) * weight (m, tasks, K) t ≤ K := fun t =>
    le_trans (Finset.single_le_sum (f := fun t => (σ t + taskLength (m, tasks, K) t) *
      weight (m, tasks, K) t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)) hK
  have hC : ∀ t : Task (m, tasks, K), σ t + taskLength (m, tasks, K) t ≤ K := fun t => by
    have := hterm t
    have := hw1 t
    nlinarith
  have hsz : ∀ v ≤ K, v.size ≤ B := fun v hv => le_trans (Nat.size_le_size hv) hKsize
  have hrow : ∀ t : Task (m, tasks, K), (bitEncode (σ t, σ t + taskLength (m, tasks, K) t,
      (σ t + taskLength (m, tasks, K) t) * weight (m, tasks, K) t,
      List.ofFn fun j : Task (m, tasks, K) => if σ j ≤ σ t ∧ σ t < σ j + taskLength (m, tasks, K) j
        then 1 else 0)).length ≤ 6 * B + 3 * n + 3 := by
    intro t
    have hM := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
      (List.ofFn fun j : Task (m, tasks, K) => if σ j ≤ σ t ∧ σ t < σ j + taskLength (m, tasks, K) j
        then 1 else 0) 1 (fun b hb => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
        split_ifs <;> decide)
    have e : ∀ (a b c : ℕ) (d : List ℕ), bitEncode (a, b, c, d) =
        delimit (bitEncode a) ++ (delimit (bitEncode b) ++ (delimit (bitEncode c) ++
          bitEncode d)) := fun _ _ _ _ => rfl
    rw [e]
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    simp only [List.length_ofFn] at hM
    have h1 := hsz (σ t) (by have := hC t; omega)
    have h2 := hsz _ (hC t)
    have h3 := hsz _ (hterm t)
    omega
  have hrows : (bitEncode (certificateOf (m, tasks, K) σ).1).length ≤
      n * (2 * (6 * B + 3 * n + 3) + 1) := by
    rw [certificateOf, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
      List.length_flatMap]
    refine (List.sum_le_length_nsmul _ (2 * (6 * B + 3 * n + 3) + 1) ?_).trans (by simp [hn'])
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ha
    rw [length_delimit]
    have := hrow t
    omega
  have hPs : (bitEncode (certificateOf (m, tasks, K) σ).2).length ≤ n * (2 * B + 1) := by
    have h := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
      (List.ofFn fun t => (σ t + taskLength (m, tasks, K) t) * weight (m, tasks, K) t) B
        (fun v hv => by
          obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hv
          exact hsz _ (hterm t))
    simpa [certificateOf] using h
  have e : bitEncode (certificateOf (m, tasks, K) σ) =
      delimit (bitEncode (certificateOf (m, tasks, K) σ).1) ++
        bitEncode (certificateOf (m, tasks, K) σ).2 := rfl
  rw [e]
  simp only [List.length_append, length_delimit]
  have hnB : n ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have k1 : n * (2 * (6 * B + 3 * n + 3) + 1) ≤ B * (18 * B + 7) := by
    calc n * (2 * (6 * B + 3 * n + 3) + 1) ≤ B * (2 * (6 * B + 3 * B + 3) + 1) :=
          Nat.mul_le_mul hnB (by omega)
      _ = B * (18 * B + 7) := by ring
  have k2 : n * (2 * B + 1) ≤ B * (2 * B + 1) := Nat.mul_le_mul_right _ hnB
  nlinarith

/-! ### The check on raw bit strings -/

/-- The raw check of a task `t` and its row `r`, in the context `δ(m) rows`: the completion is the
start plus the length, the weighted completion is the completion times the weight, the value of the
mask entry at a row `r'` is `1` if the task of `r'` runs at the start of the task of `r` and `0`
otherwise, and the entries of the mask add up to at most `m`. -/
private def rowRaw (c t r : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame r)) =
      decodeNat (encodeNat (decodeNat (firstFrame r) + decodeNat (firstFrame t)))) &&
    decide (decodeNat (firstFrame (afterFrame (afterFrame r))) =
      decodeNat (encodeNat (decodeNat (firstFrame (afterFrame r)) * decodeNat (afterFrame t)))) &&
    all2 (fun r r' b => decide (decodeNat b = decodeNat
      (if !decide (decodeNat (firstFrame r) < decodeNat (firstFrame r')) &&
          decide (decodeNat (firstFrame r) < decodeNat (firstFrame (afterFrame r')))
        then [true] else []))) r (afterFrame c) (afterFrame (afterFrame (afterFrame r))) &&
    !decide (decodeNat (firstFrame c) <
      decodeNat (firstFrame (reduceToSubsetSum (afterFrame (afterFrame (afterFrame r))))))

/-- The check on raw bit strings. A binary number is positive when its value exceeds the value `0`
of the empty bit string. -/
private def acceptsRaw (x w : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    allF (fun _ t => decide (decodeNat [] < decodeNat (firstFrame t)) &&
      decide (decodeNat [] < decodeNat (afterFrame t))) [] (firstFrame (afterFrame x)) &&
    all2 rowRaw (delimit (firstFrame x) ++ firstFrame w) (firstFrame (afterFrame x))
      (firstFrame w) &&
    all2 (fun _ r v => decide (decodeNat (firstFrame (afterFrame (afterFrame r))) = decodeNat v))
      [] (firstFrame w) (afterFrame w) &&
    !decide (decodeNat (afterFrame (afterFrame x)) <
      decodeNat (firstFrame (reduceToSubsetSum (afterFrame w))))

/-- On components that decode, the raw check reads the decoded check. -/
private theorem acceptsRaw_eq {x w : List Bool}
    {i : SchedulingToMinimizeWeightedCompletionTimeInstance} {c : List Row × List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : acceptsRaw x w = accepts i c := by
  obtain ⟨m, tasks, K⟩ := i
  obtain ⟨rows, Ps⟩ := c
  obtain ⟨hmx, hrest⟩ := decode_pair_fields hx
  obtain ⟨htx, hKx⟩ := decode_pair_fields hrest
  obtain ⟨hrw, hpw⟩ := decode_pair_fields hw
  have hm : decodeNat (firstFrame x) = m := Option.some.inj hmx
  have h0 : decodeNat [] = 0 := rfl
  -- A list of binary numbers adds up to the target that the PARTITION-to-SUBSET-SUM map writes.
  have hsum : ∀ {r : List Bool} {L : List ℕ}, bitDecode r = some L →
      decodeNat (firstFrame (reduceToSubsetSum r)) = L.sum := fun h => by
    simp [reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS]
  have h₁ : allF (fun _ t => decide (decodeNat [] < decodeNat (firstFrame t)) &&
      decide (decodeNat [] < decodeNat (afterFrame t))) [] (firstFrame (afterFrame x)) =
      tasks.all fun p => decide (0 < p.1) && decide (0 < p.2) :=
    allF_decode htx fun b a hb => by
      obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
      rw [h0, Option.some.inj hb₁, Option.some.inj hb₂]
  have h₂ := all2_decode (c := delimit (firstFrame x) ++ firstFrame w) htx hrw (P := rowRaw)
    (Q := fun p a => decide (a.2.1 = a.1 + p.1) && decide (a.2.2.1 = a.2.1 * p.2) &&
      (decide (rows.length = a.2.2.2.length) && (rows.zip a.2.2.2).all fun q =>
        decide (q.2 = if q.1.1 ≤ a.1 ∧ a.1 < q.1.2.1 then 1 else 0)) &&
      !decide (m < a.2.2.2.sum))
    fun t r p a ht hr => by
      obtain ⟨hl, hwt⟩ := decode_pair_fields ht
      obtain ⟨hσ, hrest⟩ := decode_pair_fields hr
      obtain ⟨hC, hrest'⟩ := decode_pair_fields hrest
      obtain ⟨hP, hM⟩ := decode_pair_fields hrest'
      have e₁ : decodeNat (firstFrame r) = a.1 := Option.some.inj hσ
      rw [rowRaw, firstFrame_delimit, afterFrame_delimit, hm, hsum hM, Option.some.inj hl,
        Option.some.inj hwt, e₁, Option.some.inj hC, Option.some.inj hP, decode_encodeNat,
        decode_encodeNat]
      congr 2
      -- The mask entries.
      refine all2_decode (Q := fun a' v => decide (v = if a'.1 ≤ a.1 ∧ a.1 < a'.2.1 then 1 else 0))
        hrw hM fun r' b a' v hr' hb => ?_
      obtain ⟨hσ', hrest''⟩ := decode_pair_fields hr'
      obtain ⟨hC', -⟩ := decode_pair_fields hrest''
      rw [e₁, Option.some.inj hσ', Option.some.inj hC', Option.some.inj hb]
      by_cases hrun : a'.1 ≤ a.1 ∧ a.1 < a'.2.1
      · have hif : (!decide (a.1 < a'.1) && decide (a.1 < a'.2.1)) = true := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq]
          omega
        rw [hif]
        simp only [hrun, and_self, ite_true]
        rfl
      · have hif : (!decide (a.1 < a'.1) && decide (a.1 < a'.2.1)) = false := by
          simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
            decide_eq_false_iff_not]
          omega
        rw [hif]
        simp only [hrun, Bool.false_eq_true, ite_false]
        rfl
  have h₃ := all2_decode (c := []) hrw hpw
    (P := fun _ r v => decide (decodeNat (firstFrame (afterFrame (afterFrame r))) = decodeNat v))
    (Q := fun r v => decide (r.2.2.1 = v)) fun r v a b hr hv => by
      obtain ⟨-, hrest⟩ := decode_pair_fields hr
      obtain ⟨-, hrest'⟩ := decode_pair_fields hrest
      obtain ⟨hP, -⟩ := decode_pair_fields hrest'
      rw [Option.some.inj hP, Option.some.inj hv]
  rw [acceptsRaw, h₁, h₂, h₃, h0, hm, Option.some.inj hKx, hsum hpw]
  rfl

/-- The raw check is polynomial-time on polynomial-time arguments. -/
private theorem polyAcceptsRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => acceptsRaw (X s) (W s) := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  have hsum := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum
  have hnil : IsPolyTime fun _ : List Bool => ([] : List Bool) := polyConst []
  have hpos : ∀ {f : List Bool → List Bool}, IsPolyTime f →
      IsPolyTime fun s => decide (decodeNat [] < decodeNat (f s)) := fun hf => polyNatLt hnil hf
  -- The pieces of the instance and the certificate.
  have hm := hX.comp ff
  have hT := (hX.comp af).comp ff
  have hK := (hX.comp af).comp af
  have hR := hW.comp ff
  have hPs := hW.comp af
  -- The row check, on `δ(c) δ(t) r`.
  have prow : IsPolyTime fun s => rowRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hc := ff
    have ht := af.comp ff
    have hr := af.comp af
    have hM := ((hr.comp af).comp af).comp af
    have hlt₁ := polyNatLt (ff.comp ff) ((af.comp ff).comp ff)
    have hlt₂ := polyNatLt (ff.comp ff) (((af.comp ff).comp af).comp ff)
    unfold rowRaw
    refine combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatEq ((hr.comp af).comp ff) (polyEncodeAdd (hr.comp ff) (ht.comp ff)))
      (polyNatEq (((hr.comp af).comp af).comp ff)
        (polyEncodeMul ((hr.comp af).comp ff) (ht.comp af))))
      (polyAll2 ?_ hr (hc.comp af) hM))
      (polyNotB (polyNatLt (hc.comp ff) ((hM.comp hsum).comp ff)))
    -- The mask entry, on `δ(r) δ(r') b`.
    exact polyNatEq (af.comp af)
      (polyIte (combine Bool.and (polyNotB hlt₁) hlt₂) (polyConst [true]) (polyConst []))
  have p₁ : IsPolyTime fun s => decide (decodeNat [] < decodeNat (firstFrame (afterFrame s))) &&
      decide (decodeNat [] < decodeNat (afterFrame (afterFrame s))) :=
    combine Bool.and (hpos (af.comp ff)) (hpos (af.comp af))
  have p₃ : IsPolyTime fun s => decide (decodeNat (firstFrame (afterFrame (afterFrame
      (firstFrame (afterFrame s))))) = decodeNat (afterFrame (afterFrame s))) :=
    polyNatEq ((((af.comp ff).comp af).comp af).comp ff) (af.comp af)
  have q₁ := polyAllF (P := fun _ t => decide (decodeNat [] < decodeNat (firstFrame t)) &&
    decide (decodeNat [] < decodeNat (afterFrame t))) p₁ hnil hT
  have q₂ := polyAll2 (P := rowRaw) prow (polyPack hm hR) hT hR
  have q₃ := polyAll2 (P := fun _ r v => decide (decodeNat (firstFrame (afterFrame (afterFrame r)))
    = decodeNat v)) p₃ hnil hR hPs
  have q₄ := polyNotB (polyNatLt hK ((hPs.comp hsum).comp ff))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hpos hm) (hpos hK)) q₁) q₂) q₃) q₄
  simp only [Function.comp_def] at h
  exact h

/-! ### Membership in NP -/

/-- **SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
theorem schedulingToMinimizeWeightedCompletionTime_mem_NP :
    schedulingToMinimizeWeightedCompletionTimeDec ∈ Cslib.Complexity.NP := by
  classical
  have hnat := polyDecodable_nat
  have hI : PolyDecodable SchedulingToMinimizeWeightedCompletionTimeInstance :=
    polyDecodable_prod hnat (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hnat hnat))
      hnat)
  have hC : PolyDecodable (List Row × List ℕ) :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hnat (polyDecodable_prod hnat
      (polyDecodable_prod hnat (polyDecodable_list hnat))))) (polyDecodable_list hnat)
  -- The verifier reads the instance and the certificate from the two blocks of its input, and
  -- runs the raw check when both decode.
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hV : IsPolyTime fun s => acceptsRaw (unframeBits (firstFrame s))
      (unframeBits (afterFrame s)) &&
      ((bitDecode (α := SchedulingToMinimizeWeightedCompletionTimeInstance)
        (unframeBits (firstFrame s))).isSome &&
      (bitDecode (α := List Row × List ℕ) (unframeBits (afterFrame s))).isSome) :=
    combine Bool.and (polyAcceptsRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu))
      (combine Bool.and (hI _ (polyFirstFrame.comp hu)) (hC _ (polyAfterFrame.comp hu)))
  refine ⟨Polynomial.C 80 * (Polynomial.X + 1) ^ 2, fun q => acceptsRaw q.1 q.2 &&
    ((bitDecode (α := SchedulingToMinimizeWeightedCompletionTimeInstance) q.1).isSome &&
      (bitDecode (α := List Row × List ℕ) q.2).isSome), polyFromRaw hV fun q => ?_, fun x => ?_⟩
  · obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  · cases hx : bitDecode (α := SchedulingToMinimizeWeightedCompletionTimeInstance) x with
    | none => simp [schedulingToMinimizeWeightedCompletionTimeDec, hx]
    | some i =>
      simp only [schedulingToMinimizeWeightedCompletionTimeDec, hx, decide_eq_true_eq,
        Option.isSome_some, Bool.true_and]
      constructor
      · rintro ⟨hw, σ, hcap, hK⟩
        refine ⟨bitEncode (certificateOf i σ), by simpa using length_certificateOf hx hw hK, ?_⟩
        rw [acceptsRaw_eq hx (bitDecode_bitEncode _), accepts_certificateOf hw hcap hK]
        simp
      · rintro ⟨w, -, hv⟩
        cases hc : bitDecode (α := List Row × List ℕ) w with
        | none => simp [hc] at hv
        | some c =>
          rw [acceptsRaw_eq hx hc] at hv
          exact accepts_sound (by simpa [hc] using hv)

end MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime
