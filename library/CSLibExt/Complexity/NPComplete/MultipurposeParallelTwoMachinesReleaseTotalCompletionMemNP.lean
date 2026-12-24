/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# MPM PARALLEL MACHINES `PMPM2|rᵢ|ΣCᵢ` belongs to NP
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible MPMWellFormed
  IsMPMJobShopSchedule)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)
open ResourceConstrainedScheduling (decodeNat_eq_of_decode polyAddEq)

private abbrev Inst := MultipurposeParallelTwoMachinesReleaseTotalCompletionInstance

/-- A certificate row: a machine and a start, then a completion time and the running total of the
completion times. -/
private abbrev Row := Prod (ℕ × ℕ) (ℕ × ℕ)

/-- The row that closes the running totals. Its machine is `0`, which the test rejects in the row
of a job. -/
private def stop : Row := ((0, 0), 0, 0)

/-- A row against the operation `(p, μ)` of its job, with `m` machines: the machines of `μ` lie in
`{1, …, m}`, the row's machine is one of them, and the completion is the start plus `p`. -/
private def opFits (m : ℕ) (r : Row) (o : ℕ × List ℕ) : Bool :=
  o.2.all (fun M => decide (0 < M) && !decide (m < M)) &&
    o.2.any (fun M => decide (M = r.1.1)) && decide (r.1.2 + o.1 = r.2.1)

/-- A row against its job, with `m` machines and the bound `K`: the job has one operation, which
the row fits, and the running total is at most `K`. -/
private def jobFits (m K : ℕ) (job : List (ℕ × List ℕ)) (r : Row) : Bool :=
  decide (job.length = 1) && job.all (opFits m r) && !decide (K < r.2.2)

/-- Consecutive rows: the second adds its completion time to the first's running total, unless it
is on machine `0`, as `stop` is. -/
private def adds (a b : Row) : Bool :=
  decide (b.1.1 = 0) || decide (a.2.2 + b.2.1 = b.2.2)

/-- Both rows have positive length, and their intervals from start to completion meet. -/
private def overlap (a b : Row) : Bool :=
  decide (a.1.2 < a.2.1) && decide (b.1.2 < b.2.1) && decide (b.1.2 < a.2.1) &&
    decide (a.1.2 < b.2.1)

/-- Two rows with different running totals on one machine do not overlap. -/
private def apart (a b : Row) : Bool :=
  decide (a.2.2 = b.2.2) || !decide (a.1.1 = b.1.1) || !overlap a b

/-- The verifier's test on a decoded instance and a decoded list of rows. -/
private def test (i : Inst) (rs : List Row) : Bool :=
  decide (i.1.1 = 2) && List.all₂ (jobFits i.1.1 i.1.2.2) i.1.2.1 rs &&
    List.all₂ (fun q b => !decide (b.1.2 < q)) i.2 rs &&
    List.all₂ adds (stop :: rs) (rs ++ [stop]) && rs.all fun a => rs.all (apart a)

/-! ### The test on decoded rows -/

/-- The operation of a job with one operation. -/
private def op {i : Inst} (h : ∀ job ∈ i.1.2.1, job.length = 1) (j : Fin i.1.2.1.length) :
    Operation i.1 :=
  ⟨j, 0, Nat.lt_of_lt_of_eq Nat.one_pos (h _ (List.get_mem i.1.2.1 j)).symm⟩

private theorem op_eq {i : Inst} (h : ∀ job ∈ i.1.2.1, job.length = 1) (t : Operation i.1) :
    op h t.1 = t := by
  obtain ⟨j, k⟩ := t
  have hk : k.val < 1 := h _ (List.get_mem _ _) ▸ k.isLt
  simp only [op, Sigma.mk.injEq, heq_eq_eq, true_and]
  exact Fin.ext (Nat.lt_one_iff.mp hk).symm

/-- With one operation per job, the operations are the jobs. -/
private def opEquiv {i : Inst} (h : ∀ job ∈ i.1.2.1, job.length = 1) :
    Operation i.1 ≃ Fin i.1.2.1.length :=
  ⟨Sigma.fst, op h, op_eq h, fun _ => rfl⟩

private theorem sum_ops {i : Inst} (h : ∀ job ∈ i.1.2.1, job.length = 1)
    (f : Operation i.1 → ℕ) : ∑ t, f t = ∑ j, f (op h j) :=
  Fintype.sum_equiv (opEquiv h) f _ fun t => congrArg f (op_eq h t).symm

/-- The facts that the running-total test gives, one adjacent pair at a time. -/
private theorem adds_at {n : ℕ} (r : Fin n → Row)
    (h : List.all₂ adds (stop :: List.ofFn r) (List.ofFn r ++ [stop]) = true)
    (k : ℕ) (hk : k < n) :
    adds ((stop :: List.ofFn r)[k]'(by simp; omega)) (r ⟨k, hk⟩) = true := by
  have e : (List.ofFn r ++ [stop])[k]'(by simp; omega) = r ⟨k, hk⟩ := by
    rw [List.getElem_append_left (by simpa using hk), List.getElem_ofFn]
  have := (List.forall₂_iff_get.mp ((List.all₂_eq_true _ _).mp h)).2 k (by simp; omega)
    (by simp; omega)
  simpa [e] using this

/-- The running totals of rows that pass the test are the prefix sums of their completion
times. -/
private theorem total_eq {n : ℕ} (r : Fin n → Row) (hm : ∀ j, (r j).1.1 ≠ 0)
    (h : List.all₂ adds (stop :: List.ofFn r) (List.ofFn r ++ [stop]) = true) :
    ∀ (k : ℕ) (hk : k < n),
      (r ⟨k, hk⟩).2.2 = ((List.ofFn fun j => (r j).2.1).take (k + 1)).sum := by
  have step (k : ℕ) (hk : k < n) :
      ((stop :: List.ofFn r)[k]'(by simp; omega)).2.2 + (r ⟨k, hk⟩).2.1 = (r ⟨k, hk⟩).2.2 := by
    have := adds_at r h k hk
    simp only [adds, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left (hm _)
  intro k hk
  induction k with
  | zero =>
    have h₀ := step 0 hk
    rw [List.sum_take_succ _ _ (by simpa using hk)]
    simp only [List.getElem_cons_zero, stop, zero_add] at h₀
    simp [h₀]
  | succ k ih =>
    have h₁ := step (k + 1) hk
    rw [List.sum_take_succ _ _ (by simpa using hk), ← ih (by omega)]
    simp only [List.getElem_cons_succ, List.getElem_ofFn] at h₁
    simp [h₁]

/-- Running totals grow by at least the later row's completion time. -/
private theorem total_lt {n : ℕ} (r : Fin n → Row) (hm : ∀ j, (r j).1.1 ≠ 0)
    (h : List.all₂ adds (stop :: List.ofFn r) (List.ofFn r ++ [stop]) = true)
    {j j' : Fin n} (hj : j < j') (hpos : 0 < (r j').2.1) : (r j).2.2 < (r j').2.2 := by
  have hsum := List.sum_take_succ (List.ofFn fun j => (r j).2.1) j' (by simp)
  have hle : ((List.ofFn fun j => (r j).2.1).take (j + 1)).sum ≤
      ((List.ofFn fun j => (r j).2.1).take j').sum :=
    ((List.take_prefix_take_left (by omega)).sublist).sum_le_sum fun _ _ => Nat.zero_le _
  rw [total_eq r hm h j j.isLt, total_eq r hm h j' j'.isLt]
  simp only [List.getElem_ofFn, Fin.eta] at hsum
  omega

private theorem feasible_of_test (i : Inst) (r : Fin i.1.2.1.length → Row)
    (hc : test i (List.ofFn r) = true) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesReleaseTotalCompletionFeasible i := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hm, hjobs⟩, hrel⟩, hchain⟩, hpairs⟩ := hc
  have hlen : i.2.length = i.1.2.1.length := by
    simpa using (List.forall₂_iff_get.mp ((List.all₂_eq_true _ _).mp hrel)).1
  have hfit (j : Fin i.1.2.1.length) : jobFits i.1.1 i.1.2.2 i.1.2.1[j.val] (r j) = true := by
    simpa using (List.forall₂_iff_get.mp ((List.all₂_eq_true _ _).mp hjobs)).2 j j.isLt (by simp)
  have hrel' (j : Fin i.1.2.1.length) : i.2[j.val]'(hlen.symm ▸ j.isLt) ≤ (r j).1.2 := by
    simpa using
      (List.forall₂_iff_get.mp ((List.all₂_eq_true _ _).mp hrel)).2 j (hlen.symm ▸ j.isLt)
        (by simp)
  simp only [jobFits, opFits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, hm] at hfit
  simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    at hpairs
  have hone (job) (hjob : job ∈ i.1.2.1) : job.length = 1 := by
    obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    exact (hfit j).1.1
  -- The checks on the operation of job `j`.
  have hop (j : Fin i.1.2.1.length) (o) (ho : o ∈ i.1.2.1.get j) :
      (∀ M ∈ o.2, 0 < M ∧ M ≤ 2) ∧ (r j).1.1 ∈ o.2 ∧ (r j).1.2 + o.1 = (r j).2.1 := by
    obtain ⟨⟨-, hall⟩, -⟩ := hfit j
    obtain ⟨⟨hμ, M, hM, hMr⟩, hadd⟩ := hall o ho
    exact ⟨hμ, hMr ▸ hM, hadd⟩
  have hmach (j : Fin i.1.2.1.length) : (r j).1.1 ≠ 0 := by
    have hj : 0 < (i.1.2.1.get j).length := by rw [hone _ (List.get_mem _ _)]; exact Nat.one_pos
    obtain ⟨hμ, hM, -⟩ := hop j _ (List.getElem_mem hj)
    exact (hμ _ hM).1.ne'
  have hfin (t : Operation i.1) : (r t.1).1.2 + opLength i.1 t = (r t.1).2.1 :=
    (hop t.1 _ (List.get_mem _ _)).2.2
  refine ⟨⟨⟨hm, fun job hjob => List.ne_nil_of_length_pos (by rw [hone job hjob]; exact
    Nat.one_pos), fun job hjob o ho => ?_, fun job hjob o ho M hM => ?_⟩, hone, hlen⟩, ?_⟩
  · obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    exact List.ne_nil_of_mem (hop j o ho).2.1
  · obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    have := (hop j o ho).1 M hM
    rw [hm]
    omega
  refine ⟨fun t => (r t.1).1.1, fun t => (r t.1).1.2, ⟨fun t => (hop t.1 _ (List.get_mem _ _)).2.1,
    fun t t' hne heq hp hp' => ?_, fun j k k' hk => ?_⟩, fun t => ?_, ?_⟩
  · -- Different operations are different jobs, and have different running totals.
    have hjj : t.1 ≠ t'.1 := fun e => hne (by rw [← op_eq hone t, ← op_eq hone t', e])
    have hf := hfin t
    have hf' := hfin t'
    have htot : (r t.1).2.2 ≠ (r t'.1).2.2 := by
      rcases lt_or_gt_of_ne hjj with hlt | hlt
      · exact (total_lt r hmach hchain hlt (by omega)).ne
      · exact (total_lt r hmach hchain hlt (by omega)).ne'
    have hap := hpairs (t.1) (t'.1)
    simp only [apart, overlap, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at hap
    beta_reduce at heq ⊢
    omega
  · have h1 := hone _ (List.get_mem i.1.2.1 j)
    have := k'.isLt
    omega
  · rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact t.1.isLt)]
    exact hrel' t.1
  · rw [sum_ops hone]
    simp only [hfin]
    rcases Nat.eq_zero_or_pos i.1.2.1.length with hn | hn
    · simp [hn]
    · have hlast := total_eq r hmach hchain _ (Nat.sub_lt hn Nat.one_pos)
      rw [Nat.sub_add_cancel hn, List.take_of_length_le (by simp), List.sum_ofFn] at hlast
      simp only [op]
      rw [← hlast]
      exact (hfit _).2

/-- The rows of a schedule: each job's machine and start, its completion time, and the running
total of the completion times. -/
private def rowsOf {i : Inst} (h : ∀ job ∈ i.1.2.1, job.length = 1) (a σ : Operation i.1 → ℕ)
    (j : Fin i.1.2.1.length) : Row :=
  ((a (op h j), σ (op h j)), σ (op h j) + opLength i.1 (op h j),
    ((List.ofFn fun k => σ (op h k) + opLength i.1 (op h k)).take (j.val + 1)).sum)

private theorem test_of_feasible {i : Inst} (hw : WellFormed i)
    (hf : MultipurposeParallelTwoMachinesReleaseTotalCompletionFeasible i) :
    ∃ r : Fin i.1.2.1.length → Row, test i (List.ofFn r) = true := by
  obtain ⟨⟨hm, -, -, hM⟩, hone, hlen⟩ := hw
  obtain ⟨a, σ, ⟨helig, hdisj, -⟩, hrel, hsum⟩ := hf
  have htot : (List.ofFn fun k => σ (op hone k) + opLength i.1 (op hone k)).sum ≤ i.1.2.2 := by
    rw [List.sum_ofFn, ← sum_ops hone fun t => σ t + opLength i.1 t]
    exact hsum
  refine ⟨rowsOf hone a σ, ?_⟩
  have hjobs : List.all₂ (jobFits i.1.1 i.1.2.2) i.1.2.1 (List.ofFn (rowsOf hone a σ)) = true := by
    refine (List.all₂_eq_true _ _).mpr (List.forall₂_iff_get.mpr ⟨by simp, fun k hk _ => ?_⟩)
    suffices key : jobFits i.1.1 i.1.2.2 (i.1.2.1.get ⟨k, hk⟩) (rowsOf hone a σ ⟨k, hk⟩) = true by
      simpa using key
    generalize (⟨k, hk⟩ : Fin i.1.2.1.length) = j
    have h1 := hone _ (List.get_mem i.1.2.1 j)
    have hmem (o) (ho : o ∈ i.1.2.1.get j) : o = (i.1.2.1.get j)[0]'(by omega) := by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ho
      obtain rfl : k = 0 := by omega
      rfl
    have hel : a (op hone j) ∈ ((i.1.2.1.get j)[0]'(by omega)).2 := helig (op hone j)
    have hle := ((List.take_sublist (j.val + 1)
      (List.ofFn fun k => σ (op hone k) + opLength i.1 (op hone k))).sum_le_sum
        fun _ _ => Nat.zero_le _).trans htot
    simp only [jobFits, opFits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨by simpa using h1, fun o ho => ?_⟩, hle⟩
    obtain rfl := hmem o ho
    refine ⟨⟨fun M hM' => ?_, ⟨_, hel, rfl⟩⟩, rfl⟩
    have := hM _ (List.get_mem i.1.2.1 j) _ (List.getElem_mem _) M hM'
    omega
  have hrels : List.all₂ (fun q b => !decide (b.1.2 < q)) i.2
      (List.ofFn (rowsOf hone a σ)) = true := by
    refine (List.all₂_eq_true _ _).mpr (List.forall₂_iff_get.mpr ⟨by simpa using hlen,
      fun k hk hk' => ?_⟩)
    have := hrel (op hone ⟨k, by simpa using hk'⟩)
    rw [show (op hone ⟨k, _⟩).1.val = k from rfl, List.getD_eq_getElem _ _ hk] at this
    simpa [rowsOf, op] using this
  have hchain : List.all₂ adds (stop :: List.ofFn (rowsOf hone a σ))
      (List.ofFn (rowsOf hone a σ) ++ [stop]) = true := by
    refine (List.all₂_eq_true _ _).mpr (List.forall₂_iff_get.mpr ⟨by simp, fun k hk hk' => ?_⟩)
    simp only [List.length_cons, List.length_ofFn] at hk
    rw [List.get_eq_getElem, List.get_eq_getElem]
    rcases Nat.lt_or_ge k i.1.2.1.length with hkn | hkn
    · rw [List.getElem_append_left (by simpa using hkn), List.getElem_ofFn]
      simp only [adds, Bool.or_eq_true, decide_eq_true_eq]
      right
      have hs := List.sum_take_succ
        (List.ofFn fun k => σ (op hone k) + opLength i.1 (op hone k)) k (by simpa using hkn)
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, stop, rowsOf, zero_add, hs, List.take_zero,
          List.sum_nil, List.getElem_ofFn]
      | succ k =>
        rw [List.getElem_cons_succ, List.getElem_ofFn]
        simp only [rowsOf, hs, List.getElem_ofFn]
    · obtain rfl : k = i.1.2.1.length := by omega
      rw [List.getElem_append_right (by simp)]
      simp [adds, stop]
  have hpairs : ((List.ofFn (rowsOf hone a σ)).all fun x =>
      (List.ofFn (rowsOf hone a σ)).all (apart x)) = true := by
    simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    intro j j'
    rcases eq_or_ne j j' with rfl | hjj
    · simp [apart]
    have hne : op hone j ≠ op hone j' := fun e => hjj (congrArg Sigma.fst e)
    simp only [apart, overlap, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
    dsimp only [rowsOf]
    by_cases hmac : a (op hone j) = a (op hone j')
    · by_cases hp : 0 < opLength i.1 (op hone j)
      · by_cases hp' : 0 < opLength i.1 (op hone j')
        · have := hdisj _ _ hne hmac hp hp'
          omega
        · omega
      · omega
    · exact Or.inl (Or.inr hmac)
  unfold test
  rw [hjobs, hrels, hchain, hpairs]
  simp [hm]

/-! ### Verification on the given encodings -/

/-- The two parts of the encoding of a pair: its first frame and the rest. -/
private def halves (p : List Bool) : List Bool × List Bool := (firstFrame p, afterFrame p)

/-- Two numbers read from the encoding of a pair. -/
private def readPair : List Bool → ℕ × ℕ := Prod.map decodeNat decodeNat ∘ halves

/-- A row read from its encoding, a pair of pairs. -/
private def readRow : List Bool → Row := Prod.map readPair readPair ∘ halves

private theorem readPair_eq {p : List Bool} {m n : ℕ} (h : bitDecode p = some (m, n)) :
    readPair p = (m, n) :=
  Prod.ext (decodeNat_eq_of_decode (decode_pair_fields h).1)
    (decodeNat_eq_of_decode (decode_pair_fields h).2)

private theorem readRow_eq {p : List Bool} {r : Row} (h : bitDecode p = some r) :
    readRow p = r :=
  Prod.ext (readPair_eq (decode_pair_fields (a := r.1) (b := r.2) h).1)
    (readPair_eq (decode_pair_fields (a := r.1) (b := r.2) h).2)

/-- `opFits` on encodings; the context holds the number of machines, then the row. -/
private def rawOp (c o : List Bool) : Bool :=
  allF (fun m M => decide (0 < decodeNat M) && !decide (decodeNat m < decodeNat M))
      (firstFrame c) (afterFrame o) &&
    anyF (fun row M => decide (decodeNat M = (readRow row).1.1)) (afterFrame c) (afterFrame o) &&
    decide ((readRow (afterFrame c)).1.2 + decodeNat (firstFrame o) =
      (readRow (afterFrame c)).2.1)

/-- `jobFits` on encodings; the context holds the number of machines, then the bound. -/
private def rawJob (c job row : List Bool) : Bool :=
  frameCountEq [true] job && allF rawOp (delimit (firstFrame c) ++ row) job &&
    !decide (decodeNat (afterFrame c) < (readRow row).2.2)

private def rawRel (x w : List Bool) : Bool :=
  all2 (fun _ q b => !decide ((readRow b).1.2 < decodeNat q)) [] (afterFrame x) w

private def rawPairs (w : List Bool) : Bool :=
  allF (fun rows a => allF (fun u v => apart (readRow u) (readRow v)) a rows) w w

private def rawTest (x w : List Bool) : Bool :=
  decide (decodeNat (firstFrame (firstFrame x)) = 2) &&
    all2 rawJob (delimit (firstFrame (firstFrame x)) ++ afterFrame (afterFrame (firstFrame x)))
      (firstFrame (afterFrame (firstFrame x))) w &&
    rawRel x w &&
    -- `adds` along the rows, with the frame of `stop` before the first row and after the last.
    all2 (fun _ a b => adds (readRow a) (readRow b)) [] (delimit (bitEncode stop) ++ w)
      (w ++ delimit (bitEncode stop)) && rawPairs w

private theorem rawOp_eq {c o : List Bool} {m : ℕ} {r : Row} {op : ℕ × List ℕ}
    (hm : bitDecode (firstFrame c) = some m) (hr : bitDecode (afterFrame c) = some r)
    (ho : bitDecode o = some op) : rawOp c o = opFits m r op := by
  obtain ⟨hp, hμ⟩ := decode_pair_fields (a := op.1) (b := op.2) ho
  rw [rawOp, opFits, readRow_eq hr, decodeNat_eq_of_decode hp,
    allF_decode (Q := fun M => decide (0 < M) && !decide (m < M)) hμ fun b M hb => by
      rw [decodeNat_eq_of_decode hb, decodeNat_eq_of_decode hm],
    anyF_decode (Q := fun M => decide (M = r.1.1)) hμ fun b M hb => by
      rw [decodeNat_eq_of_decode hb, readRow_eq hr]]

private theorem rawJob_eq {c job row : List Bool} {m K : ℕ} {js : List (ℕ × List ℕ)} {r : Row}
    (hm : bitDecode (firstFrame c) = some m) (hK : bitDecode (afterFrame c) = some K)
    (hj : bitDecode job = some js) (hr : bitDecode row = some r) :
    rawJob c job row = jobFits m K js r := by
  rw [rawJob, jobFits, frameCountEq_decode hj, readRow_eq hr, decodeNat_eq_of_decode hK,
    allF_decode (Q := opFits m r) hj fun o op ho =>
      rawOp_eq (by rwa [firstFrame_delimit]) (by rwa [afterFrame_delimit]) ho]
  rfl

private theorem rawTest_eq {x w : List Bool} {i : Inst} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) : rawTest x w = test i rs := by
  obtain ⟨hi, hrel⟩ := decode_pair_fields hx
  obtain ⟨hm, hjK⟩ := decode_pair_fields hi
  obtain ⟨hjobs, hK⟩ := decode_pair_fields hjK
  have hstop : bitDecode (delimit (bitEncode stop) ++ w) = some (stop :: rs) := by
    rw [decode_list_delimit, bitDecode_bitEncode, hw]
    rfl
  have hsnoc : bitDecode (w ++ delimit (bitEncode stop)) = some (rs ++ [stop]) := by
    simpa using MaximumLeafSpanningTree.decode_shift hstop (bitDecode_bitEncode stop)
  have hpairs : rawPairs w = rs.all fun a => rs.all (apart a) :=
    allF_decode hw fun u a hu => allF_decode hw fun v b hv => by rw [readRow_eq hu, readRow_eq hv]
  -- `all2_decode` gives the lockstep form, which is `List.all₂`.
  have lockstep {α β : Type} (f : α → β → Bool) (as : List α) (bs : List β) :
      (decide (as.length = bs.length) && (as.zip bs).all fun p => f p.1 p.2) =
        List.all₂ f as bs := by
    rw [Bool.eq_iff_iff, List.all₂_eq_true, List.forall₂_iff_zip]
    simp [List.all_eq_true]
  simp only [rawTest, test, rawRel, ← lockstep]
  rw [decodeNat_eq_of_decode hm,
    all2_decode (Q := jobFits i.1.1 i.1.2.2) hjobs hw fun job row js r hj hr =>
      rawJob_eq (by rwa [firstFrame_delimit]) (by rwa [afterFrame_delimit]) hj hr,
    all2_decode (Q := fun q b => !decide (b.1.2 < q)) hrel hw fun q b n r hq hb => by
      rw [readRow_eq hb, decodeNat_eq_of_decode hq],
    all2_decode (Q := adds) hstop hsnoc fun a b u v ha hb => by
      rw [readRow_eq ha, readRow_eq hb], hpairs]

/-- The verifier: both parts decode, and the rows pass the test. -/
private def verifier (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := List Row) q.2).isSome && rawTest q.1 q.2

open Cslib.Complexity

-- `f.comp g` reads `f`, then `g`: `snd.comp fst` is `fun s => firstFrame (afterFrame s)`.
private theorem polyRawOp : IsPolyTime fun s => rawOp (firstFrame s) (afterFrame s) := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  -- The context is the number of machines, then the row; the item is the operation `(p, μ)`.
  have range : IsPolyTime fun s => decide (0 < decodeNat (afterFrame s)) &&
      !decide (decodeNat (firstFrame s) < decodeNat (afterFrame s)) :=
    combine Bool.and (polyNatLt (polyConst []) snd) (polyNotB (polyNatLt fst snd))
  have onMachine : IsPolyTime fun s =>
      decide (decodeNat (afterFrame s) = (readRow (firstFrame s)).1.1) :=
    polyNatEq snd (fst.comp (fst.comp fst))
  exact combine Bool.and (combine Bool.and (polyAllF range (fst.comp fst) (snd.comp snd))
    (polyAnyF onMachine (fst.comp snd) (snd.comp snd)))
    (polyAddEq (((fst.comp snd).comp fst).comp snd) (snd.comp fst)
      (((fst.comp snd).comp snd).comp fst))

-- In an `all2` step the context comes first, then the job and the row.
private theorem polyRawJob :
    IsPolyTime fun s => rawJob (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  exact combine Bool.and (combine Bool.and (polyFrameCountEq (polyConst [true]) (snd.comp fst))
    (polyAllF polyRawOp (polyPack (fst.comp fst) (snd.comp snd)) (snd.comp fst)))
    (polyNotB (polyNatLt (fst.comp snd) (((snd.comp snd).comp snd).comp snd)))

private theorem polyRawTest {x w : List Bool → List Bool} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => rawTest (x s) (w s) := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have stopBits := polyConst (bitEncode stop)
  have rel : IsPolyTime fun s =>
      !decide ((readRow (afterFrame (afterFrame s))).1.2 <
        decodeNat (firstFrame (afterFrame s))) :=
    polyNotB (polyNatLt (((snd.comp snd).comp fst).comp snd) (snd.comp fst))
  have step : IsPolyTime fun s =>
      adds (readRow (firstFrame (afterFrame s))) (readRow (afterFrame (afterFrame s))) :=
    combine Bool.or (polyNatEq (((snd.comp snd).comp fst).comp fst) (polyConst []))
      (polyAddEq (((snd.comp fst).comp snd).comp snd) (((snd.comp snd).comp snd).comp fst)
        (((snd.comp snd).comp snd).comp snd))
  -- The two rows of a pair step are `firstFrame s` and `afterFrame s`.
  have meet : IsPolyTime fun s => overlap (readRow (firstFrame s)) (readRow (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt ((fst.comp fst).comp snd) ((fst.comp snd).comp fst))
      (polyNatLt ((snd.comp fst).comp snd) ((snd.comp snd).comp fst)))
      (polyNatLt ((snd.comp fst).comp snd) ((fst.comp snd).comp fst)))
      (polyNatLt ((fst.comp fst).comp snd) ((snd.comp snd).comp fst))
  have pair : IsPolyTime fun s => apart (readRow (firstFrame s)) (readRow (afterFrame s)) :=
    combine Bool.or (combine Bool.or
      (polyNatEq ((fst.comp snd).comp snd) ((snd.comp snd).comp snd))
      (polyNotB (polyNatEq (fst.comp (fst.comp fst)) ((snd.comp fst).comp fst))))
      (polyNotB meet)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEq (hx.comp (fst.comp fst)) (polyConst [false, true]))
    (polyAll2 polyRawJob (polyPack (hx.comp (fst.comp fst)) (hx.comp ((fst.comp snd).comp snd)))
      (hx.comp ((fst.comp snd).comp fst)) hw))
    (polyAll2 (P := fun _ q b => !decide ((readRow b).1.2 < decodeNat q)) rel (polyConst [])
      (hx.comp snd) hw))
    (polyAll2 (P := fun _ a b => adds (readRow a) (readRow b)) step (polyConst [])
      (polyPack stopBits hw) (StreamScan.polyAppend hw (stopBits.comp StreamScan.polyDelimit))))
    (polyAllF (P := fun rows a => allF (fun u v => apart (readRow u) (readRow v)) a rows)
      (polyAllF (P := fun u v => apart (readRow u) (readRow v)) pair snd fst) hw hw)

/-- The verifier on the encoding of a pair of bit strings. -/
private def verifierBits (s : List Bool) : Bool :=
  verifier (StreamScan.unframeBits (firstFrame s), StreamScan.unframeBits (afterFrame s))

private theorem polyVerifierBits : IsPolyTime verifierBits := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp unframe
  have hw := polyAfterFrame.comp unframe
  have nat := polyDecodable_nat
  have two := polyDecodable_prod nat nat
  have job := polyDecodable_list (polyDecodable_prod nat (polyDecodable_list nat))
  have hInst : PolyDecodable Inst := polyDecodable_prod
    (polyDecodable_prod nat (polyDecodable_prod (polyDecodable_list job) nat))
    (polyDecodable_list nat)
  exact combine Bool.and (combine Bool.and (hInst _ hx)
    (polyDecodable_list (polyDecodable_prod two two) _ hw)) (polyRawTest hx hw)

private theorem polyVerifier : IsPolyTime verifier :=
  polyFromRaw polyVerifierBits fun ⟨x, w⟩ => by
    rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl, verifierBits,
      firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
      StreamScan.unframeBits_encode]

/-! ### The size of the certificate -/

/-- Rows that pass the test have machines at most `2`, and starts, completion times and running
totals at most `K`. -/
private theorem row_le {i : Inst} {r : Fin i.1.2.1.length → Row} (hc : test i (List.ofFn r) = true)
    (j : Fin i.1.2.1.length) :
    (r j).1.1 ≤ 2 ∧ (r j).1.2 ≤ i.1.2.2 ∧ (r j).2.1 ≤ i.1.2.2 ∧ (r j).2.2 ≤ i.1.2.2 := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hm, hjobs⟩, -⟩, hchain⟩, -⟩ := hc
  have hfit (k : Fin i.1.2.1.length) : jobFits i.1.1 i.1.2.2 i.1.2.1[k.val] (r k) = true := by
    simpa using (List.forall₂_iff_get.mp ((List.all₂_eq_true _ _).mp hjobs)).2 k k.isLt (by simp)
  simp only [jobFits, opFits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, hm] at hfit
  have hrow (k : Fin i.1.2.1.length) : 0 < (r k).1.1 ∧ (r k).1.1 ≤ 2 ∧ (r k).1.2 ≤ (r k).2.1 := by
    obtain ⟨⟨hlen, hall⟩, -⟩ := hfit k
    obtain ⟨o, ho⟩ := List.length_eq_one_iff.mp hlen
    obtain ⟨⟨hμ, M, hM, hMr⟩, hadd⟩ := hall o (by simp [ho])
    have := hμ M hM
    omega
  have htot := total_eq r (fun k => (hrow k).1.ne') hchain j j.isLt
  have hsum := List.sum_take_succ (List.ofFn fun k => (r k).2.1) j (by simp)
  simp only [List.getElem_ofFn, Fin.eta] at hsum htot
  have hK := (hfit j).2
  have := hrow j
  omega

private theorem encode_rows_le {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (r : Fin i.1.2.1.length → Row) (hc : test i (List.ofFn r) = true) :
    (bitEncode (List.ofFn r)).length ≤ x.length * (18 * (x.length + 3) + 9) := by
  obtain ⟨hi, -⟩ := decode_pair_fields hx
  obtain ⟨-, hjK⟩ := decode_pair_fields hi
  obtain ⟨-, hK⟩ := decode_pair_fields hjK
  have hx₁ := length_frames x
  have hx₂ := length_afterFrame_le (firstFrame x)
  have hx₃ := length_afterFrame_le (afterFrame (firstFrame x))
  have hn : i.1.2.1.length ≤ x.length := (decoded_middle_list_length_le hi).trans (by omega)
  have hKs : i.1.2.2 < 2 ^ (x.length + 1) := by
    rw [← decodeNat_eq_of_decode hK, ← Nat.size_le]
    exact (size_decodeNat_le _).trans (by omega)
  -- Every field is below `K + 3 < 2 ^ (|x| + 3)`, so it has at most `|x| + 3` bits.
  have hbits {e : ℕ} (he : e ≤ i.1.2.2 + 2) : e.size ≤ x.length + 3 := by
    rw [Nat.size_le, pow_add]
    rw [pow_succ] at hKs
    have := Nat.one_le_two_pow (n := x.length)
    omega
  refine (length_encode_list_le _ (9 * (x.length + 3) + 4) fun a ha => ?_).trans
    (Nat.mul_le_mul (by simpa using hn) (by omega))
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨h₁, h₂, h₃, h₄⟩ := row_le hc j
  have b₁ := hbits (e := (r j).1.1) (by omega)
  have b₂ := hbits (e := (r j).1.2) (by omega)
  have b₃ := hbits (e := (r j).2.1) (by omega)
  have b₄ := hbits (e := (r j).2.2) (by omega)
  change (delimit (delimit (bitEncode (r j).1.1) ++ bitEncode (r j).1.2) ++
    (delimit (bitEncode (r j).2.1) ++ bitEncode (r j).2.2)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

/-- **MPM PARALLEL MACHINES `PMPM2|rᵢ|ΣCᵢ` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesReleaseTotalCompletion_mem_NP :
    multipurposeParallelTwoMachinesReleaseTotalCompletionDec ∈ Cslib.Complexity.NP := by
  -- The certificate gives each job its machine, start, completion time and the running total of
  -- the completion times.
  classical
  open Polynomial in
    refine ⟨X * (C 18 * (X + C 3) + C 9), verifier, polyVerifier, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [multipurposeParallelTwoMachinesReleaseTotalCompletionDec, hx, verifier]
  | some i =>
    simp only [multipurposeParallelTwoMachinesReleaseTotalCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨r, hr⟩ := test_of_feasible hw hf
      refine ⟨bitEncode (List.ofFn r), by simpa using encode_rows_le hx r hr, ?_⟩
      simp [verifier, hx, rawTest_eq hx (bitDecode_bitEncode (List.ofFn r)), hr]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verifier, hw] at hv
      | some rs =>
        have hc : test i rs = true := by simpa [verifier, hx, hw, rawTest_eq hx hw] using hv
        have hn : i.1.2.1.length = rs.length := by
          simp only [test, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact (List.forall₂_iff_get.mp ((List.all₂_eq_true _ _).mp hc.1.1.1.2)).1
        obtain ⟨r, rfl⟩ : ∃ r : Fin i.1.2.1.length → Row, rs = List.ofFn r :=
          ⟨fun j => rs.get (Fin.cast hn j),
            List.ext_getElem (by simpa using hn.symm) (by intros; simp)⟩
        exact feasible_of_test i r hc

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion
