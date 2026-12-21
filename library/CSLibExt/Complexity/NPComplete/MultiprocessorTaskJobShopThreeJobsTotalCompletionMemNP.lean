/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Membership in NP for the three-job multiprocessor-task job shop with total completion time

A certificate is a block `δ(C₀) δ(C₁) δ(C₂)` of completion bounds for the three jobs, followed by
rows `δ(j) δ(k) s`, each giving a start time `s` for the task `O_jk`. The verifier checks that the
bounds sum to at most `K`, that the first task of each job has a row, that for every row of a
nonfinal task some row names the next task, that the row of a final task completes by its job's
bound, and that every pair of rows respects the job chains and the machine conflicts. Completion
times and successor positions use binary addition, so no check loops up to `K`.

## Implementation notes

The instance is read as `δ(m) δ(jobs) K` and a row `r` as `δ(j) δ(k) s`: its job is
`firstFrame r`, its position `firstFrame (afterFrame r)` and its start time
`afterFrame (afterFrame r)`. The proofs use the public lemmas
`MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling.decodeNat_eq_of_decode`,
`MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph.size_decodeNat_le`,
`MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph.length_encode_list_le`,
`Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le` and
`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyEncodeAdd`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletion

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible MPMWellFormed)
open MultiprocessorTaskJobShopThreeJobs (WellFormed IsMPTJobShopSchedule)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open ResourceConstrainedScheduling (decodeNat_eq_of_decode)
open MinimumEquivalentDigraph (size_decodeNat_le length_encode_list_le)

/-! ### The verifier -/

-- The task `(p, μ)` that the row `r` names in the instance `x`.
private def taskAt (x r : List Bool) : List Bool :=
  frameAt (firstFrame (afterFrame r)) (frameAt (firstFrame r) (firstFrame (afterFrame x)))
-- The position after that of the row `r`, and the completion time of `r`.
private def nextPos (r : List Bool) : List Bool :=
  encodeNat (decodeNat (firstFrame (afterFrame r)) + 1)
private def endTime (x r : List Bool) : List Bool :=
  encodeNat (decodeNat (afterFrame (afterFrame r)) + decodeNat (firstFrame (taskAt x r)))
-- The sum of the three completion bounds that the certificate `w` gives.
private def boundSum (w : List Bool) : List Bool :=
  encodeNat (decodeNat (encodeNat (decodeNat (frameAt (encodeNat 0) (firstFrame w)) +
    decodeNat (frameAt (encodeNat 1) (firstFrame w)))) +
      decodeNat (frameAt (encodeNat 2) (firstFrame w)))

-- Well-formedness: three machines, three jobs, nonempty jobs and nonempty machine sets in `1..3`.
private def machOK (_ m : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat m) && !decide (decodeNat (encodeNat 3) < decodeNat m)
private def taskOK (_ o : List Bool) : Bool :=
  allF machOK [] (afterFrame o) && frameLt [] (afterFrame o)
private def chainOK (_ a : List Bool) : Bool := allF taskOK [] a && frameLt [] a
private def wfCheck (x : List Bool) : Bool := allF chainOK [] (firstFrame (afterFrame x)) &&
  frameCountEq (encodeNat 3) (firstFrame (afterFrame x)) && decide (decodeNat (firstFrame x) = 3)

-- `keyIs r j k`: the row `r` names job `j` and position `k`.
private def keyIs (r : List Bool) (j k : ℕ) : Bool :=
  decide (j = decodeNat (firstFrame r)) && decide (k = decodeNat (firstFrame (afterFrame r)))
-- `rowNamed w j k`: some row of the certificate `w` names job `j` and position `k`.
private def rowNamed (w j k : List Bool) : Bool := anyF (fun c r =>
  keyIs r (decodeNat (firstFrame c)) (decodeNat (afterFrame c))) (delimit j ++ k) (afterFrame w)

-- `machinesMeet a b`: the machine lists `a` and `b` share a machine.
private def machinesMeet (a b : List Bool) : Bool :=
  anyF (fun bs m => anyF (fun m' m'' => decide (decodeNat m'' = decodeNat m')) m bs) b a

-- The rows `r` and `s` name different tasks of positive length that share a machine.
private def clash (x r s : List Bool) : Bool :=
  !keyIs s (decodeNat (firstFrame r)) (decodeNat (firstFrame (afterFrame r))) &&
    machinesMeet (afterFrame (taskAt x r)) (afterFrame (taskAt x s)) &&
    decide (decodeNat [] < decodeNat (firstFrame (taskAt x r))) &&
    decide (decodeNat [] < decodeNat (firstFrame (taskAt x s)))

-- The pair condition for rows `r` and `s` of the instance `x`.
private def pairOK (x r s : List Bool) : Bool :=
  (!keyIs s (decodeNat (firstFrame r)) (decodeNat (nextPos r)) ||
      !decide (decodeNat (afterFrame (afterFrame s)) < decodeNat (endTime x r))) &&
    (!clash x r s || (!decide (decodeNat (afterFrame (afterFrame s)) < decodeNat (endTime x r)) ||
      !decide (decodeNat (afterFrame (afterFrame r)) < decodeNat (endTime x s))))

-- The row condition: a successor row for a nonfinal task, the job bound for a final task, and the
-- pair condition with every row.
private def rowGood (x w r : List Bool) : Bool :=
  (!frameLt (nextPos r) (frameAt (firstFrame r) (firstFrame (afterFrame x))) ||
      rowNamed w (firstFrame r) (nextPos r)) &&
    (frameLt (nextPos r) (frameAt (firstFrame r) (firstFrame (afterFrame x))) ||
      !decide (decodeNat (frameAt (firstFrame r) (firstFrame w)) < decodeNat (endTime x r))) &&
    allF (fun c s => pairOK (firstFrame c) (afterFrame c) s) (delimit x ++ r) (afterFrame w)

-- The first task of each of the three jobs has a row.
private def firstRows (w : List Bool) : Bool :=
  allF (fun c j => rowNamed c j []) w
    (delimit (encodeNat 0) ++ (delimit (encodeNat 1) ++ delimit (encodeNat 2)))

private def certOK (x w : List Bool) : Bool :=
  !decide (decodeNat (afterFrame (afterFrame x)) < decodeNat (boundSum w)) && firstRows w &&
    allF (fun c r => rowGood (firstFrame c) (afterFrame c) r) (delimit x ++ w) (afterFrame w)

private def verify (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := MPMJobShopInstance) p.1).isSome && wfCheck p.1 && certOK p.1 p.2

/-! ### What the checks mean -/

variable {x w r s : List Bool} {rs : List (List Bool)} {i : MPMJobShopInstance}

private theorem wf_iff (hx : bitDecode x = some i) : wfCheck x = true ↔ WellFormed i := by
  have hparts := decode_pair_fields hx
  have hj := (decode_pair_fields hparts.2).1
  have hc : allF chainOK [] (firstFrame (afterFrame x)) = i.2.1.all fun a =>
      (a.all fun o => (o.2.all fun M => decide (1 ≤ M ∧ M ≤ 3)) && decide (0 < o.2.length)) &&
        decide (0 < a.length) := by
    refine allF_decode hj fun b a hb => ?_
    rw [chainOK, frameLt_decode hb]
    congr 1
    refine allF_decode hb fun b' o ho => ?_
    have hms := (decode_pair_fields ho).2
    rw [taskOK, frameLt_decode hms]
    congr 1
    refine allF_decode hms fun b'' M hM => ?_
    rw [machOK, decodeNat_eq_of_decode hM, Bool.eq_iff_iff, decode_encodeNat,
      (decodeNat_eq_zero_iff []).2 rfl]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor <;> intro h <;> omega
  simp only [wfCheck, Bool.and_eq_true, frameCountEq_decode hj, decode_encodeNat, hc,
    List.all_eq_true, decide_eq_true_eq, decodeNat_eq_of_decode hparts.1, WellFormed,
    MPMWellFormed, List.length_pos_iff, Ne]
  constructor
  · rintro ⟨⟨h, hn⟩, h3⟩
    refine ⟨⟨h3, fun a ha => (h a ha).2, fun a ha o ho => ((h a ha).1 o ho).2, ?_⟩, hn⟩
    rw [h3]
    exact fun a ha o ho => ((h a ha).1 o ho).1
  · rintro ⟨⟨h3, h₁, h₂, h₄⟩, hn⟩
    rw [h3] at h₄
    exact ⟨⟨fun a ha => ⟨fun o ho => ⟨h₄ a ha o ho, h₂ a ha o ho⟩, h₁ a ha⟩, hn⟩, h3⟩

-- The row `r` names the task `t`.
private def Names (r : List Bool) (t : Operation i) : Prop :=
  t.1.val = decodeNat (firstFrame r) ∧ t.2.val = decodeNat (firstFrame (afterFrame r))

private theorem pairOK_iff (hx : bitDecode x = some i) {t u : Operation i} (hr : Names r t)
    (hs : Names s u) : pairOK x r s = true ↔
      ((t.1 = u.1 ∧ t.2.val + 1 = u.2.val) → decodeNat (afterFrame (afterFrame r)) + opLength i t ≤
        decodeNat (afterFrame (afterFrame s))) ∧
      ((t ≠ u ∧ (∃ M ∈ eligible i t, M ∈ eligible i u) ∧ 0 < opLength i t ∧ 0 < opLength i u) →
        decodeNat (afterFrame (afterFrame r)) + opLength i t ≤
            decodeNat (afterFrame (afterFrame s)) ∨
          decodeNat (afterFrame (afterFrame s)) + opLength i u ≤
            decodeNat (afterFrame (afterFrame r))) := by
  -- The task that a row names, read from the instance.
  have spec : ∀ {q : List Bool} {v : Operation i}, Names q v →
      decodeNat (firstFrame (taskAt x q)) = opLength i v ∧
        bitDecode (afterFrame (taskAt x q)) = some (eligible i v) := by
    intro q v hq
    have h₁ : bitDecode (frameAt (firstFrame q) (firstFrame (afterFrame x))) =
        some (i.2.1.get v.1) := by
      simpa [← hq.1, List.get_eq_getElem] using frameAt_decode
        (decode_pair_fields (decode_pair_fields hx).2).1 (j := firstFrame q)
        (by rw [← hq.1]; exact v.1.isLt)
    obtain ⟨hp, hm⟩ := decode_pair_fields (show bitDecode (taskAt x q) =
        some ((i.2.1.get v.1).get v.2) by
      simpa [taskAt, ← hq.2, List.get_eq_getElem] using frameAt_decode h₁
        (j := firstFrame (afterFrame q)) (by rw [← hq.2]; exact v.2.isLt))
    exact ⟨decodeNat_eq_of_decode hp, hm⟩
  obtain ⟨hp, hm⟩ := spec hr
  obtain ⟨hq, hl⟩ := spec hs
  have htu : (t.1.val = u.1.val ∧ t.2.val = u.2.val) ↔ t = u := by
    obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := u
    constructor
    · rintro ⟨h, h'⟩
      obtain rfl : j = j' := Fin.ext h
      rw [show k = k' from Fin.ext h']
    · rintro h
      cases h
      exact ⟨rfl, rfl⟩
  have hsame : keyIs s (decodeNat (firstFrame r)) (decodeNat (firstFrame (afterFrame r))) =
      decide (t = u) := by
    rw [Bool.eq_iff_iff]
    simp only [keyIs, Bool.and_eq_true, decide_eq_true_eq, ← hr.1, ← hr.2, ← hs.1, ← hs.2]
    exact htu
  have hnext : keyIs s (decodeNat (firstFrame r)) (decodeNat (nextPos r)) =
      decide (t.1 = u.1 ∧ t.2.val + 1 = u.2.val) := by
    rw [Bool.eq_iff_iff]
    simp only [keyIs, nextPos, Bool.and_eq_true, decide_eq_true_eq, decode_encodeNat, ← hr.1,
      ← hr.2, ← hs.1, ← hs.2, Fin.val_inj]
  have h0 : decodeNat ([] : List Bool) = 0 := (decodeNat_eq_zero_iff _).2 rfl
  have hmeet : machinesMeet (afterFrame (taskAt x r)) (afterFrame (taskAt x s)) =
      decide (∃ M ∈ eligible i t, M ∈ eligible i u) := by
    rw [machinesMeet, anyF_decode (Q := fun M => decide (M ∈ eligible i u)) hm fun p M hp' => by
      rw [anyF_decode (Q := fun N => decide (N = M)) hl fun q N hq' => by
        rw [decodeNat_eq_of_decode hp', decodeNat_eq_of_decode hq'], Bool.eq_iff_iff]
      simp only [List.any_eq_true, decide_eq_true_eq, exists_eq_right]]
    rw [Bool.eq_iff_iff]
    simp
  have hclash : clash x r s = decide (t ≠ u ∧ (∃ M ∈ eligible i t, M ∈ eligible i u) ∧
      0 < opLength i t ∧ 0 < opLength i u) := by
    rw [Bool.eq_iff_iff, clash, hsame, hmeet, hp, hq, h0]
    simp [and_assoc]
  rw [pairOK, hnext, hclash]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.not_lt, endTime, decode_encodeNat, hp, hq, ← imp_iff_not_or]

private theorem rowGood_iff (hx : bitDecode x = some i)
    (hw : undelimitBlocks (afterFrame w) = some rs) {t : Operation i} (hr : Names r t) :
    rowGood x w r = true ↔
      (t.2.val + 1 < (i.2.1.get t.1).length → ∃ s ∈ rs, t.1.val = decodeNat (firstFrame s) ∧
        t.2.val + 1 = decodeNat (firstFrame (afterFrame s))) ∧
      (¬ t.2.val + 1 < (i.2.1.get t.1).length →
        decodeNat (afterFrame (afterFrame r)) + opLength i t ≤
          decodeNat (frameAt (encodeNat t.1.val) (firstFrame w))) ∧
      ∀ s ∈ rs, pairOK x r s = true := by
  have h₁ : bitDecode (frameAt (firstFrame r) (firstFrame (afterFrame x))) =
      some (i.2.1.get t.1) := by
    simpa [← hr.1, List.get_eq_getElem] using frameAt_decode
      (decode_pair_fields (decode_pair_fields hx).2).1 (j := firstFrame r)
      (by rw [← hr.1]; exact t.1.isLt)
  have hp : decodeNat (firstFrame (taskAt x r)) = opLength i t := by
    obtain ⟨hp, -⟩ := decode_pair_fields (show bitDecode (taskAt x r) =
        some ((i.2.1.get t.1).get t.2) by
      simpa [taskAt, ← hr.2, List.get_eq_getElem] using frameAt_decode h₁
        (j := firstFrame (afterFrame r)) (by rw [← hr.2]; exact t.2.isLt))
    exact decodeNat_eq_of_decode hp
  have hlt := frameLt_decode h₁ (nextPos r)
  have hn : decodeNat (nextPos r) = t.2.val + 1 := by rw [nextPos, decode_encodeNat, ← hr.2]
  have hb : frameAt (firstFrame r) (firstFrame w) =
      frameAt (encodeNat t.1.val) (firstFrame w) := by
    simp only [frameAt, ← hr.1, decode_encodeNat]
  have hAB : (i.2.1.get t.1).length ≤ t.2.val + 1 ↔ ¬ t.2.val + 1 < (i.2.1.get t.1).length :=
    Nat.not_lt.symm
  simp only [rowGood, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hlt, hn,
    decide_eq_false_iff_not, decide_eq_true_eq, rowNamed, anyF, keyIs, List.any_eq_true, ← hr.1,
    Nat.not_lt, endTime, decode_encodeNat, hp, hb, allF, hw, List.all_eq_true,
    firstFrame_delimit, afterFrame_delimit]
  tauto

private theorem certOK_iff (hw : undelimitBlocks (afterFrame w) = some rs) : certOK x w = true ↔
    decodeNat (boundSum w) ≤ decodeNat (afterFrame (afterFrame x)) ∧
      (∀ j < 3, ∃ r ∈ rs,
        j = decodeNat (firstFrame r) ∧ 0 = decodeNat (firstFrame (afterFrame r))) ∧
      ∀ r ∈ rs, rowGood x w r = true := by
  have hblocks : undelimitBlocks
      (delimit (encodeNat 0) ++ (delimit (encodeNat 1) ++ delimit (encodeNat 2))) =
        some [encodeNat 0, encodeNat 1, encodeNat 2] := by
    simpa using undelimitBlocks_flatten_delimit [encodeNat 0, encodeNat 1, encodeNat 2]
  have hfirst : firstRows w = true ↔ ∀ j < 3, ∃ r ∈ rs, j = decodeNat (firstFrame r) ∧
      0 = decodeNat (firstFrame (afterFrame r)) := by
    have h0 : decodeNat ([] : List Bool) = 0 := (decodeNat_eq_zero_iff _).2 rfl
    simp only [firstRows, allF, hblocks, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, rowNamed, anyF, hw, keyIs, List.any_eq_true, decide_eq_true_eq,
      firstFrame_delimit, afterFrame_delimit, decode_encodeNat, h0]
    constructor
    · rintro ⟨h₀, h₁, h₂⟩ j hj
      interval_cases j <;> assumption
    · intro h
      exact ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num)⟩
  simp only [certOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt,
    hfirst, allF, hw, List.all_eq_true, firstFrame_delimit, afterFrame_delimit, and_assoc]

/-! ### Soundness -/

private theorem sound (hx : bitDecode x = some i) (hf : WellFormed i) (hc : certOK x w = true) :
    MultiprocessorTaskJobShopThreeJobsTotalCompletionFeasible i := by
  rcases hrs : undelimitBlocks (afterFrame w) with _ | rs
  · simp [certOK, allF, hrs] at hc
  rw [certOK_iff hrs] at hc
  obtain ⟨hsum, hzero, hgood⟩ := hc
  -- Every task has a row, by induction along its job.
  have named : ∀ (j : Fin i.2.1.length) (k : ℕ) (hk : k < (i.2.1.get j).length),
      ∃ r ∈ rs, Names r (⟨j, ⟨k, hk⟩⟩ : Operation i) := by
    intro j k
    induction k with
    | zero => exact fun _ => hzero j.val (hf.2 ▸ j.isLt)
    | succ k ih =>
      intro hk
      obtain ⟨r, hr, hn⟩ := ih (Nat.lt_of_succ_lt hk)
      exact ((rowGood_iff hx hrs hn).mp (hgood r hr)).1 hk
  choose g hg hgn using fun t : Operation i => named t.1 t.2.val t.2.isLt
  have good (t : Operation i) := (rowGood_iff hx hrs (hgn t)).mp (hgood _ (hg t))
  have both (t u : Operation i) := (pairOK_iff hx (hgn t) (hgn u)).mp ((good t).2.2 _ (hg u))
  have hlast : ∀ j (k : Fin (i.2.1.get j).length), k.1 + 1 = (i.2.1.get j).length →
      decodeNat (afterFrame (afterFrame (g ⟨j, k⟩))) + opLength i ⟨j, k⟩ ≤
        decodeNat (frameAt (encodeNat j.val) (firstFrame w)) :=
    fun j k hk => (good ⟨j, k⟩).2.1 (Nat.not_lt.mpr hk.ge)
  refine ⟨fun t => decodeNat (afterFrame (afterFrame (g t))),
    fun j => decodeNat (frameAt (encodeNat j.val) (firstFrame w)),
    ⟨fun t u h₁ h₂ h₃ h₄ => (both t u).2 ⟨h₁, h₂, h₃, h₄⟩,
      fun j k k' hk => (both ⟨j, k⟩ ⟨j, k'⟩).1 ⟨rfl, hk.symm⟩⟩, hlast, ?_⟩
  change ∑ j : Fin i.2.1.length, decodeNat (frameAt (encodeNat j.val) (firstFrame w)) ≤ i.2.2
  rw [(Fintype.sum_equiv (finCongr hf.2)
      (fun j : Fin i.2.1.length => decodeNat (frameAt (encodeNat j.val) (firstFrame w)))
      (fun j : Fin 3 => decodeNat (frameAt (encodeNat j.val) (firstFrame w))) fun _ => rfl).trans
    (Fin.sum_univ_three _), ← decodeNat_eq_of_decode
      (decode_pair_fields (decode_pair_fields hx).2).2]
  simpa [boundSum] using hsum

/-! ### A short certificate from a schedule -/

-- The row of task `t`: its job, its position and its start time `σ t`.
private def rowOf (σ : Operation i → ℕ) (t : Operation i) : ℕ × ℕ × ℕ := (t.1.val, t.2.val, σ t)

-- The certificate: the completion bounds `C` and one row for each task.
private noncomputable def witness (σ : Operation i → ℕ) (C : Fin i.2.1.length → ℕ) : List Bool :=
  bitEncode (List.ofFn C, (Finset.univ.toList : List (Operation i)).map (rowOf σ))

private theorem completion_le {σ : Operation i → ℕ} (hs : IsMPTJobShopSchedule i σ)
    {C : Fin i.2.1.length → ℕ}
    (hl : ∀ j (k : Fin (i.2.1.get j).length), k.1 + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + opLength i ⟨j, k⟩ ≤ C j) (t : Operation i) : σ t + opLength i t ≤ C t.1 := by
  obtain ⟨j, k, hk⟩ := t
  induction h : (i.2.1.get j).length - (k + 1) generalizing k with
  | zero => exact hl j ⟨k, hk⟩ (by dsimp only; omega)
  | succ d ih =>
    have hk' : k + 1 < (i.2.1.get j).length := by omega
    exact (hs.2 j ⟨k, hk⟩ ⟨k + 1, hk'⟩ rfl).trans
      ((Nat.le_add_right _ _).trans (ih (k + 1) hk' (by omega)))

private theorem complete (hx : bitDecode x = some i) (hf : WellFormed i) {σ : Operation i → ℕ}
    (hs : IsMPTJobShopSchedule i σ) {C : Fin i.2.1.length → ℕ}
    (hl : ∀ j (k : Fin (i.2.1.get j).length), k.1 + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + opLength i ⟨j, k⟩ ≤ C j) (hC : ∑ j, C j ≤ i.2.2) :
    certOK x (witness σ C) = true := by
  -- The fields of the rows and of the bounds block.
  have names (t : Operation i) : Names (bitEncode (rowOf σ t)) t := by
    change Names (delimit (encodeNat t.1.val) ++ (delimit (encodeNat t.2.val) ++
      encodeNat (σ t))) t
    simp [Names]
  have start (t : Operation i) :
      decodeNat (afterFrame (afterFrame (bitEncode (rowOf σ t)))) = σ t := by
    change decodeNat (afterFrame (afterFrame (delimit (encodeNat t.1.val) ++
      (delimit (encodeNat t.2.val) ++ encodeNat (σ t))))) = σ t
    rw [afterFrame_delimit, afterFrame_delimit, decode_encodeNat]
  have hw : undelimitBlocks (afterFrame (witness σ C)) =
      some (((Finset.univ.toList : List (Operation i)).map (rowOf σ)).map bitEncode) := by
    change undelimitBlocks (afterFrame (delimit (bitEncode (List.ofFn C)) ++
      (((((Finset.univ.toList : List (Operation i)).map (rowOf σ)).map bitEncode).map
        delimit).flatten))) = _
    rw [afterFrame_delimit, undelimitBlocks_flatten_delimit]
  have bound (j : ℕ) (hj : j < i.2.1.length) :
      decodeNat (frameAt (encodeNat j) (firstFrame (witness σ C))) = C ⟨j, hj⟩ := by
    change decodeNat (frameAt (encodeNat j) (firstFrame (delimit
      ((((List.ofFn C).map bitEncode).map delimit).flatten) ++ _))) = _
    simp only [firstFrame_delimit, frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
    simp [hj]
  have member (t : Operation i) : bitEncode (rowOf σ t) ∈
      ((Finset.univ.toList : List (Operation i)).map (rowOf σ)).map bitEncode := by
    simp only [List.map_map]
    exact List.mem_map_of_mem (by simp)
  have h3 := hf.2
  apply (certOK_iff hw).2
  refine ⟨?_, fun j hj => ?_, fun r hr => ?_⟩
  · simp only [boundSum, decode_encodeNat]
    rw [bound 0 (by omega), bound 1 (by omega), bound 2 (by omega), decodeNat_eq_of_decode
      (decode_pair_fields (decode_pair_fields hx).2).2]
    rw [(Fintype.sum_equiv (finCongr h3) C (C ∘ (finCongr h3).symm) fun _ => rfl).trans
      (Fin.sum_univ_three _)] at hC
    exact hC
  · let a : Fin i.2.1.length := ⟨j, by omega⟩
    have ha := hf.1.2.1 _ (i.2.1.get_mem a)
    exact ⟨_, member ⟨a, ⟨0, List.length_pos_iff.mpr ha⟩⟩,
      names ⟨a, ⟨0, List.length_pos_iff.mpr ha⟩⟩⟩
  · obtain ⟨_, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp ht
    apply (rowGood_iff hx hw (names t)).2
    refine ⟨fun h => ⟨_, member ⟨t.1, ⟨t.2.val + 1, h⟩⟩, names ⟨t.1, ⟨t.2.val + 1, h⟩⟩⟩,
      fun h => ?_, fun s hs' => ?_⟩
    · rw [bound t.1.val t.1.isLt, start]
      exact hl t.1 t.2 (by omega)
    · obtain ⟨_, hu, rfl⟩ := List.mem_map.mp hs'
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hu
      apply (pairOK_iff hx (names t) (names u)).2
      rw [start, start]
      refine ⟨?_, fun h => hs.1 t u h.1 h.2.1 h.2.2.1 h.2.2.2⟩
      obtain ⟨j, k⟩ := t
      obtain ⟨j', k'⟩ := u
      rintro ⟨rfl, h⟩
      exact hs.2 j k k' h.symm

/-! ### The certificate is short -/

private theorem witness_length (hx : bitDecode x = some i) (hf : WellFormed i)
    {σ : Operation i → ℕ} (hs : IsMPTJobShopSchedule i σ) {C : Fin i.2.1.length → ℕ}
    (hl : ∀ j (k : Fin (i.2.1.get j).length), k.1 + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + opLength i ⟨j, k⟩ ≤ C j) (hC : ∑ j, C j ≤ i.2.2) :
    (witness σ C).length ≤ 32 * (x.length + 1) ^ 2 := by
  obtain ⟨m, y, rfl, _, hy⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨b, d, rfl, hb, hd⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hy
  set n := (delimit m ++ (delimit b ++ d)).length with hn
  have hKs : i.2.2.size ≤ n + 1 := by
    rw [← decodeNat_eq_of_decode hd]
    refine (size_decodeNat_le d).trans ?_
    simp only [hn, List.length_append, length_delimit]
    omega
  have hCj (j : Fin i.2.1.length) : C j ≤ i.2.2 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hC
  have hlen (j : Fin i.2.1.length) : (i.2.1.get j).length ≤ n := by
    have hsum := sum_le_of_decode (fun a : List (ℕ × List ℕ) => a.length)
      (fun _ _ h => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le h) hb
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : List (ℕ × List ℕ) => a.length)
      (i.2.1.get_mem j))
    exact (this.trans hsum).trans (by simp only [hn, List.length_append, length_delimit]; omega)
  have hops : (Finset.univ.toList : List (Operation i)).length ≤ 3 * n := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc ∑ j : Fin i.2.1.length, (i.2.1.get j).length ≤ ∑ _j : Fin i.2.1.length, n :=
          Finset.sum_le_sum fun j _ => hlen j
      _ = 3 * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hf.2]
  -- Each row encodes a job below 3, a position below `n` and a start time at most `K`.
  have hrow (t : Operation i) : (bitEncode (rowOf σ t)).length ≤ 3 * n + 9 := by
    have hsz (a : ℕ) : a.size ≤ a := Nat.size_le.2 Nat.lt_two_pow_self
    have h₀ : t.1.val < 3 := hf.2 ▸ t.1.isLt
    have h₁ := (hsz t.1.val).trans h₀.le
    have h₂ := (hsz t.2.val).trans (t.2.isLt.le.trans (hlen t.1))
    have h₃ := (Nat.size_le_size ((Nat.le_add_right _ _).trans
      ((completion_le hs hl t).trans (hCj t.1)))).trans hKs
    change (delimit (encodeNat t.1.val) ++ (delimit (encodeNat t.2.val) ++
      encodeNat (σ t))).length ≤ _
    simp only [length_delimit, List.length_append, BinaryNatEncoding.length_encodeNat]
    omega
  have hrows := length_encode_list_le ((Finset.univ.toList : List (Operation i)).map (rowOf σ))
    (3 * n + 9) fun a ha => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp ha
      exact hrow t
  have hbounds := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le (List.ofFn C)
    (n + 1) fun a ha => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact (Nat.size_le_size (hCj j)).trans hKs
  rw [List.length_map] at hrows
  rw [List.length_ofFn] at hbounds
  have h3 : i.2.1.length * (2 * (n + 1) + 1) = 3 * (2 * (n + 1) + 1) := by rw [hf.2]
  change (delimit (bitEncode (List.ofFn C)) ++ bitEncode ((Finset.univ.toList :
    List (Operation i)).map (rowOf σ))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith [Nat.mul_le_mul_right (2 * (3 * n + 9) + 1) hops]

/-! ### Running the checks in polynomial time -/

variable {X W R S J K : List Bool → List Bool}

private theorem polyWfC (hx : IsPolyTime X) : IsPolyTime fun z => wfCheck (X z) := by
  have hjobs : IsPolyTime fun z => firstFrame (afterFrame (X z)) :=
    (hx.comp polyAfterFrame).comp polyFirstFrame
  have hmach : IsPolyTime fun z => machOK (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyNatLt (polyConst []) polyAfterFrame)
      (polyNotB (polyNatLt (polyConst (encodeNat 3)) polyAfterFrame))
  have hlist : IsPolyTime fun z => afterFrame (afterFrame z) :=
    polyAfterFrame.comp polyAfterFrame
  have htask : IsPolyTime fun z => taskOK (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyAllF hmach (polyConst []) hlist) (polyFrameLt (polyConst []) hlist)
  have hjob : IsPolyTime fun z => chainOK (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyAllF htask (polyConst []) polyAfterFrame)
      (polyFrameLt (polyConst []) polyAfterFrame)
  exact combine Bool.and (combine Bool.and (polyAllF hjob (polyConst []) hjobs)
    (polyFrameCountEq (polyConst _) hjobs))
    (polyNatEq (hx.comp polyFirstFrame) (polyConst (encodeNat 3)))

private theorem polyPairC (hx : IsPolyTime X) (hr : IsPolyTime R) (hs : IsPolyTime S) :
    IsPolyTime fun z => pairOK (X z) (R z) (S z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hjobs := (hx.comp ha).comp hf
  have htr : IsPolyTime fun z => taskAt (X z) (R z) :=
    polyFrameAt ((hr.comp ha).comp hf) (polyFrameAt (hr.comp hf) hjobs)
  have hts : IsPolyTime fun z => taskAt (X z) (S z) :=
    polyFrameAt ((hs.comp ha).comp hf) (polyFrameAt (hs.comp hf) hjobs)
  have her : IsPolyTime fun z => endTime (X z) (R z) :=
    polyEncodeAdd ((hr.comp ha).comp ha) (htr.comp hf)
  have hes : IsPolyTime fun z => endTime (X z) (S z) :=
    polyEncodeAdd ((hs.comp ha).comp ha) (hts.comp hf)
  have hjob := polyNatEq (hr.comp hf) (hs.comp hf)
  have hsame : IsPolyTime fun z =>
      keyIs (S z) (decodeNat (firstFrame (R z))) (decodeNat (firstFrame (afterFrame (R z)))) :=
    combine Bool.and hjob (polyNatEq ((hr.comp ha).comp hf) ((hs.comp ha).comp hf))
  have hnext : IsPolyTime fun z =>
      keyIs (S z) (decodeNat (firstFrame (R z))) (decodeNat (nextPos (R z))) :=
    combine Bool.and hjob (polyNatEq (polyEncodeAdd ((hr.comp ha).comp hf)
      (polyConst (encodeNat 1))) ((hs.comp ha).comp hf))
  have hmeet : IsPolyTime fun z =>
      machinesMeet (afterFrame (taskAt (X z) (R z))) (afterFrame (taskAt (X z) (S z))) :=
    polyAnyF (P := fun bs m => anyF (fun m' m'' => decide (decodeNat m'' = decodeNat m')) m bs)
      (polyAnyF (P := fun m' m'' => decide (decodeNat m'' = decodeNat m'))
        (polyNatEq polyAfterFrame polyFirstFrame) polyAfterFrame polyFirstFrame)
      (hts.comp ha) (htr.comp ha)
  have hcl : IsPolyTime fun z => clash (X z) (R z) (S z) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNotB hsame) hmeet)
      (polyNatLt (polyConst []) (htr.comp hf))) (polyNatLt (polyConst []) (hts.comp hf))
  have hrs := polyNotB (polyNatLt ((hs.comp ha).comp ha) her)
  have hsr := polyNotB (polyNatLt ((hr.comp ha).comp ha) hes)
  exact combine Bool.and (combine Bool.or (polyNotB hnext) hrs)
    (combine Bool.or (polyNotB hcl) (combine Bool.or hrs hsr))

private theorem polyRowC (hx : IsPolyTime X) (hw : IsPolyTime W) (hr : IsPolyTime R) :
    IsPolyTime fun z => rowGood (X z) (W z) (R z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hjobs := (hx.comp ha).comp hf
  have htr : IsPolyTime fun z => taskAt (X z) (R z) :=
    polyFrameAt ((hr.comp ha).comp hf) (polyFrameAt (hr.comp hf) hjobs)
  have her : IsPolyTime fun z => endTime (X z) (R z) :=
    polyEncodeAdd ((hr.comp ha).comp ha) (htr.comp hf)
  have hnp := polyEncodeAdd ((hr.comp ha).comp hf) (polyConst (encodeNat 1))
  have hlt := polyFrameLt hnp (polyFrameAt (hr.comp hf) hjobs)
  -- On `δ(δ(j) k) r` the row test compares `j` and `k` with the job and position of `r`.
  have hnamed : IsPolyTime fun z => rowNamed (W z) (firstFrame (R z)) (nextPos (R z)) :=
    polyAnyF (P := fun c r => keyIs r (decodeNat (firstFrame c)) (decodeNat (afterFrame c)))
      (combine Bool.and (polyNatEq (hf.comp hf) (ha.comp hf))
        (polyNatEq (hf.comp ha) ((ha.comp ha).comp hf))) (polyPack (hr.comp hf) hnp) (hw.comp ha)
  have hpairs : IsPolyTime fun z => allF (fun c s => pairOK (firstFrame c) (afterFrame c) s)
      (delimit (X z) ++ R z) (afterFrame (W z)) :=
    polyAllF (P := fun c s => pairOK (firstFrame c) (afterFrame c) s)
      (polyPairC (X := fun z => firstFrame (firstFrame z)) (R := fun z => afterFrame (firstFrame z))
        (S := afterFrame) (hf.comp hf) (hf.comp ha) ha) (polyPack hx hr) (hw.comp ha)
  exact combine Bool.and (combine Bool.and (combine Bool.or (polyNotB hlt) hnamed)
    (combine Bool.or hlt (polyNotB (polyNatLt (polyFrameAt (hr.comp hf) (hw.comp hf)) her))))
    hpairs

private theorem polyCertC (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun z => certOK (X z) (W z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hjb (j : ℕ) : IsPolyTime fun z => frameAt (encodeNat j) (firstFrame (W z)) :=
    polyFrameAt (polyConst _) (hw.comp hf)
  have hsum : IsPolyTime fun z => boundSum (W z) :=
    polyEncodeAdd (polyEncodeAdd (hjb 0) (hjb 1)) (hjb 2)
  have hfirst : IsPolyTime fun z => firstRows (W z) :=
    polyAllF (P := fun c j => rowNamed c j [])
      (polyAnyF (P := fun c r => keyIs r (decodeNat (firstFrame c)) (decodeNat (afterFrame c)))
        (combine Bool.and (polyNatEq (hf.comp hf) (ha.comp hf))
          (polyNatEq (hf.comp ha) ((ha.comp ha).comp hf))) (polyPack ha (polyConst []))
        (hf.comp ha)) hw (polyConst _)
  have hrows : IsPolyTime fun z => allF (fun c r => rowGood (firstFrame c) (afterFrame c) r)
      (delimit (X z) ++ W z) (afterFrame (W z)) :=
    polyAllF (P := fun c r => rowGood (firstFrame c) (afterFrame c) r)
      (polyRowC (X := fun z => firstFrame (firstFrame z)) (W := fun z => afterFrame (firstFrame z))
        (R := afterFrame) (hf.comp hf) (hf.comp ha) ha) (polyPack hx hw) (hw.comp ha)
  exact combine Bool.and (combine Bool.and (polyNotB (polyNatLt ((hx.comp ha).comp ha) hsum))
    hfirst) hrows

private theorem polyVerify : IsPolyTime verify := by
  -- On raw input `δ(e₁) e₂`, read back the bit strings `x` and `w` encoded as `e₁` and `e₂`.
  let U := Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits
  have hU : IsPolyTime U := Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hraw : IsPolyTime fun z => verify (U (firstFrame z), U (afterFrame z)) := by
    have hfst : IsPolyTime fun z => U (firstFrame z) := polyFirstFrame.comp hU
    have hsnd : IsPolyTime fun z => U (afterFrame z) := polyAfterFrame.comp hU
    have hinst : PolyDecodable MPMJobShopInstance :=
      polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          (polyDecodable_list polyDecodable_nat)))) polyDecodable_nat)
    exact combine Bool.and (combine Bool.and (hinst _ hfst) (polyWfC hfst)) (polyCertC hfst hsnd)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hraw fun p => ?_
  obtain ⟨a, b⟩ := p
  change verify (U (firstFrame (delimit (bitEncode a) ++ bitEncode b)),
    U (afterFrame (delimit (bitEncode a) ++ bitEncode b))) = verify (a, b)
  rw [firstFrame_delimit, afterFrame_delimit]
  simp only [U, Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]

/-- **MULTIPROCESSOR-TASK JOB SHOP JMPT3|n=3|ΣC_i belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiprocessorTaskJobShopThreeJobsTotalCompletion_mem_NP :
    multiprocessorTaskJobShopThreeJobsTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MPMJobShopInstance) x with
  | none => simp [multiprocessorTaskJobShopThreeJobsTotalCompletionDec, hx, verify]
  | some i =>
    simp only [multiprocessorTaskJobShopThreeJobsTotalCompletionDec, hx, decide_eq_true_eq,
      verify, Option.isSome_some, Bool.true_and, Bool.and_eq_true, wf_iff hx]
    constructor
    · rintro ⟨hf, σ, C, hs, hl, hC⟩
      exact ⟨witness σ C, by simpa using witness_length hx hf hs hl hC, hf,
        complete hx hf hs hl hC⟩
    · rintro ⟨w, -, hf, hc⟩
      exact ⟨hf, sound hx hf hc⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletion
