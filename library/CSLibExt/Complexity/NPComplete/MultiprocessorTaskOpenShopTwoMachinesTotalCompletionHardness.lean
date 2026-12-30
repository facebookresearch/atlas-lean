/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MPT OPEN SHOP WITH TWO PROCESSORS, TOTAL COMPLETION TIME (OMPT2||ΣC_i) is NP-complete

Source:
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 11 (multiprocessor
tasks: the MPT open-shop model);
J. O. Achugbue and F. Y. Chin, "Scheduling the open shop to minimize mean flow time", SIAM
Journal on Computing 11(4) (1982), 709-720, doi:10.1137/0211058;
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multiprocessor
tasks", which lists `OMPT2||ΣC_i` as minimal NP-hard in the strong sense with the attribution
to Achugbue and Chin (1982).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# MPT OPEN SHOP WITH TWO PROCESSORS, TOTAL COMPLETION TIME (OMPT2||ΣC_i) is NP-complete

INSTANCE: two processors `M_1, M_2`; an open shop with multiprocessor tasks (MPT) with `r ≥ 1`
stages and processor sets `μ_1, …, μ_r ⊆ {M_1, M_2}`, pairwise different; jobs `1, …, n` with
`n ≥ 1`, each consisting of `r` tasks `O_i1, …, O_ir` with processing times `p_ij ∈ ℤ₀⁺`, where
`O_ij` requires every processor of `μ_j` during its processing; and a bound `K`. Tasks requiring a
common processor cannot be processed simultaneously, and no two tasks of the same job can be
processed simultaneously; the tasks of a job may be processed in any order. QUESTION: is there a
feasible schedule with total completion time `Σ_i C_i ≤ K`, where `C_i` is the completion time of
job `i` (that of its last task)?

The MPT model is Brucker's (*Scheduling Algorithms*, 5th ed., Chapter 11): every job consists of
`r` tasks, the processor set depends only on the stage, `μ_ij = μ_j`, with pairwise different
`μ_j`, and "open shop problems with MPT are defined as flow shop problems with MPT but without
precedence constraints between tasks. However, no pair of tasks of the same job can be processed
simultaneously." In `OMPT2`, the number of processors is fixed to `2`. The MPT open-shop schedule
`IsMPTOpenShopSchedule` (task `(i, s)` gets a start time `σ i s` and occupies the half-open
interval `[σ i s, σ i s + p_is)` on every processor of `μ_s`; two different tasks of the same
job, or two different tasks whose processor sets share a processor, occupy disjoint intervals) is
that of `OMPT|prec; p_ij = 1|C_max` (`MultiprocessorTaskOpenShopPrecedenceMakespanDefs`),
which takes arbitrary processing times; a task with `p_is = 0` occupies no time. The instance
shape and its accessors (`Job`, `Stage`, `processingTime`: the number of processors `m`, the stage
processor sets, one list of `r` processing times per job, and `K`) are those of `FMPM|n = 3|C_max`
(`MultipurposeFlowShopThreeJobsDefs`); here `m = 2` and the number of jobs is arbitrary.
`StagesWellFormed` (at least one stage, processor indices below `m`, pairwise different sets
compared as `Finset`s) and `completionTime` (the latest completion of a job's tasks) are those of
`MultipurposeFlowShopPrecedenceMakespanDefs`. The classical two-processor open shop
`O2||ΣC_i`, which Achugbue and Chin (1982) prove NP-complete even when the input length is
measured by the sum of the task lengths, is the case `r = 2`, `μ_j = {M_j}`, so `OMPT2||ΣC_i` is
NP-hard in the strong sense; Brucker and Knust record it as a minimal NP-hard problem of the MPT
shop class. NP membership: a schedule is given by start times, each at most `K` in a
yes-instance, so it is a certificate of polynomial size in the binary input, checked in
polynomial time. With integer data, integer start times lose no generality. Binary encoding of
all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`).
Membership, `multiprocessorTaskOpenShopTwoMachinesTotalCompletion_mem_NP`, is proved in
`CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletionMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage
  processingTime)
open TwoProcessorFixedAllocationTotalCompletion
  (TwoProcessorFixedAllocationTotalCompletionInstance
    TwoProcessorFixedAllocationTotalCompletionFeasible
    twoProcessorFixedAllocationTotalCompletionDec
    satDec_polyManyOneRed_twoProcessorFixedAllocationTotalCompletion)
open BitstringEncoding Finset
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### One job for each task with a fixed processor set -/

-- In the comments below, the tasks are those of `P2|fixᵢ|∑Cᵢ`, and the tasks of a job of the open
-- shop are called its operations.

-- The processing times, on the stages with processor sets `{0}`, `{1}` and `{0, 1}`, of the job
-- of the task `t = (p, F)`: `p` on the stage with processor set `F`, and `0` on the other two. A
-- task that is not well formed gets a job without operations, so that the open shop is not well
-- formed either.
private def times (t : ℕ × List ℕ) : List ℕ :=
  if t.1 = 0 then []
  else if t.2 = [0] then [t.1, 0, 0]
  else if t.2 = [1] then [0, t.1, 0]
  else if t.2 = [0, 1] ∨ t.2 = [1, 0] then [0, 0, t.1]
  else []

-- The job of a well-formed task has one operation that takes time, on the processors of the task.
private theorem times_of_valid {t : ℕ × List ℕ} (hp : 0 < t.1) (hne : t.2 ≠ []) (hd : t.2.Nodup)
    (hb : ∀ k ∈ t.2, k < 2) : (times t).length = 3 ∧ ∃ s : Fin 3,
      (∀ s' : Fin 3, (times t).getD s' 0 = if s' = s then t.1 else 0) ∧
        ∀ k, k ∈ [[0], [1], [0, 1]].get s ↔ k ∈ t.2 := by
  obtain ⟨p, F⟩ := t
  have hp' : p ≠ 0 := Nat.pos_iff_ne_zero.mp hp
  have hF : F = [0] ∨ F = [1] ∨ F = [0, 1] ∨ F = [1, 0] := by
    rcases F with _ | ⟨a, _ | ⟨b, _ | ⟨c, F⟩⟩⟩
    · exact absurd rfl hne
    all_goals simp at hd hb ⊢; omega
  rcases hF with rfl | rfl | rfl | rfl
  · exact ⟨by simp [times, hp'], 0, by simp [times, hp', Fin.forall_fin_succ], by simp⟩
  · exact ⟨by simp [times, hp'], 1, by simp [times, hp', Fin.forall_fin_succ], by simp⟩
  · exact ⟨by simp [times, hp'], 2, by simp [times, hp', Fin.forall_fin_succ], by simp⟩
  · exact ⟨by simp [times, hp'], 2, by simp [times, hp', Fin.forall_fin_succ], by simp [or_comm]⟩

private theorem valid_of_length_times {t : ℕ × List ℕ} (h : (times t).length = 3) :
    0 < t.1 ∧ t.2 ≠ [] ∧ t.2.Nodup ∧ ∀ k ∈ t.2, k < 2 := by
  unfold times at h
  split_ifs at h with h₀ h₁ h₂ h₃
  · simp [h₁, Nat.pos_of_ne_zero h₀]
  · simp [h₂, Nat.pos_of_ne_zero h₀]
  · rcases h₃ with h₃ | h₃ <;> simp [h₃, Nat.pos_of_ne_zero h₀]

-- The open shop of the tasks: an idle job, so that there is a job even without tasks, and then one
-- job for each task.
private def shop (i : TwoProcessorFixedAllocationTotalCompletionInstance) :
    MultipurposeFlowShopThreeJobsInstance :=
  (2, [[0], [1], [0, 1]], [0, 0, 0] :: i.1.map times, i.2)

private theorem wellFormed_shop (i : TwoProcessorFixedAllocationTotalCompletionInstance) :
    WellFormed (shop i) ↔ TwoProcessorFixedAllocationTotalCompletion.WellFormed i := by
  have hs : StagesWellFormed 2 [[0], [1], [0, 1]] := by unfold StagesWellFormed; decide
  constructor
  · rintro ⟨-, -, h, -⟩ t ht
    exact valid_of_length_times (h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht)))
  · refine fun h => ⟨rfl, hs, ?_, Nat.succ_pos _⟩
    intro job hj
    rcases List.mem_cons.mp hj with rfl | hj
    · rfl
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hj
      obtain ⟨hp, hne, hd, hb⟩ := h t ht
      exact (times_of_valid hp hne hd hb).1

/-! ### Schedules of the tasks and of the jobs -/

section Schedule

variable (i : TwoProcessorFixedAllocationTotalCompletionInstance)

-- The job of the task with index `a`.
private def job (a : Fin i.1.length) : Job (shop i) := ⟨a + 1, by simp [shop]⟩

private theorem job_injective : Function.Injective (job i) := fun a b h => by
  simpa [job, Fin.ext_iff] using h

private theorem time_job (a : Fin i.1.length) (s : Stage (shop i)) :
    processingTime (shop i) (job i a) s = (times (i.1.get a)).getD s 0 := by
  simp [processingTime, shop, job]

private def idle : Job (shop i) := ⟨0, Nat.succ_pos _⟩

private theorem time_idle (s : Stage (shop i)) : processingTime (shop i) (idle i) s = 0 := by
  change Fin 3 at s
  fin_cases s <;> rfl

private theorem job_cases (j : Job (shop i)) : j = idle i ∨ ∃ a, j = job i a := by
  obtain ⟨_ | n, hn⟩ := j
  · exact .inl rfl
  · exact .inr ⟨⟨n, by simpa [shop] using hn⟩, rfl⟩

private theorem sum_jobs (f : Job (shop i) → ℕ) :
    ∑ j, f j = f (idle i) + ∑ a, f (job i a) := by
  refine (Fin.sum_univ_succ (n := (i.1.map times).length) f).trans (congrArg _ ?_)
  exact (Equiv.sum_comp (finCongr (by simp)) fun j => f j.succ).symm

variable {i}

-- A schedule of the tasks is a schedule of the jobs: every operation of a job starts when its task
-- does. Conversely, the start times of the operations that take time are a schedule of the tasks.
private theorem feasible_shop (hi : TwoProcessorFixedAllocationTotalCompletion.WellFormed i) :
    MultiprocessorTaskOpenShopTwoMachinesTotalCompletionFeasible (shop i) ↔
      TwoProcessorFixedAllocationTotalCompletionFeasible i := by
  have hrow : ∀ a : Fin i.1.length, ∃ s : Stage (shop i),
      (∀ s', processingTime (shop i) (job i a) s' = if s' = s then (i.1.get a).1 else 0) ∧
        ∀ k, k ∈ (shop i).2.1.get s ↔ k ∈ (i.1.get a).2 := fun a => by
    obtain ⟨hp, hne, hd, hb⟩ := hi _ (List.get_mem i.1 a)
    obtain ⟨-, s, h₁, h₂⟩ := times_of_valid hp hne hd hb
    exact ⟨s, fun s' => (time_job i a s').trans (h₁ s'), h₂⟩
  choose st hst hmem using hrow
  have own : ∀ a, processingTime (shop i) (job i a) (st a) = (i.1.get a).1 := fun a => by
    rw [hst, ite_eq_left rfl]
  constructor
  · rintro ⟨σ, ⟨-, hσ⟩, hsum⟩
    refine ⟨fun a => σ (job i a) (st a), fun a b hab ⟨k, ha, hb⟩ => ?_, ?_⟩
    · have h := hσ (job i a) (st a) (job i b) (st b)
        (fun h => hab (job_injective i (congrArg Prod.fst h)))
        ⟨k, (hmem a k).mpr ha, (hmem b k).mpr hb⟩
      rw [own, own] at h
      have ha0 := (hi _ (List.get_mem i.1 a)).1
      have hb0 := (hi _ (List.get_mem i.1 b)).1
      beta_reduce
      by_contra hc
      refine Finset.disjoint_left.mp h (mem_Ico.mpr ⟨le_max_left _ (σ (job i b) (st b)), ?_⟩)
        (mem_Ico.mpr ⟨le_max_right _ _, ?_⟩) <;> omega
    · rw [sum_jobs] at hsum
      refine le_trans (Finset.sum_le_sum fun a _ => ?_) (le_of_add_le_right hsum)
      rw [← own a]
      exact le_sup (f := fun s => σ (job i a) s + processingTime (shop i) (job i a) s)
        (mem_univ (st a))
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨σ, h0, hσ⟩ : ∃ σ : Job (shop i) → ℕ, σ (idle i) = 0 ∧ ∀ a, σ (job i a) = s a :=
      ⟨fun j => (0 :: List.ofFn s).getD j 0, rfl, fun a => by simp [job]⟩
    -- Only the operations `(job i a, st a)` take any time.
    have busy : ∀ j t, processingTime (shop i) j t = 0 ∨ ∃ a, j = job i a ∧ t = st a := by
      intro j t
      rcases job_cases i j with rfl | ⟨a, rfl⟩
      · exact .inl (time_idle i t)
      · by_cases e : t = st a
        · exact .inr ⟨a, rfl, e⟩
        · exact .inl (by rw [hst, ite_eq_right e])
    refine ⟨fun j _ => σ j, ⟨fun j t t' ht => ?_, ?_⟩, ?_⟩
    · rcases busy j t with h | ⟨a, rfl, rfl⟩
      · simp [h]
      rcases busy (job i a) t' with h | ⟨b, hb, rfl⟩
      · simp [h]
      · exact absurd (congrArg st (job_injective i hb)) ht
    · rintro j t j' t' hne ⟨k, hk, hk'⟩
      rcases busy j t with h | ⟨a, rfl, rfl⟩
      · simp [h]
      rcases busy j' t' with h | ⟨b, rfl, rfl⟩
      · simp [h]
      have h := hs a b (fun h => hne (by rw [h])) ⟨k, (hmem a k).mp hk, (hmem b k).mp hk'⟩
      refine Finset.disjoint_left.mpr fun x hx hy => ?_
      simp only [hσ, own, mem_Ico] at hx hy
      omega
    · rw [sum_jobs]
      have hf : completionTime (processingTime (shop i)) (fun j _ => σ j) (idle i) ≤ 0 :=
        Finset.sup_le fun t _ => by simp [h0, time_idle]
      refine (Nat.add_le_add hf (Finset.sum_le_sum fun a _ => ?_)).trans
        ((Nat.zero_add _).trans_le hsum)
      refine Finset.sup_le fun t _ => ?_
      simp only [hσ, hst]
      split <;> omega

end Schedule

/-! ### Polynomial time -/

-- Comparing encodings tests in polynomial time whether a raw polynomial-time map takes the value
-- `b`.
private theorem polyEqConst {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    [DecidableEq β] {f : α → β} (hf : PolyRaw f) (b : β) :
    PolyRaw fun a => decide (f a = b) := by
  have test : ∀ u : List Bool, ComplexityTheory.IsPolyTime fun x => x == u := by
    intro u
    induction u with
    | nil =>
      convert polyIsEmpty using 2 with x
      cases x <;> rfl
    | cons c u ih =>
      have head := ComplexityTheory.IsPolyTime.combine (fun e d => !e && d == c) polyIsEmpty
        (polyHead polyId)
      convert ComplexityTheory.IsPolyTime.combine Bool.and head (polyTail.comp ih) using 2 with x
      cases x <;> simp
  obtain ⟨F, hF, hFe⟩ := hf
  refine ⟨fun x => [F x == bitEncode b], polyBit (hF.comp (test _)), fun a => ?_⟩
  have hinj : bitEncode (f a) = bitEncode b ↔ f a = b :=
    ⟨fun h => Option.some.inj (by rw [← bitDecode_bitEncode, h, bitDecode_bitEncode]),
      congrArg _⟩
  simp only [hFe, PolyRaw.encode_bool, beq_eq_decide, hinj]

private theorem polyTimes : PolyRaw times := by
  have p : PolyRaw fun t : ℕ × List ℕ => t.1 := PolyRaw.fst
  have z : PolyRaw fun _ : ℕ × List ℕ => 0 := PolyRaw.const 0
  have F (c : List ℕ) : PolyRaw fun t : ℕ × List ℕ => decide (t.2 = c) :=
    polyEqConst PolyRaw.snd c
  refine ((polyEqConst p 0).ite .nil ((F [0]).ite (p.cons (z.cons z.singleton))
    ((F [1]).ite (z.cons (p.cons z.singleton)) (((F [0, 1]).boolOp or (F [1, 0])).ite
      (z.cons (z.cons p.singleton)) .nil)))).congr fun t => ?_
  simp only [times, Bool.or_eq_true, decide_eq_true_eq]

private theorem polyShop : PolyRaw shop := by
  have jobs : PolyRaw fun i : TwoProcessorFixedAllocationTotalCompletionInstance =>
      i.1.map times :=
    PolyRaw.fst.listMap (f := fun _ t => times t) (PolyRaw.snd.comp polyTimes)
  exact (PolyRaw.const 2).pair ((PolyRaw.const [[0], [1], [0, 1]]).pair
    (((PolyRaw.const [0, 0, 0]).cons jobs).pair PolyRaw.snd))

-- `P2|fixᵢ|∑Cᵢ` is the case of `OMPT2||ΣC_i` in which one operation of every job takes time.
private theorem fixedAllocation_reduction :
    Cslib.Complexity.PolyManyOneRed twoProcessorFixedAllocationTotalCompletionDec
      multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec := by
  have hc : PolyCanonical TwoProcessorFixedAllocationTotalCompletionInstance :=
    polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list polyCanonical_nat))) polyCanonical_nat
  have hd : PolyDecodable TwoProcessorFixedAllocationTotalCompletionInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list polyDecodable_nat))) polyDecodable_nat
  -- A bit string that encodes no instance goes to an open shop without processors.
  refine ⟨_, (polyShop.decodeElim hc hd (0, [], [], 0)).comp
    KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff]
  cases hx : bitDecode (α := TwoProcessorFixedAllocationTotalCompletionInstance) x with
  | none =>
    simp [twoProcessorFixedAllocationTotalCompletionDec,
      multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec, hx, WellFormed]
  | some i =>
    simp only [twoProcessorFixedAllocationTotalCompletionDec,
      multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec, hx, Function.comp_apply,
      Option.elim_some, bitDecode_bitEncode, decide_eq_true_eq, wellFormed_shop]
    exact and_congr_right fun h => (feasible_shop h).symm

/-- **SAT reduces to `OMPT2||ΣC_i`.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Brucker (2007), Chapter 11; Achugbue and Chin (1982);
Brucker and Knust, *Complexity results for scheduling problems*. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskOpenShopTwoMachinesTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    satDec_polyManyOneRed_twoProcessorFixedAllocationTotalCompletion fixedAllocation_reduction

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion
