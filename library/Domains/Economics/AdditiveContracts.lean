/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.HiddenAction
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Additive combinatorial contracts

One agent chooses a bundle of elementary actions. Each action adds to both success probability
and cost; failure pays zero and success pays the contractual share. This is not a game among
separate agents. The threshold bundle includes all actions with zero incremental utility. For
shares in `[0,1]` it is a principal-favorable best response, not necessarily the only one.

The input consists of `n` pairs of singleton weights and strictly positive costs, given as exact
rationals rather than a table of `2^n` bundle values or a demand oracle. The search is over linear
shares in `[0,1]`: it scores zero and each in-range singleton threshold. Repeated thresholds need
not be deduplicated. The scoring bound counts item evaluations, not binary bit operations.

Source: Dütting, Ezra, Feldman and Kesselheim, *Combinatorial Contracts*, arXiv:2109.14260v2,
§3, additive example following Observation 3.5.
-/

@[expose] public section

namespace Domains.Economics.AdditiveContracts

/-- **Normalized additive binary technology on elementary actions.**
A normalized additive binary technology on `n` elementary actions. -/
structure Model (n : ℕ) (K : Type*) [Field K] [LinearOrder K] where
  /-- The contribution of each action to the probability of success. -/
  weight : Fin n → K
  /-- The cost of each action. -/
  itemCost : Fin n → K
  /-- Success contributions are nonnegative. -/
  weight_nonneg : ∀ i, 0 ≤ weight i
  /-- Even the full bundle has success probability at most one. -/
  weight_sum_le_one : ∑ i, weight i ≤ 1
  /-- Every elementary action has strictly positive cost. -/
  itemCost_pos : ∀ i, 0 < itemCost i

namespace Model

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] (M : Model n K)

/-- Success probability is the sum of the singleton success contributions in the bundle. -/
def success (S : Finset (Fin n)) : K := ∑ i ∈ S, M.weight i

/-- The cost of the bundle is the sum of its singleton costs. -/
def cost (S : Finset (Fin n)) : K := ∑ i ∈ S, M.itemCost i

/-- A bundle's expected payment less its cost. -/
def agentUtility (a : K) (S : Finset (Fin n)) : K := a * M.success S - M.cost S

/-- **Principal's profit in the additive contract model.**
The principal keeps the unpaid fraction of the unit reward for success. -/
def profit (a : K) (S : Finset (Fin n)) : K := (1 - a) * M.success S

/-- A best response maximizes the agent's utility over every feasible bundle. -/
def BestResponse (a : K) (S : Finset (Fin n)) : Prop :=
  ∀ T, M.agentUtility a T ≤ M.agentUtility a S

/-- Favorable selection requires a best response with maximal principal profit among ties. -/
def Selected (a : K) (S : Finset (Fin n)) : Prop :=
  M.BestResponse a S ∧ ∀ T, M.BestResponse a T → M.profit a T ≤ M.profit a S

/-- Take exactly the actions with weakly nonnegative incremental agent utility. -/
def thresholdReply (a : K) : Finset (Fin n) :=
  Finset.univ.filter fun i => M.itemCost i ≤ a * M.weight i

@[simp]
theorem mem_thresholdReply {a : K} {i : Fin n} :
    i ∈ M.thresholdReply a ↔ M.itemCost i ≤ a * M.weight i := by
  simp [thresholdReply]

/-- Bundle utility separates into one incremental utility per chosen action. -/
theorem agentUtility_eq_sum (a : K) (S : Finset (Fin n)) :
    M.agentUtility a S = ∑ i ∈ S, (a * M.weight i - M.itemCost i) := by
  simp only [agentUtility, success, cost, Finset.sum_sub_distrib, Finset.mul_sum]

@[simp]
theorem success_empty : M.success ∅ = 0 := Finset.sum_empty

@[simp]
theorem cost_empty : M.cost ∅ = 0 := Finset.sum_empty

section Ordered

variable [IsStrictOrderedRing K]

/-- Every bundle gives a nonnegative success probability. -/
theorem success_nonneg (S : Finset (Fin n)) : 0 ≤ M.success S :=
  Finset.sum_nonneg fun i _ => M.weight_nonneg i

/-- Every bundle has success probability at most one. -/
theorem success_le_one (S : Finset (Fin n)) : M.success S ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    fun i _ _ => M.weight_nonneg i).trans M.weight_sum_le_one

/-- At every share, the threshold bundle maximizes the agent's utility over all bundles. -/
theorem thresholdReply_bestResponse (a : K) : M.BestResponse a (M.thresholdReply a) := by
  intro S
  rw [M.agentUtility_eq_sum, M.agentUtility_eq_sum]
  apply le_trans (b := ∑ i ∈ S ∩ M.thresholdReply a, (a * M.weight i - M.itemCost i))
  · apply Finset.sum_le_sum_of_subset_of_nonpos Finset.inter_subset_left
    intro i hi hnot
    apply sub_nonpos.mpr
    apply le_of_not_ge
    intro h
    exact hnot (Finset.mem_inter.mpr ⟨hi, (M.mem_thresholdReply).mpr h⟩)
  · apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    exact fun _ hi _ => sub_nonneg.mpr ((M.mem_thresholdReply).mp hi)

/-- Every best response is a subset of the threshold bundle: none of its actions has negative
incremental utility. -/
theorem BestResponse.subset_thresholdReply {a : K} {S : Finset (Fin n)}
    (hS : M.BestResponse a S) : S ⊆ M.thresholdReply a := by
  intro i hi
  have h := hS (S.erase i)
  rw [M.agentUtility_eq_sum, M.agentUtility_eq_sum, ← Finset.sum_erase_add S _ hi] at h
  apply M.mem_thresholdReply.mpr
  apply sub_nonneg.mp
  exact le_of_add_le_add_left (by simpa only [add_zero] using h)

/-- At a share at most one, the threshold bundle is a best response that earns the principal at
least as much as any other best response. -/
theorem thresholdReply_selected {a : K} (ha : a ≤ 1) : M.Selected a (M.thresholdReply a) := by
  refine ⟨M.thresholdReply_bestResponse a, fun S hS => ?_⟩
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ha)
  exact Finset.sum_le_sum_of_subset_of_nonneg (hS.subset_thresholdReply M)
    fun i _ _ => M.weight_nonneg i

/-- If an item's cost equals its share of the success reward, removing it from the threshold
bundle gives a distinct best response. No claim of favorable selection is made for that response. -/
theorem thresholdReply_erase_bestResponse {a : K} {i : Fin n}
    (hi : M.itemCost i = a * M.weight i) :
    M.BestResponse a ((M.thresholdReply a).erase i) ∧
      (M.thresholdReply a).erase i ≠ M.thresholdReply a := by
  have him : i ∈ M.thresholdReply a := M.mem_thresholdReply.mpr hi.le
  have heq : M.agentUtility a (M.thresholdReply a) =
      M.agentUtility a ((M.thresholdReply a).erase i) := by
    rw [M.agentUtility_eq_sum, M.agentUtility_eq_sum,
      ← Finset.sum_erase_add (M.thresholdReply a) _ him, hi, sub_self, add_zero]
  refine ⟨fun S => heq ▸ M.thresholdReply_bestResponse a S, ?_⟩
  intro h
  exact Finset.notMem_erase i _ (h ▸ him)

/-- The agent's utility at any best response is nonnegative, so it meets outside utility zero. -/
theorem BestResponse.agentUtility_nonneg {a : K} {S : Finset (Fin n)}
    (hS : M.BestResponse a S) : 0 ≤ M.agentUtility a S := by
  simpa [agentUtility] using hS ∅

end Ordered

/-- The candidate list starts at zero and has one entry for each in-range singleton threshold.
The same value may occur for more than one action. -/
def candidates : List K :=
  0 :: (List.finRange n).filterMap fun i =>
    if 0 < M.weight i ∧ M.itemCost i ≤ M.weight i then
      some (M.itemCost i / M.weight i)
    else none

/-- Candidate membership is exactly zero or an in-range positive-weight threshold. -/
theorem mem_candidates {a : K} : a ∈ M.candidates ↔
    a = 0 ∨ ∃ i, 0 < M.weight i ∧ M.itemCost i ≤ M.weight i ∧ a = M.itemCost i / M.weight i := by
  simp only [candidates, List.mem_cons, List.mem_filterMap, List.mem_finRange, true_and]
  apply or_congr Iff.rfl
  apply exists_congr
  intro i
  by_cases h : 0 < M.weight i ∧ M.itemCost i ≤ M.weight i
  · simp [h, eq_comm]
  · simp [h, ← and_assoc]

/-- Even with repeated ratios, the list has at most one entry per action plus zero. -/
theorem candidates_length_le : M.candidates.length ≤ n + 1 := by
  simp only [candidates, List.length_cons]
  apply Nat.add_le_add_right
  simpa only [List.length_finRange] using List.length_filterMap_le _ (List.finRange n)

section Ordered

variable [IsStrictOrderedRing K]

/-- The generated thresholds are feasible shares, including the endpoint one when it occurs. -/
theorem candidate_feasible {a : K} (ha : a ∈ M.candidates) : 0 ≤ a ∧ a ≤ 1 := by
  rcases M.mem_candidates.mp ha with rfl | ⟨i, hw, hc, rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg (M.itemCost_pos i).le hw.le, (div_le_one₀ hw).mpr hc⟩

private theorem threshold_candidate_of_mem {a : K} {i : Fin n} (ha : a ≤ 1)
    (hi : i ∈ M.thresholdReply a) :
    0 < M.weight i ∧ M.itemCost i / M.weight i ∈ M.candidates ∧ M.itemCost i / M.weight i ≤ a := by
  have hcost := M.mem_thresholdReply.mp hi
  have hw : 0 < M.weight i := by
    by_contra! h
    have hz := le_antisymm h (M.weight_nonneg i)
    rw [hz, mul_zero] at hcost
    exact (M.itemCost_pos i).not_ge hcost
  have hfeasible := hcost.trans (mul_le_of_le_one_left hw.le ha)
  exact ⟨hw, M.mem_candidates.mpr (Or.inr ⟨i, hw, hfeasible, rfl⟩),
    (div_le_iff₀ hw).mpr hcost⟩

/-- For `a` in `[0,1]`, some candidate `b ≤ a` induces the same threshold bundle as `a`. -/
theorem exists_candidate_same_reply {a : K} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ b ∈ M.candidates, b ≤ a ∧ M.thresholdReply b = M.thresholdReply a := by
  let C := M.candidates.toFinset.filter (· ≤ a)
  have mem (b : K) : b ∈ C ↔ b ∈ M.candidates ∧ b ≤ a := by simp [C]
  have hC : C.Nonempty := ⟨0, (mem 0).mpr ⟨M.mem_candidates.mpr (Or.inl rfl), ha0⟩⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image C id hC
  obtain ⟨hbc, hba⟩ := (mem b).mp hb
  refine ⟨b, hbc, hba, Finset.Subset.antisymm ?_ ?_⟩
  · intro i hi
    exact M.mem_thresholdReply.mpr ((M.mem_thresholdReply.mp hi).trans
      (mul_le_mul_of_nonneg_right hba (M.weight_nonneg i)))
  · intro i hi
    obtain ⟨hw, hc, hca⟩ := M.threshold_candidate_of_mem ha1 hi
    exact M.mem_thresholdReply.mpr ((div_le_iff₀ hw).mp (hmax _ ((mem _).mpr ⟨hc, hca⟩)))

/-- For any share `a` in `[0,1]`, some candidate earns at least as much for the principal as
`a`, evaluating each share at its own threshold bundle. -/
theorem exists_candidate_profit_ge {a : K} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ b ∈ M.candidates, M.profit a (M.thresholdReply a) ≤ M.profit b (M.thresholdReply b) := by
  obtain ⟨b, hb, hba, heq⟩ := M.exists_candidate_same_reply ha0 ha1
  refine ⟨b, hb, ?_⟩
  rw [heq]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hba 1) (M.success_nonneg _)

end Ordered

/-- The score calculation visits the `n` input items once, keeping each selected weight. -/
def scoreItems (a : K) : List K :=
  (List.finRange n).map fun i => if M.itemCost i ≤ a * M.weight i then M.weight i else 0

/-- The score at share `a` is `(1 - a)` times the sum of weights of items satisfying
`itemCost i ≤ a * weight i`. It is computed directly from singleton data. -/
def shareProfit (a : K) : K := (1 - a) * (scoreItems M a).sum

/-- The executable score agrees with the principal's profit at the threshold bundle. -/
theorem shareProfit_eq (a : K) : M.shareProfit a = M.profit a (M.thresholdReply a) := by
  simp only [shareProfit, scoreItems, profit, success, thresholdReply, Finset.sum_filter,
    Fin.sum_univ_def]

/-- Compute and store one score per candidate before running the maximum scan. -/
def candidateScores : List (K × K) := M.candidates.map fun a => (a, M.shareProfit a)

/-- Evaluate each candidate linear share and return the first maximizer in list order,
starting with zero. On rational input this is executable. -/
def optimalShare : K := (((candidateScores M).argmax Prod.snd).getD (0, 0)).1

/-- The number of item evaluations charged to scoring: one for each action at each candidate.
This arithmetic-operation count does not charge threshold generation, comparisons of already
computed scores, or the bit cost of rational arithmetic. -/
def profitItemEvaluations : ℕ := (M.candidates.flatMap (scoreItems M)).length

/-- Every score has precisely `n` item evaluations, including zeros for omitted actions. -/
theorem profitItemEvaluations_eq : M.profitItemEvaluations = n * M.candidates.length := by
  simp only [profitItemEvaluations, List.length_flatMap, scoreItems, List.length_map,
    List.length_finRange]
  change (M.candidates.map (Function.const K n)).sum = _
  rw [List.map_const, List.sum_replicate, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

/-- The scoring pass uses at most `n * (n + 1)` item evaluations in the stated cost model. -/
theorem profitItemEvaluations_le : M.profitItemEvaluations ≤ n * (n + 1) := by
  rw [M.profitItemEvaluations_eq]
  exact Nat.mul_le_mul_left n M.candidates_length_le

private theorem exists_candidate_argmax :
    ∃ a ∈ M.candidates, (M.candidateScores.argmax Prod.snd) = some (a, M.shareProfit a) := by
  cases h : M.candidateScores.argmax Prod.snd with
  | none =>
    have hempty := List.argmax_eq_none.mp h
    simp [candidateScores, candidates] at hempty
  | some p =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.argmax_mem h : p ∈ M.candidateScores)
    exact ⟨a, ha, rfl⟩

/-- The returned share belongs to the candidate list and scores at least as much as every
listed share. Distinct candidates may tie. -/
theorem optimalShare_best_candidate : M.optimalShare ∈ M.candidates ∧
    ∀ b ∈ M.candidates, M.shareProfit b ≤ M.shareProfit M.optimalShare := by
  obtain ⟨a, ha, h⟩ := exists_candidate_argmax M
  have hout : M.optimalShare = a := by simp [optimalShare, h]
  rw [hout]
  refine ⟨ha, fun b hb => ?_⟩
  have hb' : (b, M.shareProfit b) ∈ M.candidateScores := List.mem_map.mpr ⟨b, hb, rfl⟩
  exact List.le_of_mem_argmax (f := Prod.snd) hb' h

private theorem idxOf_scorePair (a : K) (l : List K) :
    (l.map fun b => (b, M.shareProfit b)).idxOf (a, M.shareProfit a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : a = b
    · subst b
      simp
    · simp [Ne.symm h, ih]

/-- For any candidate with the same score as the returned share, the returned share occurs no
later in the list. Its score is maximal by `optimalShare_best_candidate`. -/
theorem optimalShare_earliest_maximizer {b : K} (hb : b ∈ M.candidates)
    (ht : M.shareProfit b = M.shareProfit M.optimalShare) :
    M.candidates.idxOf M.optimalShare ≤ M.candidates.idxOf b := by
  obtain ⟨a, _, h⟩ := exists_candidate_argmax M
  have hout : M.optimalShare = a := by simp [optimalShare, h]
  rw [hout] at ht ⊢
  have hb' : (b, M.shareProfit b) ∈ M.candidateScores := List.mem_map.mpr ⟨b, hb, rfl⟩
  have hle := (List.mem_argmax_iff (f := Prod.snd)).mp h |>.2.2 _ hb' ht.ge
  simpa only [candidateScores, idxOf_scorePair M] using hle

section Ordered

variable [IsStrictOrderedRing K]

/-- The finite search returns a feasible share and a principal-favorable bundle. -/
theorem optimalShare_selected :
    (0 ≤ M.optimalShare ∧ M.optimalShare ≤ 1) ∧
      M.Selected M.optimalShare (M.thresholdReply M.optimalShare) := by
  have hf := M.candidate_feasible M.optimalShare_best_candidate.1
  exact ⟨hf, M.thresholdReply_selected hf.2⟩

/-- At its threshold bundle, the returned share earns the principal at least as much as any
linear share in `[0,1]` evaluated at any agent best response. -/
theorem optimalShare_maximizes {a : K} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {S : Finset (Fin n)} (hS : M.BestResponse a S) :
    M.profit a S ≤ M.profit M.optimalShare (M.thresholdReply M.optimalShare) := by
  obtain ⟨b, hb, h⟩ := M.exists_candidate_profit_ge ha0 ha1
  have hscan := M.optimalShare_best_candidate.2 b hb
  rw [M.shareProfit_eq, M.shareProfit_eq] at hscan
  exact ((M.thresholdReply_selected ha1).2 S hS).trans (h.trans hscan)

end Ordered

section RationalInput

variable (Q : Model n ℚ) (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Interpret the same rational singleton data in an ordered field, in particular the reals. -/
def ratCast : Model n K where
  weight i := (Q.weight i : K)
  itemCost i := (Q.itemCost i : K)
  weight_nonneg i := Rat.cast_nonneg.mpr (Q.weight_nonneg i)
  weight_sum_le_one := by
    have h : (↑(∑ i, Q.weight i) : K) ≤ (↑(1 : ℚ) : K) :=
      Rat.cast_le.mpr Q.weight_sum_le_one
    rw [Rat.cast_one] at h
    exact (map_sum (Rat.castHom K) Q.weight Finset.univ).symm.le.trans h
  itemCost_pos i := Rat.cast_pos.mpr (Q.itemCost_pos i)

/-- Summing the embedded weights preserves every bundle's success probability. -/
theorem success_ratCast (S : Finset (Fin n)) :
    (Q.ratCast K).success S = (Q.success S : K) :=
  (map_sum (Rat.castHom K) Q.weight S).symm

/-- Casting the rational item costs into the ordered field preserves each bundle's cost:
`(Q.ratCast K).cost S = (Q.cost S : K)`. -/
theorem cost_ratCast (S : Finset (Fin n)) :
    (Q.ratCast K).cost S = (Q.cost S : K) :=
  (map_sum (Rat.castHom K) Q.itemCost S).symm

@[simp]
theorem thresholdReply_ratCast (a : ℚ) :
    (Q.ratCast K).thresholdReply (a : K) = Q.thresholdReply a := by
  ext i
  simp only [mem_thresholdReply, ratCast, ← Rat.cast_mul, Rat.cast_le]

/-- At a rational share the principal's profit commutes with the embedding. -/
theorem profit_ratCast (a : ℚ) (S : Finset (Fin n)) :
    (Q.ratCast K).profit (a : K) S = (Q.profit a S : K) := by
  simp only [profit, Q.success_ratCast, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]

/-- Changing scalar fields preserves all candidate shares and their list order. -/
theorem candidates_ratCast :
    (Q.ratCast K).candidates = Q.candidates.map (fun q : ℚ => (q : K)) := by
  simp only [candidates, List.map_cons, Rat.cast_zero, List.map_filterMap]
  congr 1
  apply List.filterMap_congr rfl
  intro i _
  simp only [ratCast, Rat.cast_pos, Rat.cast_le]
  split <;> simp [Rat.cast_div]

/-- The rational algorithm's output is still feasible and favorably selected in the larger field. -/
theorem ratCast_optimalShare_selected :
    (0 ≤ (Q.optimalShare : K) ∧ (Q.optimalShare : K) ≤ 1) ∧
      (Q.ratCast K).Selected (Q.optimalShare : K) (Q.thresholdReply Q.optimalShare) := by
  have hf := Q.optimalShare_selected.1
  have h0 : 0 ≤ (Q.optimalShare : K) := Rat.cast_nonneg.mpr hf.1
  have h1 : (Q.optimalShare : K) ≤ 1 := by
    simpa only [Rat.cast_one] using (Rat.cast_le (K := K)).mpr hf.2
  refine ⟨⟨h0, h1⟩, ?_⟩
  simpa only [Q.thresholdReply_ratCast] using (Q.ratCast K).thresholdReply_selected h1

/-- A rationally computed share maximizes profit even against linear shares in `[0,1]` in the
larger field, with any agent best response. In particular competitors may be irrational. -/
theorem ratCast_optimalShare_maximizes {a : K} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {S : Finset (Fin n)} (hS : (Q.ratCast K).BestResponse a S) :
    (Q.ratCast K).profit a S ≤
      (Q.ratCast K).profit (Q.optimalShare : K) (Q.thresholdReply Q.optimalShare) := by
  let N := Q.ratCast K
  obtain ⟨b, hb, hdom⟩ := N.exists_candidate_profit_ge ha0 ha1
  rw [Q.candidates_ratCast] at hb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  have hscan : (Q.shareProfit q : K) ≤ (Q.shareProfit Q.optimalShare : K) :=
    Rat.cast_le.mpr (Q.optimalShare_best_candidate.2 q hq)
  have hstep := ((N.thresholdReply_selected ha1).2 S hS).trans hdom
  refine hstep.trans ?_
  simpa only [N, Q.thresholdReply_ratCast, Q.profit_ratCast, Q.shareProfit_eq] using hscan

end RationalInput

section BinaryOutcome

open Convexity MathlibExt.Economics.ExpectedUtility

variable (N : Model n ℝ)

/-- Realize the additive technology with reward zero at outcome `0` (failure) and reward one
at outcome `1` (success). -/
noncomputable def toHiddenAction : HiddenAction.Model (Finset (Fin n)) (Fin 2) where
  law S := mix (N.success S) (N.success_nonneg S) (N.success_le_one S)
    (StdSimplex.single 1) (StdSimplex.single 0)
  cost := N.cost
  cost_nonneg _ := Finset.sum_nonneg fun i _ => (N.itemCost_pos i).le
  reward o := if o = 1 then 1 else 0

@[simp]
theorem toHiddenAction_cost_empty : N.toHiddenAction.cost ∅ = 0 := N.cost_empty

@[simp]
theorem toHiddenAction_reward_zero : N.toHiddenAction.reward 0 = 0 := by
  simp [toHiddenAction]

@[simp]
theorem toHiddenAction_reward_one : N.toHiddenAction.reward 1 = 1 := by
  simp [toHiddenAction]

/-- Payment in the binary model is the expectation of the two promised wages. -/
theorem toHiddenAction_payment (w : Fin 2 → ℝ) (S : Finset (Fin n)) :
    N.toHiddenAction.payment w S = N.success S * w 1 + (1 - N.success S) * w 0 := by
  unfold HiddenAction.Model.payment toHiddenAction
  rw [expectedUtility_mix, expectedUtility_single, expectedUtility_single]

/-- Under failure wage zero and success wage `a`, the embedded agent has the same utility. -/
theorem toHiddenAction_agentUtility_share (a : ℝ) (S : Finset (Fin n)) :
    N.toHiddenAction.agentUtility (fun o => if o = 1 then a else 0) S = N.agentUtility a S := by
  rw [HiddenAction.Model.agentUtility, N.toHiddenAction_payment]
  simp [toHiddenAction, agentUtility, mul_comm]

/-- The embedded principal's profit under a share agrees with the additive profit formula. -/
theorem toHiddenAction_profit_share (a : ℝ) (S : Finset (Fin n)) :
    N.toHiddenAction.profit (fun o => if o = 1 then a else 0) S = N.profit a S := by
  rw [HiddenAction.Model.profit, N.toHiddenAction_payment, N.toHiddenAction_payment]
  simp [profit, sub_mul, mul_comm]

/-- Embedding does not alter the agent's best responses to a share. -/
theorem toHiddenAction_bestResponse_share_iff (a : ℝ) (S : Finset (Fin n)) :
    N.toHiddenAction.BestResponse (fun o => if o = 1 then a else 0) S ↔ N.BestResponse a S := by
  simp only [HiddenAction.Model.BestResponse, BestResponse, N.toHiddenAction_agentUtility_share]

/-- Embedding preserves not just best responses but also principal-favorable selection. -/
theorem toHiddenAction_selected_share_iff (a : ℝ) (S : Finset (Fin n)) :
    N.toHiddenAction.Selected (fun o => if o = 1 then a else 0) S ↔ N.Selected a S := by
  simp only [HiddenAction.Model.Selected, Selected, N.toHiddenAction_bestResponse_share_iff,
    N.toHiddenAction_profit_share]

/-- In the binary hidden-action model, the computed rational share lies in `[0,1]` and its
threshold bundle is a principal-favorable response. This pair earns at least as much for the
principal as any real linear share in `[0,1]` paired with any weak best response. -/
theorem ratCast_optimalShare_hiddenAction (Q : Model n ℚ) :
    let H := (Q.ratCast ℝ).toHiddenAction
    let w := fun o : Fin 2 => if o = 1 then (Q.optimalShare : ℝ) else 0
    (0 ≤ (Q.optimalShare : ℝ) ∧ (Q.optimalShare : ℝ) ≤ 1) ∧
      H.Selected w (Q.thresholdReply Q.optimalShare) ∧
      ∀ (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ S,
        H.BestResponse (fun o => if o = 1 then a else 0) S →
        H.profit (fun o => if o = 1 then a else 0) S ≤
          H.profit w (Q.thresholdReply Q.optimalShare) := by
  dsimp only
  let N := Q.ratCast ℝ
  obtain ⟨hfeas, hsel⟩ := Q.ratCast_optimalShare_selected ℝ
  refine ⟨hfeas, (N.toHiddenAction_selected_share_iff _ _).mpr hsel, ?_⟩
  intro a ha0 ha1 S hS
  rw [N.toHiddenAction_profit_share, N.toHiddenAction_profit_share]
  exact Q.ratCast_optimalShare_maximizes ℝ ha0 ha1
    ((N.toHiddenAction_bestResponse_share_iff a S).mp hS)

end BinaryOutcome
end Model
end Domains.Economics.AdditiveContracts
