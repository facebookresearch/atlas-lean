/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ConcaveGeneralizedFlow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Concave flow examples

One arc has gain $\min(2x,3)$. Two different flows turn out to be globally optimal,
while paying too much at a vertex loses feasibility after imposing the reference-cost cap.
-/

namespace ConcaveGeneralizedFlowTest

open MathlibExt.GraphTheory.ConcaveFlow Finset

private abbrev E : Finset (Fin 2 × Fin 2) := {(0, 1)}

private noncomputable def net : Network (Fin 2) where
  arcs := E
  oriented := by decide
  lo := fun _ ↦ 0
  hi := fun _ ↦ 3
  bounds := by intro _; norm_num
  gain := fun _ x ↦ ↑(min (2 * x) 3)
  continuous := fun _ ↦ (WithBot.continuous_coe.comp
    ((continuous_const.mul continuous_id).min continuous_const)).continuousOn
  monotone := fun _ _ _ _ _ h ↦ WithBot.coe_le_coe.mpr (min_le_min (by linarith) le_rfl)
  concave := by
    intro _ x _ y _ a b ha hb hab r s hr hs
    obtain rfl := WithBot.coe_inj.mp hr; obtain rfl := WithBot.coe_inj.mp hs
    apply WithBot.coe_le_coe.mpr; apply le_min
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_left (2 * x) 3) ha,
        mul_le_mul_of_nonneg_left (min_le_left (2 * y) 3) hb]
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_right (2 * x) 3) ha,
        mul_le_mul_of_nonneg_left (min_le_right (2 * y) 3) hb]
  demand i := if i = 0 then -2 else 4
  sink := 1
  penalty i := if i = 0 then 3 else 2
  positive := by intro i; split <;> norm_num

private def slack (i : Fin 2) : ℝ := if i = 0 then 0 else 1
private def price (i : Fin 2) : ℝ := if i = 0 then 0 else 2
private abbrev flow (r : ℝ) : net.arcs → ℝ := fun _ ↦ r

private def edge : net.arcs := ⟨(0, 1), by decide⟩

private theorem only_arc {B : Type*} [AddCommMonoid B] (k : net.arcs → B) : ∑ e, k e = k edge :=
  sum_eq_single edge (fun e _ ne ↦ (ne (Subtype.ext (mem_singleton.mp e.prop))).elim)
    (by simp)

private theorem excess (r : ℝ) : net.formulations.excess (flow r) 0 = ↑(2 - r) ∧
    net.formulations.excess (flow r) 1 = ↑(min (2 * r) 3 - 4) := by
  rw [net.formulations.excess_eq (flow r) 0, net.formulations.excess_eq (flow r) 1]
  have tail (e : net.arcs) : e.val.1 = 0 :=
    congrArg Prod.fst (mem_singleton.mp e.prop : e.val = (0, 1))
  have head (e : net.arcs) : e.val.2 = 1 :=
    congrArg Prod.snd (mem_singleton.mp e.prop : e.val = (0, 1))
  simp only [sum_filter, head, tail, only_arc]
  simp only [show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide, ite_false, ite_true,
    zero_add, neg_zero, zero_sub]
  constructor
  · change (↑(-r - (-2)) : WithBot ℝ) = ↑(2 - r); congr 1; ring
  · change (↑(min (2 * r) 3) : WithBot ℝ) + ↑(-4 : ℝ) = ↑(min (2 * r) 3 - 4)
    rw [← WithBot.coe_add]; rfl

private theorem bounds (r : ℝ) (low : 3 / 2 ≤ r) (high : r ≤ 2) :
    net.formulations.IsSymmetricFeasible (flow r) slack := by
  rw [net.formulations.symmetricFeasible_iff]; refine ⟨?_, ?_, ?_⟩
  · apply (net.formulations.pseudoflow_iff _).mpr; intro e
    change 0 ≤ r ∧ r ≤ 3; constructor <;> linarith
  · intro i; simp [slack]; split <;> norm_num
  · intro i; fin_cases i
    · change 0 ≤ net.formulations.excess (flow r) 0 + ↑(slack 0)
      rw [(excess r).1]; change 0 ≤ (↑(2 - r) : WithBot ℝ) + ↑(0 : ℝ)
      rw [← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe]; linarith
    · change 0 ≤ net.formulations.excess (flow r) 1 + ↑(slack 1)
      rw [(excess r).2]; change 0 ≤ (↑(min (2 * r) 3 - 4) : WithBot ℝ) + ↑(1 : ℝ)
      rw [min_eq_right (by linarith : 3 ≤ 2 * r), ← WithBot.coe_add, ← WithBot.coe_zero,
        WithBot.coe_le_coe]; norm_num

-- Every flow in this nontrivial interval attains the dual lower bound 2.
private theorem optimal (r : ℝ) (low : 3 / 2 ≤ r) (high : r ≤ 2) :
    net.formulations.IsSymmetricOptimal (flow r) slack := by
  have pr : ∀ i, 0 ≤ price i ∧ price i ≤ net.penalty i := by
    intro i; fin_cases i <;> norm_num [price, net]
  have cap (e : net.arcs) (x : ℝ) (_ : x ∈ Set.Icc (net.lo e) (net.hi e)) (y : ℝ)
      (hy : net.gain e x = ↑y) : price e.val.2 * y - price e.val.1 * x ≤ 6 := by
    have he : e.val = (0, 1) := mem_singleton.mp e.prop
    rw [he]; obtain rfl := WithBot.coe_inj.mp hy; change 2 * min (2 * x) 3 - 0 * x ≤ 6
    linarith [min_le_right (2 * x) 3]
  apply (net.price_certificate price (fun _ ↦ 6) pr cap (bounds r low high)).2.2
  rw [net.formulations.symmetricCost_eq]; norm_num [net, slack, price, E, Fin.sum_univ_two]

example : net.formulations.IsSymmetricOptimal (flow (3 / 2)) slack ∧
    net.formulations.IsSymmetricOptimal (flow 2) slack := ⟨optimal _ (by norm_num) (by norm_num),
      optimal _ (by norm_num) (by norm_num)⟩

-- At optimal cost, the augmented sink has excess -2, not +2. An overpayment at the
-- receiver stays feasible in the original problem but exceeds the new arc capacity.
example : let H := net.fundingExtension 2 (by norm_num)
    let F := net.fundingEquiv 2 (by norm_num)
    H.formulations.IsSinkOptimal (F (flow 2, slack)) ∧
      H.formulations.excess (F (flow 2, slack)) none = ↑(-2 : ℝ) ∧
      ¬ H.formulations.IsSinkFeasible (F (flow 2, fun _ ↦ 2)) := by
  intro H F
  have cost : net.formulations.symmetricCost slack = 2 := by
    rw [net.formulations.symmetricCost_eq]; norm_num [net, slack, Fin.sum_univ_two]
  obtain ⟨hc, h⟩ := net.funding_reduction (bounds 2 (by norm_num) (by norm_num))
  generalize he : net.formulations.symmetricCost slack = C at hc h
  obtain rfl : C = 2 := he.symm.trans cost
  refine ⟨(h (flow 2) slack).2.2.2.mpr (optimal _ (by norm_num) (by norm_num)), ?_, ?_⟩
  · rw [(h (flow 2) slack).2.1, cost]
  · intro feasible; have pay := ((h (flow 2) (fun _ ↦ 2)).2.2.1.mp feasible).2 1
    norm_num [net] at pay

-- The sink can have negative excess. Its optimum here is -1, although the original
-- non-sink vertex is allowed to have an excess strictly greater than zero.
example : net.formulations.IsSinkOptimal (flow (3 / 2)) := by
  apply (net.formulations.sinkOptimal_iff _).mpr
  refine ⟨(net.formulations.sinkFeasible_iff _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ((net.formulations.symmetricFeasible_iff ..).mp
      (bounds (3 / 2) (by norm_num) (by norm_num))).1
  · intro v hv; fin_cases v
    · change 0 ≤ net.formulations.excess (flow (3 / 2)) 0; rw [(excess _).1]
      rw [← WithBot.coe_zero, WithBot.coe_le_coe]; norm_num
    · exact (hv rfl).elim
  · change ⊥ < net.formulations.excess (flow (3 / 2)) 1
    rw [(excess _).2]; exact WithBot.bot_lt_coe _
  · intro g _
    have same : g = flow (g edge) := by
      funext e; exact congrArg g (Subtype.ext (mem_singleton.mp e.prop) : e = edge)
    change net.formulations.excess g 1 ≤ net.formulations.excess (flow (3 / 2)) 1
    conv_lhs => rw [same, (excess _).2]
    rw [(excess _).2, WithBot.coe_le_coe]; norm_num

-- Named and bundled inputs compute the same problem, including the existing named binders.
example (N : Network (Fin 2)) :
    WantedExt.GraphTheory.ConcaveGeneralizedFlowProblemWanted.concaveGeneralizedFlowProblem (Fin 2)
      N.arcs N.oriented N.lo N.hi N.bounds N.gain N.continuous N.monotone N.concave
      N.demand N.sink N.penalty N.positive = N.formulations := rfl

-- Paying two units of slack at both vertices is feasible but is not optimal for flow 2.
example : net.formulations.IsSymmetricFeasible (flow 2) (fun _ ↦ 2) ∧
    ¬ net.formulations.IsSymmetricOptimal (flow 2) (fun _ ↦ 2) := by
  constructor
  · obtain ⟨box, _, _⟩ := (net.formulations.symmetricFeasible_iff ..).mp
      (bounds 2 (by norm_num) (by norm_num))
    apply (net.formulations.symmetricFeasible_iff ..).mpr
    refine ⟨box, fun _ ↦ by norm_num, ?_⟩
    intro i; fin_cases i
    · change 0 ≤ net.formulations.excess (flow 2) 0 + ↑(2 : ℝ)
      rw [(excess 2).1, ← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe]; norm_num
    · change 0 ≤ net.formulations.excess (flow 2) 1 + ↑(2 : ℝ)
      rw [(excess 2).2, ← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe]; norm_num
  · intro h
    have cheaper := ((net.formulations.symmetricOptimal_iff ..).mp h).2 _ _
      (bounds 2 (by norm_num) (by norm_num))
    simp only [net.formulations.symmetricCost_eq, Fin.sum_univ_two] at cheaper
    norm_num [net, slack] at cheaper

private noncomputable def dead : Network (Fin 2) := { net with
  gain := fun _ _ ↦ ⊥
  continuous := fun _ ↦ continuousOn_const
  monotone := fun _ _ _ _ _ _ ↦ le_rfl
  concave := by intros; contradiction }

-- No finite slack can compensate for delivery of minus infinity.
example : ¬ ∃ f l, dead.formulations.IsSymmetricFeasible f l := by
  intro h
  have impossible := (dead.discrepancy_slacks.1.mp h) ⟨(0, 1), by decide⟩
  exact impossible rfl

end ConcaveGeneralizedFlowTest
