/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Labor.UrnBallHiringEmployment
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Properties of the urn-ball hiring probabilities

In a large directed-search market, a longer queue raises the probability that a firm hires
and lowers the probability that a given applicant gets the job. For a positive queue length
$a$, the two probabilities satisfy $h(a) = a q(a)$. With positive vacancy and application
costs $C$ and $S$, the comparison $C q(a) / f(a) ≥ S$ determines the maximal queue length.

The functions and cutoff come from `urnBallHiringEmployment`. The convention $q(0) = 1$
belongs to that specification. The logarithmic identity and the cost comparison concern
positive queues.

## References

* [A. Delacroix and S. Shi, *Directed Search On the Job and the Wage Ladder* (2003 working
  paper, p. 8, (2.3)–(2.5), p. 15, (3.3) and the following sentence, and p. 17,
  (4.5)–(4.7))][delacroix2003directed].
-/

open WantedExt.Economics.UrnBallHiringEmploymentWanted

namespace Domains.Economics.Labor

/-- **Properties of the urn-ball probabilities.** Let the vacancy cost $C$, application
cost $S$ and expected number $a$ of applicants per firm be positive. In the large-market
model, write $h(a) = 1 - e^{-a}$ for the firm's hiring probability, $q(a) = h(a)/a$ for
the applicant's employment probability and $f(a) = q(a)(e^a - 1 - a)$ for the offer
function. The positive cutoff $\bar a$ satisfies $e^{\bar a} - 1 - \bar a = C/S$.

Then $h'(a) > 0$, $q'(a) < 0$, $h(a) = a q(a)$ and $q(a) = -h(a)/\log(1 - h(a))$.
The cost ratio simplifies to $C q(a)/f(a) = C/(e^a - 1 - a)$ and is at least $S$ exactly
when $a \le \bar a$. The product identity and the simplified ratio are derived here from
the probability and offer formulas.

Source: [A. Delacroix and S. Shi, *Directed Search On the Job and the Wage Ladder* (University
of Toronto working paper, 2003, p. 8, (2.3)–(2.5), p. 15, (3.3) and the following sentence,
and p. 17, (4.5)–(4.7))][delacroix2003directed]. -/
public theorem urnBallProbabilityProperties (C S : ℝ) (hC : 0 < C) (hS : 0 < S)
    (a : ℝ) (ha : 0 < a) :
    let m := urnBallHiringEmployment C S hC hS
    (0 < deriv m.1.hireProb a ∧ deriv m.1.applicantHireProb a < 0) ∧
    m.1.hireProb a = a * m.1.applicantHireProb a ∧
    m.1.applicantHireProb a = -m.1.hireProb a / Real.log (1 - m.1.hireProb a) ∧
    C * m.1.applicantHireProb a / m.1.offerValue a = C / (Real.exp a - 1 - a) ∧
    (S ≤ C * m.1.applicantHireProb a / m.1.offerValue a ↔ a ≤ m.1.maxQueueLength) := by
  intro m
  obtain ⟨hh, hq, -, hf, hmax, hroot⟩ := m.2
  -- The formulas need only hold on a neighborhood of the positive argument.
  have hneg : HasDerivAt (fun x : ℝ => -x) (-1) a := (hasDerivAt_id' a).neg
  have hbase : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-a)) a := by
    simpa only [mul_neg_one, neg_neg] using hneg.exp.const_sub 1
  have dh : HasDerivAt m.1.hireProb (Real.exp (-a)) a := by
    apply hbase.congr_of_eventuallyEq
    apply Filter.eventuallyEq_of_mem (Ioi_mem_nhds ha)
    intro x hx
    exact hh x (Set.mem_Ioi.mp hx).le
  have dq : HasDerivAt m.1.applicantHireProb
      ((Real.exp (-a) * a - (1 - Real.exp (-a)) * 1) / a ^ 2) a := by
    apply (hbase.fun_div (hasDerivAt_id' a) ha.ne').congr_of_eventuallyEq
    apply Filter.eventuallyEq_of_mem (Ioi_mem_nhds ha)
    intro x hx
    exact hq x hx
  have hqpos : 0 < m.1.applicantHireProb a := by
    rw [hq a ha]
    exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))) ha
  have hratio : C * m.1.applicantHireProb a / m.1.offerValue a =
      C / (Real.exp a - 1 - a) := by
    rw [hf a ha.le, mul_comm C, mul_div_mul_left _ _ hqpos.ne']
  refine ⟨⟨?_, ?_⟩, ?_, ?_, hratio, ?_⟩
  · rw [dh.deriv]
    exact Real.exp_pos _
  · rw [dq.deriv]
    refine div_neg_of_neg_of_pos ?_ (pow_pos ha 2)
    have hbound : (a + 1) * Real.exp (-a) < 1 := by
      calc
        _ < Real.exp a * Real.exp (-a) :=
          mul_lt_mul_of_pos_right (Real.add_one_lt_exp ha.ne') (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith only [hbound]
  · rw [hh a ha.le, hq a ha]
    field_simp
  · rw [hq a ha, hh a ha.le, sub_sub_cancel, Real.log_exp,
      div_eq_div_iff ha.ne' (neg_ne_zero.mpr ha.ne')]
    ring
  · -- A larger denominator lowers the ratio. Compare it with the cutoff's denominator.
    have hden : 0 < Real.exp a - 1 - a := by
      linarith only [Real.add_one_lt_exp ha.ne']
    have hmono : StrictMonoOn (fun x : ℝ => Real.exp x - 1 - x) (Set.Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
      · exact ((Real.continuous_exp.sub continuous_const).sub continuous_id).continuousOn
      · intro x hx
        have hxpos : 0 < x := interior_subset hx
        have hd : HasDerivAt (fun t : ℝ => Real.exp t - 1 - t) (Real.exp x - 1) x :=
          ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x)
        rw [hd.deriv]
        exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hxpos)
    rw [hratio, le_div_comm₀ hS hden]
    conv_lhs => rw [← hroot]
    exact hmono.le_iff_le ha hmax

end Domains.Economics.Labor
