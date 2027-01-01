/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BinaryRelativeEntropy
public import MathlibExt.InformationTheory.BinaryTestKLConverse
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# A fundamental binary relative-entropy inequality

For success probabilities $p \in [0,1]$ and $q \in (0,1]$, binary relative entropy in nats obeys

$$p\log(1/q) \le \operatorname{kl}(p,q) + \log 2.$$

Combining this scalar inequality with data processing for the indicator of a measurable event $A$
gives the form used in information-theoretic lower bounds:

$$P(A)\log(1/Q(A)) \le D(P\|Q) + \log 2.$$

When $P(A)>0$, exponentiating gives a lower bound on $Q(A)$. Kullback–Leibler divergence takes
values in $[0,\infty]$ here; when it is infinite, the exponential lower bound is read as zero.

## Main results

* The scalar binary relative-entropy inequality.
* Its event form for probability measures.

## References

* A. Garivier, P. Ménard and G. Stoltz, *Explore First, Exploit Next: The True Shape of Regret in
  Bandit Problems*, Mathematics of Operations Research, 2019 (not read; unverified), as background.
-/

@[expose] public section

namespace MathlibExt.InformationTheory

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal unitInterval

/-- **Fundamental lower bound for binary relative entropy.** Let $p \in [0,1]$ and
$q \in (0,1]$. The binary relative entropy in nats, with values in $[0,\infty]$, satisfies

$$p\log(1/q) \le \operatorname{kl}(p,q) + \log 2.$$

Equivalently, $\operatorname{kl}(p,q) \ge p\log(1/q)-\log 2$. The statement includes $q=1$; if
$q$ is an endpoint at which the divergence is infinite, the inequality is understood in the
extended nonnegative reals.

Source: derived here. Background: A. Garivier, P. Ménard and G. Stoltz, *Explore First, Exploit
Next: The True Shape of Regret in Bandit Problems*, Mathematics of Operations Research, 2019
(not read; unverified). -/
theorem ofReal_mul_log_inv_le_binaryRelativeEntropy_add_log_two (p q : unitInterval)
    (hq : q ≠ 0) :
    ENNReal.ofReal ((p : ℝ) * log (1 / (q : ℝ))) ≤
      binaryRelativeEntropy p q + ENNReal.ofReal (log 2) := by
  rcases eq_or_ne q 1 with rfl | hq1
  · simp
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne p 1 with rfl | hp1
  · rw [binaryRelativeEntropy_eq_ofReal _ _ (fun h ↦ (hq h).elim) (fun h ↦ (hq1 h).elim)]
    simp
  have hp0' : 0 < (p : ℝ) := unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 hp0)
  have hp1' : (p : ℝ) < 1 := unitInterval.coe_lt_one.2 (unitInterval.lt_one_iff_ne_one.2 hp1)
  have hq0' : 0 < (q : ℝ) := unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 hq)
  have hq1' : (q : ℝ) < 1 := unitInterval.coe_lt_one.2 (unitInterval.lt_one_iff_ne_one.2 hq1)
  rw [binaryRelativeEntropy_eq_ofReal _ _ (fun h ↦ (hq h).elim) (fun h ↦ (hq1 h).elim)]
  have hdecomp :
      (p : ℝ) * log ((p : ℝ) / (q : ℝ)) +
          (1 - (p : ℝ)) * log ((1 - (p : ℝ)) / (1 - (q : ℝ))) =
        (p : ℝ) * log (1 / (q : ℝ)) +
          (1 - (p : ℝ)) * log (1 / (1 - (q : ℝ))) - binEntropy (p : ℝ) := by
    rw [log_div hp0'.ne' hq0'.ne', log_div (sub_pos.2 hp1').ne' (sub_pos.2 hq1').ne',
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def,
      one_div, one_div, log_inv, log_inv]
    ring
  have htail : 0 ≤ (1 - (p : ℝ)) * log (1 / (1 - (q : ℝ))) := by
    refine mul_nonneg (sub_nonneg.2 p.2.2) (log_nonneg ?_)
    exact (one_le_div (sub_pos.2 hq1')).2 (by linarith [q.2.1])
  apply (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  rw [hdecomp]
  nlinarith [binEntropy_le_log_two (p := (p : ℝ))]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Fundamental event inequality from relative entropy.** Let $P$ and $Q$ be probability measures
on a measurable space, and let $A$ be measurable with $Q(A)>0$. Then

$$P(A)\log(1/Q(A)) \le D(P\|Q)+\log 2.$$

If $P(A)>0$, this implies
$Q(A) \ge \exp(-(D(P\|Q)+\log 2)/P(A))$. The divergence takes values in $[0,\infty]$. If it is
infinite, the exponential on the right is defined here to be zero; if $P(A)=0$, only the first
inequality is asserted. The endpoint $Q(A)=1$ is included.

Source: derived here. The binary-test data-processing step is an instance of Y. Polyanskiy and
Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §14.3,
Theorem 14.8, p. 282 (not read; unverified). Background: A. Garivier, P. Ménard and G. Stoltz,
*Explore First, Exploit Next: The True Shape of Regret in Bandit Problems*, Mathematics of
Operations Research, 2019 (not read; unverified). -/
theorem measureReal_mul_log_inv_le_klDiv_add_log_two (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A)
    (hQA : 0 < Q.real A) :
    ENNReal.ofReal (P.real A * log (1 / Q.real A)) ≤
        _root_.InformationTheory.klDiv P Q + ENNReal.ofReal (log 2) ∧
      (0 < P.real A →
        (if _root_.InformationTheory.klDiv P Q = ∞ then 0
          else exp (-(((_root_.InformationTheory.klDiv P Q).toReal + log 2) / P.real A))) ≤
            Q.real A) := by
  classical
  let g : Ω → Bool := fun ω ↦ decide (ω ∈ A)
  have hpre : g ⁻¹' {true} = A := by ext ω; simp [g]
  have hpre' : g ⁻¹' {false} = Aᶜ := by ext ω; simp [g]
  have hg : Measurable g := measurable_to_countable' fun b ↦ by
    cases b
    · rw [hpre']; exact hA.compl
    · rw [hpre]; exact hA
  let p : unitInterval := ⟨P.real A, measureReal_nonneg, measureReal_le_one⟩
  let q : unitInterval := ⟨Q.real A, measureReal_nonneg, measureReal_le_one⟩
  have hq : q ≠ 0 := by
    intro h
    have hqval : (q : ℝ) = 0 := congrArg Subtype.val h
    have : Q.real A = 0 := by simpa only [q] using hqval
    exact (ne_of_gt hQA) this
  have hdp : binaryRelativeEntropy p q ≤ _root_.InformationTheory.klDiv P Q := by
    have h := (_root_.InformationTheory.weak_converse_binary_test P Q
      (Kernel.deterministic g hg)).1
    have hP : (P.map g).real {true} = P.real A := by
      rw [map_measureReal_apply hg (measurableSet_singleton _), hpre]
    have hQ : (Q.map g).real {true} = Q.real A := by
      rw [map_measureReal_apply hg (measurableSet_singleton _), hpre]
    simpa only [Measure.deterministic_comp_eq_map hg, hP, hQ, p, q] using h
  have hs := ofReal_mul_log_inv_le_binaryRelativeEntropy_add_log_two p q hq
  have hfund : ENNReal.ofReal (P.real A * log (1 / Q.real A)) ≤
      _root_.InformationTheory.klDiv P Q + ENNReal.ofReal (log 2) := by
    simpa only [p, q] using hs.trans (add_le_add hdp le_rfl)
  refine ⟨hfund, fun hPA ↦ ?_⟩
  split_ifs with htop
  · exact measureReal_nonneg
  · have hsumtop : _root_.InformationTheory.klDiv P Q + ENNReal.ofReal (log 2) ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨htop, ENNReal.ofReal_ne_top⟩
    have hloginv : 0 ≤ log (1 / Q.real A) :=
      log_nonneg ((one_le_div hQA).2 measureReal_le_one)
    have hleft : 0 ≤ P.real A * log (1 / Q.real A) :=
      mul_nonneg measureReal_nonneg hloginv
    have hreal := ENNReal.toReal_mono hsumtop hfund
    rw [ENNReal.toReal_ofReal hleft, ENNReal.toReal_add htop ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (log_pos one_lt_two).le] at hreal
    have hdiv : log (1 / Q.real A) ≤
        ((_root_.InformationTheory.klDiv P Q).toReal + log 2) / P.real A :=
      (le_div_iff₀ hPA).2 (by simpa only [mul_comm] using hreal)
    have hexp := exp_le_exp.mpr (neg_le_neg hdiv)
    rwa [one_div, log_inv, neg_neg, exp_log hQA] at hexp

end MathlibExt.InformationTheory
