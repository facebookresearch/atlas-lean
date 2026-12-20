/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Optimal label scores under mixture sampling

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §2.3.3, Theorem 2.34, pp. 29–30.
Vadhan samples oracle values and uses an enlarged proposal space for DNF counting. Karp, Luby and
Madras, "Monte Carlo approximation algorithms for enumeration problems", J. Algorithms 10 (1989),
§5, p. 435 (not read; unverified), give the calibration condition, the unbiasedness it gives and the
score with conditional mean $1/|\mathrm{cov}(s)|$. The risk identity and its equality case are the
squared-error Rao–Blackwell decomposition (not read; unverified), with conditioning on the sampled
point.
-/

@[expose] public section
namespace MathlibExt.Probability.MixtureProposalScoreProjection
open Finset
variable {J X : Type*} [Fintype J] [Fintype X]

/-- **Marginal proposal mass.** A finite joint choice of label and point has cell masses
$q_{jx}$. Sum the cell masses over the labels to obtain the mixture mass at a point. This is
`MathlibExt.Probability.Process.EventJumpHold.totalRate`, a sum over a finite first index.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §2.3.3, Theorem 2.34, pp. 29–30.
The source samples an enlarged set for DNF counting. This finite proposal table generalizes that
setting. -/
noncomputable abbrev marginal (q : J → X → ℝ) (x : X) : ℝ :=
  MathlibExt.Probability.Process.EventJumpHold.totalRate q x

/-- **Balanced importance score.** Divide the contribution of a point to the desired total
by the mixture probability of seeing it. At a point of zero mixture mass it is $0$, by the
convention $x/0=0$.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §2.3.3, Theorem 2.34, pp. 29–30.
Vadhan's uniform oracle estimator has constant weights. Karp, Luby and Madras, "Monte Carlo
approximation algorithms for enumeration problems", J. Algorithms 10 (1989), §5, p. 435
(not read; unverified), use the score with conditional mean $1/|\mathrm{cov}(s)|$, the case of
this definition for uniform sampling on the enlarged space of size $M$ and the target indicator
divided by $M$. -/
noncomputable def balanced (q : J → X → ℝ) (f : X → ℝ) (x : X) := f x / marginal q x

/-- **Exact excess risk of label-dependent weights.** For nonnegative finite joint proposal
masses summing to one, suppose a score has the correct weighted contribution at every point.
The score and the balanced rule are unbiased for the same total. Their mean squared errors
differ by the weighted squared discrepancy of the two scores. So the risk of such a score is at
least that of the balanced rule, with equality exactly when the score equals the balanced rule on
every cell of positive mass. Its second moment minus the squared total equals its risk. No
assumption that every individual proposal covers the whole target is needed.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §2.3.3, Theorem 2.34, pp. 29–30.
The source counts via an enlarged proposal space. The calibration condition and the unbiasedness it
gives are those of Karp, Luby and Madras, "Monte Carlo approximation algorithms for enumeration
problems", J. Algorithms 10 (1989), §5, p. 435 (not read; unverified). The risk identity and its
equality case are the squared-error Rao–Blackwell decomposition (not read; unverified), with
conditioning on the sampled point. -/
theorem project (q : J → X → ℝ) (nn : ∀ j x, 0 ≤ q j x) (unit : ∑ j, ∑ x, q j x = 1)
    (f : X → ℝ) (z : J → X → ℝ) (cal : ∀ x, (∑ j, q j x * z j x) = f x) :
    let b := balanced q f; let m := ∑ x, f x
    let risk := fun v : J → X → ℝ ↦ ∑ j, ∑ x, q j x*(v j x-m)^2
    (∑ j, ∑ x, q j x*z j x) = m ∧ (∑ j, ∑ x, q j x*b x) = m ∧
      risk z = risk (fun _ ↦ b) + ∑ j, ∑ x, q j x*(z j x-b x)^2 ∧
      (risk z = risk (fun _ ↦ b) ↔ ∀ j x, 0 < q j x → z j x=b x) ∧
      (∑ j, ∑ x, q j x*(z j x)^2) - m^2 = risk z := by
  intro b m risk
  have bc x : (∑ j, q j x*b x) = f x := by
    rw [← sum_mul]; change marginal q x * (f x / marginal q x) = f x
    by_cases e : marginal q x=0
    · have all := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ nn j x)).mp e
      have zf := cal x; simp only [fun j ↦ all j (mem_univ j),zero_mul,sum_const_zero] at zf
      simp [e,← zf]
    · field_simp
  have mean : (∑ j, ∑ x,q j x*z j x) = m := by rw [sum_comm]; simp_rw [cal]; rfl
  have orth x : ∑ j, q j x*(z j x-b x) = 0 := by simp_rw [mul_sub,sum_sub_distrib,cal,bc,sub_self]
  let loss := fun j x ↦ q j x*(z j x-b x)^2
  have decomp : risk z = risk (fun _ ↦ b) + ∑ j, ∑ x, loss j x := by
    have ex j x : q j x*(z j x-m)^2 = q j x*(b x-m)^2 + loss j x +
        (q j x*(z j x-b x))*(2*(b x-m)) := by dsimp [loss]; ring
    dsimp only [risk]; simp_rw [ex,sum_add_distrib]; suffices o :
        (∑ j, ∑ x, q j x*(z j x-b x)*(2*(b x-m))) = 0 by rw [o,add_zero]
    rw [sum_comm]; simp_rw [← sum_mul,orth,zero_mul,sum_const_zero]
  refine ⟨mean,by rw [sum_comm]; simp_rw [bc]; rfl,decomp,?_,?_⟩
  · have pos j x : 0 ≤ loss j x := mul_nonneg (nn j x) (sq_nonneg _)
    rw [decomp,add_eq_left,sum_eq_zero_iff_of_nonneg (fun j _ ↦ sum_nonneg fun x _ ↦ pos j x)]
    simp only [mem_univ,true_implies]; constructor
    · intro h j x hx
      have e := (sum_eq_zero_iff_of_nonneg (fun x _ ↦ pos j x)).mp (h j) x (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hx.ne'))
    · intro h j; apply sum_eq_zero; intro x _; dsimp [loss]; by_cases e : q j x=0
      · simp [e]
      · rw [h j x ((nn j x).lt_of_ne (Ne.symm e))]; ring
  · have ex j x : q j x*(z j x-m)^2 = q j x*(z j x)^2 - 2*m*(q j x*z j x) + m^2*q j x := by ring
    dsimp only [risk]; simp_rw [ex,sum_add_distrib,sum_sub_distrib,← mul_sum]; rw [mean,unit]; ring

end MathlibExt.Probability.MixtureProposalScoreProjection
