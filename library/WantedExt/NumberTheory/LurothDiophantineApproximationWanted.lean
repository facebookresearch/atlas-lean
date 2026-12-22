/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import MathlibExt.NumberTheory.LurothDiophantineApproximation
public import MathlibExt.NumberTheory.LurothDiophantineApproximationRpowLimsup
public import MathlibExt.NumberTheory.MetricDiophantineApproximation
public import WantedExt.NumberTheory.LurothConsecutiveDigitsWanted

/-!
# Classical and Lüroth Diophantine approximation targets
-/

namespace MetaMathlibExt

open Filter MeasureTheory
open scoped ENNReal

@[expose] public section

/-! ### Classical well approximable numbers -/

/-- **Upper order at infinity of $q^{-\tau}$.** For every real $\tau$, the upper order at infinity
of $q \mapsto (q^{\tau})^{-1}$ is $\max(0, \tau)$; in particular it is $\tau$ when $\tau \ge 0$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, remark after Theorem 7. -/
public theorem upperOrderAtInfinity_rpow_inv (τ : ℝ) :
    upperOrderAtInfinity (fun q => ((q : ℝ) ^ τ)⁻¹) = ENNReal.ofReal τ := by
  rw [upperOrderAtInfinity, limsup_congr (orderRatio_rpow_inv τ), limsup_const]

/-! ### Lüroth expansions -/

/-! The Lüroth map `T(x) = ⌊1/x⌋ ((⌊1/x⌋ + 1) x - 1)` and the digits
`d_{n+1}(x) = ⌊1/T^n(x)⌋ + 1` of the paper are the existing `lurothMap` and `lurothDigitSeq`
of `MathlibExt/NumberTheory/LurothConvergent.lean` (digits indexed from `0`):
there `lurothMap x = d₁(x) (d₁(x) - 1) x - (d₁(x) - 1)` with `d₁(x) = ⌊1/x⌋ + 1`, which is the
same map on `(0, 1]`. -/

/-- **The Lüroth digits of 1.** Every Lüroth digit of $1$ equals $2$, that is,
$1 = [2, 2, 2, \dots]$ in Lüroth notation.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Section 2. -/
public theorem lurothDigitSeq_one (n : ℕ) : lurothDigitSeq 1 n = 2 := by
  rw [lurothDigitSeq, Function.iterate_fixed lurothMap_one, lurothDigit_one]

/-- **The Lüroth orbit of $27/71$ has period two.** The Lüroth map $T$ sends $27/71$ to $20/71$
and sends $20/71$ to $27/71$; in particular $T(T(27/71)) = 27/71$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Section 2 (example). -/
public theorem lurothMap_lurothMap_27_71 :
    lurothMap (27 / 71) = 20 / 71 ∧ lurothMap (20 / 71) = 27 / 71 := by
  have h1 : lurothDigit ((27 : ℝ) / 71) = 3 := by
    have : ⌊(1 : ℝ) / (27 / 71)⌋₊ = 2 := by
      rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    rw [lurothDigit, this]
  have h2 : lurothDigit ((20 : ℝ) / 71) = 4 := by
    have : ⌊(1 : ℝ) / (20 / 71)⌋₊ = 3 := by
      rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    rw [lurothDigit, this]
  constructor
  · rw [lurothMap, h1]; norm_num
  · rw [lurothMap, h2]; norm_num

/-- **Lüroth denominators of the constant digit sequence 2.** If $d_j = 2$ for every $j \ge 0$,
then the Lüroth denominators are $Q_n = 2^{n+1}$ for every $n \ge 0$ (digits numbered from $0$;
this is the paper's $Q_{n+1} = 2^{n+1}$).

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, equation (8). -/
public theorem lurothDenominator_two (n : ℕ) :
    lurothDenominator (fun _ => 2) n = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lurothDenominator_succ, ih]; ring

/-- **A Lüroth triple from the expansion of $1$.** Let $S$ be the set of triples
$(P_n(y)/Q_n(y), Q_n(y), d_n(y))$ for $y \in (0, 1]$ and $n \ge 0$, where $P_n(y)/Q_n(y)$ is the
$n$-th Lüroth convergent of $y$, $Q_n(y)$ its Lüroth denominator and $d_n(y)$ its $n$-th Lüroth
digit (indexed from $0$). Then $(1/2, 2, 2) \in S$: it is the triple of the first convergent of
$1 = [2, 2, 2, \ldots]$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, equation (16). -/
public theorem half_two_two_mem_lurothTripleSet : ((1 / 2 : ℚ), 2, 2) ∈ lurothTripleSet := by
  refine ⟨1, ⟨one_pos, le_rfl⟩, 0, ?_⟩
  simp [lurothConvergent, lurothDenominator, lurothDigitSeq_one]

/-- **Cao–Wu–Zhang theorem.** For $x \in (0, 1]$ let $P_n(x)/Q_n(x)$ be the $n$-th Lüroth
convergent of $x$, with Lüroth denominator $Q_n(x)$. For a real number $\tau \ge 1$ let $L(\tau)$
be the set of $x \in (0, 1]$ such that $|x - P_n(x)/Q_n(x)| < Q_n(x)^{-\tau}/Q_n(x)$ for
infinitely many $n$, that is, the set of Lüroth $\psi$-well approximable numbers for
$\psi(q) = q^{-\tau}$. Then the Hausdorff dimension of $L(\tau)$ is $1/(1 + \tau)$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Theorem 5 (Cao, Wu, and
Zhang). -/
public theorem_wanted dimH_lurothWellApproximableSet_rpow_of_one_le (τ : ℝ) (hτ : 1 ≤ τ) :
    dimH (lurothWellApproximableSet (fun q => ((q : ℝ) ^ τ)⁻¹)) =
      ENNReal.ofReal (1 / (1 + τ))

end

end MetaMathlibExt
