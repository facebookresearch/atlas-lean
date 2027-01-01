/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HajekRenyi
import Mathlib.Tactic.Positivity

/-! # Tests for `MathlibExt.Probability.HajekRenyi` -/

namespace MathlibExtTest.HajekRenyi

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.HajekRenyi

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

-- Test section: the weights `c k = 1 / (k + 1)` of the strong law of large numbers satisfy the
-- hypotheses, and the inequality bounds the probability that some sample mean `S k / (k + 1)`,
-- `m ≤ k ≤ n`, reaches `ε`.
example (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hL2 : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) {m n : ℕ} (hmn : m ≤ n) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k ∈ Icc m n, ε ≤ 1 / ((k : ℝ) + 1) * |∑ i ∈ range (k + 1), X i ω|} ≤
      ((1 / ((m : ℝ) + 1)) ^ 2 * ∑ i ∈ range (m + 1), ∫ ω, X i ω ^ 2 ∂P +
        ∑ i ∈ Ioc m n, (1 / ((i : ℝ) + 1)) ^ 2 * ∫ ω, X i ω ^ 2 ∂P) / ε ^ 2 := by
  refine hajek_renyi_inequality hX hind hL2 hmean (c := fun k => 1 / ((k : ℝ) + 1)) hmn
    (fun k _ => ?_) (by positivity) hε
  push_cast
  gcongr
  linarith

-- Test section: Kolmogorov's maximal inequality for arbitrary laws, as the case `c ≡ 1`, `m = 0`.
example (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hL2 : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k ∈ Icc 0 n, ε ≤ |∑ i ∈ range (k + 1), X i ω|} ≤
      (∑ i ∈ range (n + 1), ∫ ω, X i ω ^ 2 ∂P) / ε ^ 2 :=
  kolmogorov_maximal_of_memLp hX hind hL2 hmean n hε

-- Test section: with `m = n` the event is a single partial sum, and the bound is Chebyshev's.
example (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hL2 : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k ∈ Icc n n, ε ≤ 1 * |∑ i ∈ range (k + 1), X i ω|} ≤
      ((1 : ℝ) ^ 2 * ∑ i ∈ range (n + 1), ∫ ω, X i ω ^ 2 ∂P +
        ∑ i ∈ Ioc n n, (1 : ℝ) ^ 2 * ∫ ω, X i ω ^ 2 ∂P) / ε ^ 2 :=
  hajek_renyi_inequality hX hind hL2 hmean (c := fun _ => 1) le_rfl (fun _ _ => le_rfl)
    zero_le_one hε

end MathlibExtTest.HajekRenyi
