/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.SimpleMedianMendelianRandomization
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the simple median Mendelian randomization estimator

* With no variants the estimator is `0`, by convention.
* The simple median of a constant tuple of odd or even length is that constant.
* On a one-point probability space, with three variants of which two are valid, with ratio
  estimates `β`, and the third has the ratio estimate `N` at sample size `N`, the estimator
  converges in measure to `β`.
* Likewise with four variants of which three are valid, the even case.
-/

namespace DomainsTest.Biology.StatisticalGenetics.SimpleMedianMendelianRandomization

open MeasureTheory Filter
open WantedExt.Biology.StatisticalGenetics.SimpleMedianMendelianRandomizationWanted
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate)

example (bX bY : Fin 0 → ℝ) : simpleMedianMREstimator bX bY = 0 := by
  simp [simpleMedianMREstimator, simpleMedian]

example : simpleMedian (fun _ : Fin 3 => (2 : ℝ)) = 2 := by
  simp [simpleMedian, Nat.odd_iff]

example : simpleMedian (fun _ : Fin 4 => (2 : ℝ)) = 2 := by
  simp [simpleMedian, Nat.odd_iff]

-- A sequence of estimates equal to `β` converges in measure to `β`.
private theorem tendstoInMeasure_const (β : ℝ) :
    TendstoInMeasure (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => β) atTop (fun _ => β) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  simp [not_le.2 hε]

-- Three variants, the third invalid with the diverging ratio estimate `N`.
example (β : ℝ) : TendstoInMeasure (Measure.dirac ())
    (fun (N : ℕ) (_ : Unit) => simpleMedianMREstimator (fun _ : Fin 3 => (1 : ℝ))
      (fun k : Fin 3 => if k = 2 then (N : ℝ) else β)) atTop (fun _ => β) := by
  refine tendstoInMeasure_simpleMedianMREstimator (by norm_num) {0, 1}
    (by rw [Finset.card_pair (by decide)]; norm_num) β (fun _ _ _ => 1)
    (fun N k _ => if k = 2 then (N : ℝ) else β) (fun _ _ => ae_of_all _ fun _ => one_ne_zero)
    fun j hj => ?_
  have hj2 : j ≠ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> decide
  have h : (fun (N : ℕ) (ω : Unit) => ratioEstimate (fun k => (fun _ _ _ => (1 : ℝ)) N k ω)
      (fun k => (fun (N : ℕ) (k : Fin 3) (_ : Unit) => if k = 2 then (N : ℝ) else β) N k ω) j) =
      fun _ _ => β := by
    funext N ω
    simp [ratioEstimate, hj2]
  rw [h]
  exact tendstoInMeasure_const β

-- Four variants, the fourth invalid with the diverging ratio estimate `N`.
example (β : ℝ) : TendstoInMeasure (Measure.dirac ())
    (fun (N : ℕ) (_ : Unit) => simpleMedianMREstimator (fun _ : Fin 4 => (1 : ℝ))
      (fun k : Fin 4 => if k = 3 then (N : ℝ) else β)) atTop (fun _ => β) := by
  refine tendstoInMeasure_simpleMedianMREstimator (by norm_num) {0, 1, 2}
    (by rw [(by decide : ({0, 1, 2} : Finset (Fin 4)).card = 3)]; norm_num) β (fun _ _ _ => 1)
    (fun N k _ => if k = 3 then (N : ℝ) else β) (fun _ _ => ae_of_all _ fun _ => one_ne_zero)
    fun j hj => ?_
  have hj3 : j ≠ 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> decide
  have h : (fun (N : ℕ) (ω : Unit) => ratioEstimate (fun k => (fun _ _ _ => (1 : ℝ)) N k ω)
      (fun k => (fun (N : ℕ) (k : Fin 4) (_ : Unit) => if k = 3 then (N : ℝ) else β) N k ω) j) =
      fun _ _ => β := by
    funext N ω
    simp [ratioEstimate, hj3]
  rw [h]
  exact tendstoInMeasure_const β

end DomainsTest.Biology.StatisticalGenetics.SimpleMedianMendelianRandomization
