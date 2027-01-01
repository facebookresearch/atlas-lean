/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BhattacharyyaCoeff
public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Analysis.Real.Sqrt

import MathlibExt.Probability.FiniteStatisticalDistance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Classical Fuchs-van de Graaf inequalities

For probability vectors `p` and `q` on a finite type, let `D = tvDist p q = (1/2) ∑ x, |p x - q x|`
be their total variation distance, which is the trace distance between probability distributions
of Nielsen and Chuang (Chapter 9), and let `B = bhattacharyyaCoeff p q = ∑ x, √(p x * q x)` be
their Bhattacharyya coefficient. Then

`1 - B ≤ D ≤ √(1 - B ^ 2)`.

`B` is the unsquared coefficient: the classical fidelity `F(p, q) = ∑ x, √(p x * q x)` of
Nielsen and Chuang (Chapter 9), sometimes called the root fidelity. Under the squared convention
`F = B ^ 2` the same bounds read `1 - √F ≤ D ≤ √(1 - F)`. The quantum version for density
operators is not proved here.

## Main results

* `one_sub_bhattacharyyaCoeff_le_tvDist`: `1 - B ≤ D`.
* `tvDist_le_sqrt_one_sub_bhattacharyyaCoeff_sq`: `D ≤ √(1 - B ^ 2)`.

## References

* C. A. Fuchs and J. van de Graaf, *Cryptographic distinguishability measures for
  quantum-mechanical states*, IEEE Transactions on Information Theory 45 (1999), no. 4,
  1216-1227.
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press (2000), Chapter 9.
-/

@[expose] public section

namespace MathlibExt.Quantum.ClassicalFuchsVanDeGraaf

open MathlibExt.Probability.MarkovMixing
open MathlibExt.Probability.FiniteStatisticalDistance (sum_min_eq_one_sub_tvDist)

variable {S : Type*} [Fintype S]

/-- **Classical Fuchs-van de Graaf lower bound**: for probability vectors, one minus the
Bhattacharyya coefficient is at most the total variation distance. -/
theorem one_sub_bhattacharyyaCoeff_le_tvDist (p q : S → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    1 - bhattacharyyaCoeff p q ≤ tvDist p q := by
  have h : ∑ x, min (p x) (q x) ≤ bhattacharyyaCoeff p q :=
    Finset.sum_le_sum fun x _ => Real.le_sqrt_of_sq_le <| (sq _).trans_le <|
      mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (hp0 x) (hq0 x)) (hp0 x)
  linarith [sum_min_eq_one_sub_tvDist hp1 hq1]

/-- **Classical Fuchs-van de Graaf upper bound**: for probability vectors, the total
variation distance is at most `√(1 - B ^ 2)`, where `B` is the Bhattacharyya coefficient. -/
theorem tvDist_le_sqrt_one_sub_bhattacharyyaCoeff_sq (p q : S → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    tvDist p q ≤ Real.sqrt (1 - bhattacharyyaCoeff p q ^ 2) := by
  have hmin := sum_min_eq_one_sub_tvDist hp1 hq1
  have hadd : ∑ x, min (p x) (q x) + ∑ x, max (p x) (q x) = 1 + 1 := by
    simp_rw [← Finset.sum_add_distrib, min_add_max, Finset.sum_add_distrib, hp1, hq1]
  have hcs : bhattacharyyaCoeff p q ^ 2 ≤ (∑ x, min (p x) (q x)) * ∑ x, max (p x) (q x) :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => le_min (hp0 x) (hq0 x))
      (fun x _ => le_max_of_le_left (hp0 x)) fun x _ => by
        rw [Real.sq_sqrt (mul_nonneg (hp0 x) (hq0 x)), min_mul_max]
  rw [eq_sub_of_add_eq' hadd, hmin] at hcs
  exact Real.le_sqrt_of_sq_le (by linarith)

end MathlibExt.Quantum.ClassicalFuchsVanDeGraaf

end
