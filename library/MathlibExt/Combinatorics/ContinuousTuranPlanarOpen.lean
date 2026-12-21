/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
public import Mathlib.Analysis.Asymptotics.Theta
import MathlibExt.Combinatorics.ContinuousTuranOpxRationalPointsIsTheta
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Quadratic growth for open planar patterns

The lower bound comes from the rational points of the pattern, which the pattern contains, and
`opx_rational_points_isTheta`. The upper bound is the area of the containing square. See [Geneson, Theorem 4.5, p. 17](https://math.colgate.edu/~integers/y1/y1.pdf#page=17).
-/

namespace MetaMathlibExt

open Set MeasureTheory

/-- **Open patterns have quadratic continuous Turán number.** For every nonempty open set
$P \subseteq \mathbb{R}^2$, $\operatorname{opx}(n, P) = \Theta(n^2)$ as the real number $n$ tends
to infinity.

The paper does not assume that $P$ is nonempty. The assumption is needed, since
$\operatorname{opx}(n, \emptyset) = 0$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Theorem 4.5
(`integers-2024-A1-thm-4-5`). -/
public theorem opx_open_isTheta {P : Set (ℝ × ℝ)} (hP : IsOpen P) (hne : P.Nonempty) :
    (fun n : ℝ => opx n P) =Θ[Filter.atTop] (fun n : ℝ => n ^ 2) := by
  refine ⟨Asymptotics.IsBigO.of_bound 1 ?_, ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with n hn
    simp only [Real.norm_of_nonneg (opx_nonneg ..), Real.norm_of_nonneg (sq_nonneg n), one_mul]
    apply (opx_le_iff (sq_nonneg _)).2
    intro S _ hs _
    calc
      volume.real S ≤ volume.real (Icc 0 n ×ˢ Icc 0 n) :=
        measureReal_mono hs (isCompact_Icc.prod isCompact_Icc).measure_ne_top
      _ = n ^ 2 := by
        rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
        simp [Real.volume_Icc, hn, pow_two]
  · refine (opx_rational_points_isTheta hP hne).2.trans
      (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_))
    rw [Real.norm_of_nonneg (opx_nonneg ..), Real.norm_of_nonneg (opx_nonneg ..), one_mul]
    exact opx_mono_of_containsPattern n
      ⟨id, id, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ hp => hp.1⟩

end MetaMathlibExt
