/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShell
import MathlibExt.Probability.ThinShellBoundsKlartagLehec2025VarianceBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The Klartag–Lehec polylogarithmic thin-shell bound

The uniform variance bound gives a finite majorant independent of the dimension.
The fourth power of the logarithm eventually exceeds that majorant.
-/

open Filter
open scoped ENNReal

namespace MathlibExt.Probability.ThinShell

/-- For every real function `g` on dimensions with `g n → +∞`, there is a threshold
`N ≥ 3` such that the thin-shell width in every dimension `n ≥ N` is at most
`ENNReal.ofReal (g n)`. No monotonicity of `g` is required. -/
public theorem thinShellWidth_le_of_tendsto_atTop {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → thinShellWidth n ≤ ENNReal.ofReal (g n) := by
  obtain ⟨_, _, hC⟩ := klartagLehec2025_variance_bound
  have hfin := thinShellVarianceConstant_lt_top_of_bound hC
  let L := ENNReal.rpow thinShellVarianceConstant (1 / 2)
  have hL : L ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin.ne
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.eventually (eventually_ge_atTop L.toReal))
  refine ⟨max N 3, le_max_right _ _, fun n hn => ?_⟩
  calc
    thinShellWidth n ≤ L := thinShellWidth_le_sqrt_constant (by omega)
    _ = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hL).symm
    _ ≤ ENNReal.ofReal (g n) := ENNReal.ofReal_le_ofReal (hN n (by omega))

/-- **Klartag–Lehec polylogarithmic thin-shell bound.** There are a real $C > 0$ and a natural
number $N \ge 3$ such that for every natural number $n \ge N$ the thin-shell width
$\sigma_n \in [0, \infty]$ of dimension $n$ satisfies $\sigma_n \le C (\log n)^4$.

Source: Klartag and Lehec, GAFA 32 (2022), 1134--1159; catalogue `constants/20a.md`. -/
public theorem klartagLehec2022_width_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      thinShellWidth n ≤ ENNReal.ofReal (C * Real.rpow (Real.log n) 4) := by
  refine ⟨1, one_pos, ?_⟩
  simp only [one_mul]
  apply thinShellWidth_le_of_tendsto_atTop
  exact (tendsto_rpow_atTop (y := 4) (by norm_num)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

end MathlibExt.Probability.ThinShell
