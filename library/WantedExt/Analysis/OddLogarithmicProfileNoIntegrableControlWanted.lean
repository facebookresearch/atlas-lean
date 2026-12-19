/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace WantedExt.Analysis.OddLogarithmicProfileNoIntegrableControlWanted

open MeasureTheory

-- Odd logarithmic profile, private helper.
private noncomputable def oddLogarithmicProfile : ℝ → ℝ :=
  fun x => if x = 0 then 0 else -x / (|x| * Real.log |x|)

/-- **Failure of integrable control for an odd logarithmic profile.** On $I = (-1/2, 1/2)$, let
$u(0) = 0$ and, for $x \ne 0$, let $u(x) = -x/(|x|\log|x|)$. There is no nonnegative measurable $g
\in L^1(I)$ for which a null set $N \subset I$ can be removed so that $|u(x) - u(y)| \le |x -
y|\,[g(x) + g(y)]$ for all $x, y \in I \setminus N$ with $x \ne y$.

Source: Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §5.4, Example 5.42, formula on p. 146 and reflection argument on p. 147 (https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=149). -/
theorem_wanted no_integrable_control_odd_logarithmic_profile :
    ¬ ∃ (g : ℝ → ℝ) (N : Set ℝ),
      (∀ x ∈ Set.Ioo (-1/2 : ℝ) (1/2), 0 ≤ g x) ∧
      Measurable g ∧
      MemLp g 1 (volume.restrict (Set.Ioo (-1/2 : ℝ) (1/2))) ∧
      N ⊆ Set.Ioo (-1/2 : ℝ) (1/2) ∧
      volume N = 0 ∧
      ∀ x ∈ Set.Ioo (-1/2 : ℝ) (1/2) \ N,
        ∀ y ∈ Set.Ioo (-1/2 : ℝ) (1/2) \ N,
          x ≠ y → |oddLogarithmicProfile x - oddLogarithmicProfile y| ≤ |x - y| * (g x + g y)

end WantedExt.Analysis.OddLogarithmicProfileNoIntegrableControlWanted
