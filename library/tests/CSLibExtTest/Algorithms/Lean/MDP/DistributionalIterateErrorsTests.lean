/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.DistributionalIterateErrors
import Mathlib.Tactic.NormNum

/-!
# Tests for the exact errors of distributional dynamic programming

* Zero steps from the point mass at $0$ leave the point mass at $0$.
* With fair coin rewards and discount $1/2$, one step is at Wasserstein distance $1/2$ from the
  law of the return, three steps are at Kolmogorov distance $1/8$, and every number of steps gives
  a law at total variation distance $2$.
* With discount $0$ one step already gives the law of the return in the Wasserstein distance.

Every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.DistributionalErrors

open MeasureTheory ProbabilityTheory unitInterval
open Cslib.Algorithms.Lean.MarkovDecision.DistributionalErrors

-- the fair coin
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Zero steps of distributional dynamic programming give the point mass at $0$. -/
example (p : I) (γ : ℝ) : truncatedLaw p γ 0 = Measure.dirac 0 :=
  ((distBellman_iterate (p := p) (γ := γ)).1 0).symm

/-- With fair coin rewards and discount $1/2$, one step is at Wasserstein distance $1/2$ from the
law of the return. -/
example : MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.wasserstein 1
    ⟨truncatedLaw half (1 / 2) 1, inferInstance⟩ ⟨returnLaw half (1 / 2), inferInstance⟩ =
      ENNReal.ofReal (1 / 2) := by
  rw [wasserstein_eq (by norm_num) (by norm_num)]
  congr 1
  simp only [half]
  norm_num

/-- With fair coin rewards and discount $1/2$, three steps are at Kolmogorov distance $1/8$ from
the law of the return. -/
example : kolmogorovDistance ⟨truncatedLaw half (1 / 2) 3, inferInstance⟩
    ⟨returnLaw half (1 / 2), inferInstance⟩ = ENNReal.ofReal (1 / 8) := by
  rw [kolmogorovDistance_eq (by simp only [half]; norm_num) (by norm_num) (by norm_num)]
  congr 1
  simp only [half]
  norm_num

/-- With fair coin rewards and discount $1/2$, the law after any number of steps is at total
variation distance $2$ from the law of the return. -/
example (n : ℕ) : tvDist (truncatedLaw half (1 / 2) n) (returnLaw half (1 / 2)) = 2 :=
  (mutuallySingular (by simp only [half]; norm_num) (by simp only [half]; norm_num)
    (by norm_num) (by norm_num) n).2

/-- With discount $0$, one step gives the law of the return in the Wasserstein distance. -/
example (p : I) : MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.wasserstein 1
    ⟨truncatedLaw p 0 1, inferInstance⟩ ⟨returnLaw p 0, inferInstance⟩ = 0 := by
  rw [wasserstein_eq le_rfl (by norm_num)]
  simp

end CSLibExtTest.Algorithms.Lean.MDP.DistributionalErrors
