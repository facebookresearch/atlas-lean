/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace WantedExt.Analysis.WaveOperatorCharacteristicCoordinatesWanted

open MathlibExt.Probability.FokkerPlanck (pderiv)

/-- **Wave operator in characteristic coordinates.** Fix a speed $c > 0$ and let $u$ be a real twice
continuously differentiable function on an open set $S$ in the $(x, t)$ plane. Write $\xi = x + c t$
and $\eta = x - c t$, and let $W(\xi, \eta) = u((\xi + \eta)/2, (\xi - \eta)/(2c))$ on the image of
$S$. Then at every point $(x, t)$ in $S$, $u_{tt}(x, t) - c^2 u_{xx}(x, t) = -4 c^2 W_{\xi\eta}(x +
c t, x - c t)$, where subscripts denote partial derivatives.

Sources: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.4.1, Proposition 2.4.1, (2.4.1)–(2.4.2), p. 53, and the transformed equation (2.4.3), p. 54, https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=63. -/
theorem_wanted wave_operator_characteristic_coordinates
  (c : ℝ) (hc : 0 < c)
  (S : Set (Fin 2 → ℝ)) (hS : IsOpen S)
  (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiffOn ℝ 2 u S)
  (p : Fin 2 → ℝ) (hp : p ∈ S) :
  let W : (Fin 2 → ℝ) → ℝ := fun q => u ![ (q 0 + q 1) / 2, (q 0 - q 1) / (2 * c) ];
  pderiv 1 (fun y => pderiv 1 u y) p - c ^ 2 * pderiv 0 (fun y => pderiv 0 u y) p
    = -4 * c ^ 2 * pderiv 1 (fun y => pderiv 0 W y) ![p 0 + c * p 1, p 0 - c * p 1]

end WantedExt.Analysis.WaveOperatorCharacteristicCoordinatesWanted
