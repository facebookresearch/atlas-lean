/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Particles.StandardModel.OneLoopBetaCoefficient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# One-loop QCD coupling from a reference measurement

A fixed number of active flavors determines the evolution between two momentum scales.

## i. Overview

The reciprocal coupling changes linearly with the logarithm of the squared momentum.
In the normalization of the reference below, the coefficient of this logarithm is
`β₀ / (4π)`. The partial evaluation rule keeps only the positive branch.

## ii. Key results

* `oneLoopReferenceStep` returns the target coupling when its denominator is positive.

## iii. Table of contents

* A. Evolution from a reference scale

## iv. References

* [A. Deur, S. J. Brodsky and G. F. de Téramond, *The QCD Running Coupling*
  (arXiv:1604.08082v5, §3.2, (3.6)–(3.7), p. 18, and (3.13)–(3.17), p. 20)][deur2023qcdRunningV5]
-/

@[expose] public section

namespace PhyslibExt.Particles.StandardModel

/-! ## A. Evolution from a reference scale -/

/-- **One-loop evolution from a reference measurement.** Fix a flavor count `nf` from 0 to 16.
Let `Q₀` and `Q` be positive momenta in the same units and `a₀` the positive strong coupling
at `Q₀²`. With `b = (33 - 2 nf) / (12π)`, set `d = 1 + b a₀ ln(Q² / Q₀²)`.
The coupling at `Q²` is returned as `some (a₀ / d)` for `d > 0`. At `d = 0` and for `d < 0`
the rule returns `none`. This restriction to the positive branch uses exact real arithmetic.

Source: [A. Deur, S. J. Brodsky and G. F. de Téramond, *The QCD Running Coupling*
(arXiv:1604.08082v5, §3.2, (3.6)–(3.7), p. 18, and (3.13)–(3.17), p. 20)][deur2023qcdRunningV5].
The formula follows by solving (3.15) for the target coupling. The branch test is imposed here. -/
noncomputable def oneLoopReferenceStep (nf : Fin 17) (Q₀ a₀ Q : {x : ℝ // 0 < x}) : Option ℝ :=
  let b := (WantedExt.Physics.one_loop_beta_coefficient_three_colors nf.val).val
  let d := 1 + b * a₀.val * Real.log (Q.val ^ 2 / Q₀.val ^ 2)
  if 0 < d then some (a₀.val / d) else none

end PhyslibExt.Particles.StandardModel
