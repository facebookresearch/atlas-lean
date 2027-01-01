/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The logarithmic potential of a measure on the complex plane

The logarithmic potential `Uμ(z) = -∫ log |z - w| dμ(w)` of a measure `μ` on `ℂ`, as an extended
integral. It keeps the namespace of the wanted statements about it, so that they and other
statements can use it from a proved library.

Sources: T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132,
American Mathematical Society (2012), Chapter 2, §2.8; C. Bordenave and D. Chafaï, *Around the
circular law*, Probab. Surv. 9 (2012), 1–89, §4.1.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Probability.LogarithmicPotential

/-- The logarithmic potential `Uμ(z) = -∫ log |z - w| dμ(w)`, as an extended integral.
For `ℓ(w) = log |z - w|`, this is `∫ ℓ⁻ - ∫ ℓ⁺`, with `log 0 = -∞`.
This is defined for every measure `μ`: when both `∫ ℓ⁻` and `∫ ℓ⁺` are infinite,
the value is `-∞` (`⊥`) by the `EReal` subtraction convention `⊤ - ⊤ = ⊥`
(`EReal.sub_top`). See `logarithmicPotential_locallyIntegrable` for probability measures
with finite logarithmic moment. -/
@[expose] public noncomputable def logarithmicPotential (μ : Measure ℂ) (z : ℂ) : EReal :=
  let ℓ : ℂ → EReal := fun w => ENNReal.log (ENNReal.ofReal ‖z - w‖)
  ((∫⁻ w, (-ℓ w).toENNReal ∂μ) : EReal) - ((∫⁻ w, (ℓ w).toENNReal ∂μ) : EReal)

end WantedExt.Probability.LogarithmicPotential
