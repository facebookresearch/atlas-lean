/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.NNReal.Basic

/-!
# Clark routing through a linear reservoir

## i. Overview

After translation by the catchment's time–area curve, route the mean inflow for one
interval through a linear reservoir. The end value starts the next step. The interval
mean supplies the raw hydrograph ordinate.

## ii. Key results

* `EarthScience.clarkAttenuationStep` returns the two outflows in that order.

## iii. Table of contents

* A. One attenuation step

## iv. References

* [US Army Corps of Engineers, *HEC-HMS Technical Reference Manual*
  (Clark Unit Hydrograph Model, equations (2)–(6))][hecHmsClark].
-/

@[expose] public section

open scoped NNReal

namespace EarthScience

/-! ## A. One attenuation step -/

/-- **Clark attenuation step.** In a linear reservoir with storage $S=RO$, let `dt` be a
positive time step, `R` the nonnegative storage coefficient in the same time unit, `I` the
nonnegative mean inflow and `O₀` the initial outflow. All flows use the same units.

With $C_A=\Delta t/(R+\Delta t/2)$, the returned pair is the end outflow
$O_1=C_A I+(1-C_A)O_0$ and the mean $(O_0+O_1)/2$. Both are signed. For a unit response
start with zero outflow, pass each end outflow to the next step and use the means before
any truncation or volume adjustment.

Source: [US Army Corps of Engineers, *HEC-HMS Technical Reference Manual*
(Clark Unit Hydrograph Model, Basic Concepts and Equations, (2)–(6) and the paragraph
after (6))][hecHmsClark]. -/
noncomputable def clarkAttenuationStep (dt : {t : ℝ // 0 < t}) (R I : ℝ≥0) (O₀ : ℝ) :
    ℝ × ℝ :=
  let c := dt.val / ((R : ℝ) + dt.val / 2)
  let O₁ := c * I + (1 - c) * O₀
  (O₁, (O₀ + O₁) / 2)

end EarthScience
