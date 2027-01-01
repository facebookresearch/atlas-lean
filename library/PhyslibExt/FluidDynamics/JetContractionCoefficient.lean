/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Coefficient of contraction of a liquid jet

The contraction coefficient compares the area at the vena contracta with the opening area.

## i. Overview

For a steady liquid jet, the vena contracta is the section just beyond the orifice where
streamlines stop converging. Both areas are measured in the same units.

## ii. Key results

- `FluidDynamics.jetContractionCoefficient` gives the dimensionless area ratio.

## iii. Table of contents

- A. Contraction coefficient

## iv. References

- H. Lamb, *Hydrodynamics*, 6th ed. (1932), Dover printing (1945), Art. 24, p. 24,
  second paragraph, before (3).
-/

namespace FluidDynamics

/-! ## A. Contraction coefficient -/

/-- **Coefficient of contraction of a liquid jet.** For a steady jet issuing from an orifice
of area $S > 0$, let $S' > 0$ be the area perpendicular to the jet at the vena contracta,
where the streamlines stop converging downstream of the orifice. The coefficient is $S'/S$.
Positivity restricts the physical inputs even though real division is total.

Source: H. Lamb, *Hydrodynamics*, 6th ed. (1932), Dover printing (1945), Art. 24, p. 24,
second paragraph, before (3). -/
@[expose] public noncomputable def jetContractionCoefficient (orificeArea venaContractaArea : ℝ)
    (_hS : 0 < orificeArea) (_hS' : 0 < venaContractaArea) : ℝ :=
  venaContractaArea / orificeArea

end FluidDynamics
