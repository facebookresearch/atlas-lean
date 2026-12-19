/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Batteries.Tactic.Lint.Basic
import Mathlib.Tactic.Ring

/-!
# Strouhal number of periodic vortex shedding

The diameter-based Strouhal number of a cylinder wake, as a value with its two closed forms.

## i. Overview

For a fixed circular cylinder of diameter `D > 0` in a uniform approach flow of speed `U > 0`,
with wake period `T > 0` and shedding frequency `f = 1 / T`, the Strouhal number is
`St = f * D / U = (D / U) / T`. The definition `strouhalNumber` gives this real number
together with the proof that it equals both expressions.

## ii. Key results

- `WantedExt.Physics.strouhalNumber`: the Strouhal number `(D / U) / T`, with both closed forms.

## iii. Table of contents

- A. The Strouhal number

## iv. References

- MIT Department of Ocean Engineering, *Marine Hydrodynamics* (13.021), Lecture 16,
  "Vortex Shedding and Vortex Induced Vibrations", pp. 1–2 (the shedding frequency and the
  relation `f D / U_o = S(Re)`).
-/

@[expose] public section

namespace WantedExt.Physics

/-! ## A. The Strouhal number -/

/-- For a fixed circular cylinder of diameter `D > 0` in a uniform approach flow of speed `U > 0`,
let `T > 0` be the period of a complete wake cycle, measured between successive same-side releases.
Using compatible units and `f = 1 / T`, the diameter-based Strouhal number is
`St = f * D / U = (D / U) / T`.

Source: MIT Department of Ocean Engineering, *Marine Hydrodynamics* (13.021), Lecture 16,
“Vortex Shedding and Vortex Induced Vibrations”, opening discussion of the von Kármán street:
https://web.mit.edu/zoya/MacData/afs.course/13/13.021/13021_2003/lecturenotes/lecture16.pdf. -/
@[nolint unusedArguments]
noncomputable def strouhalNumber {D U T : ℝ} (hD : 0 < D) (hU : 0 < U) (hT : 0 < T) :
    {s : ℝ // s = (1 / T) * D / U ∧ s = (D / U) / T} :=
  ⟨(D / U) / T, by ring, rfl⟩

end WantedExt.Physics
