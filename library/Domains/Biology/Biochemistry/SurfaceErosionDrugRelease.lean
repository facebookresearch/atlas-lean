/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.NNReal.Defs

/-! # Constant-rate surface erosion and drug release -/

namespace WantedExt.Biology

open scoped NNReal

/-- The constant-rate surface-erosion model of drug release, with positive initial
characteristic dimension `a`, uniform initial drug concentration `C₀ > 0`, and constant
normal recession speed `v > 0`. The geometry exponent `n` is `1`, `2`, or `3`.

The data are the exhaustion time `t_f = a / v > 0` and three functions on `[0, ∞)`:
the remaining dimension `r(t) = max (a - v * t) 0`, remaining volume `V(t)`, and cumulative
released fraction `M_t / M_∞ = 1 - V(t) / V(0)`. The latter is the fraction of volume eroded
because drug is released only at the outer boundary from a uniformly loaded matrix.

* `n = 1`: a planar sheet of initial thickness `2 * a`, eroding from both faces, with
  `V(t) = 2 * r(t)` per unit area.
* `n = 2`: an infinite cylinder of initial radius `a`, with `V(t) = π * r(t)^2` per unit length.
* `n = 3`: a sphere of initial radius `a`, with `V(t) = (4 / 3) * π * r(t)^3`.

The proofs of positive concentration and of the allowed geometry range are not needed to
construct the data: `C₀` cancels from the released fraction, and only `n` itself selects the
volume formula.

Sources: C. Mircioiu et al., “Mathematical Modeling of Release Kinetics from Supramolecular
Drug Delivery Systems”, *Pharmaceutics* 11(3) (2019), 140, Sections 3.3–3.3.4, especially
Eqs. (42)–(46) and (48), https://doi.org/10.3390/pharmaceutics11030140;
J. Li and D. J. Mooney, “Designing hydrogels for controlled drug delivery”, *Nature Reviews
Materials* 1 (2016), 16071, “Controlled release through network degradation”,
https://doi.org/10.1038/natrevmats.2016.71. -/
@[expose] public noncomputable def surfaceErosionDrugReleaseModel (a C₀ v : ℝ) (n : ℕ)
    (ha : 0 < a) (_hC₀ : 0 < C₀) (hv : 0 < v) (_hn : n = 1 ∨ n = 2 ∨ n = 3) :
    { model : ℝ × (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) //
      let (t_f, r, V, F) := model
      t_f = a / v ∧ 0 < t_f ∧
        ∀ t : ℝ≥0, r t = max (a - v * (t : ℝ)) 0 ∧
          (n = 1 → V t = 2 * r t) ∧
          (n = 2 → V t = Real.pi * r t ^ 2) ∧
          (n = 3 → V t = 4 / 3 * Real.pi * r t ^ 3) ∧
          F t = 1 - V t / V 0 } :=
  let r (t : ℝ≥0) := max (a - v * (t : ℝ)) 0
  let V (t : ℝ≥0) :=
    match n with
    | 1 => 2 * r t
    | 2 => Real.pi * r t ^ 2
    | _ => 4 / 3 * Real.pi * r t ^ 3
  ⟨(a / v, r, V, fun t => 1 - V t / V 0), rfl, div_pos ha hv, fun t => by
    refine ⟨rfl, ?_, ?_, ?_, rfl⟩ <;> rintro rfl <;> rfl⟩

end WantedExt.Biology
