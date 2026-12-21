/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Analysis.TotalVariationWanted

noncomputable def divergence {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ φ x (EuclideanSpace.single i 1) i

/-- **Distributional total variation and the space `BV(Ω)`.** Let `d ≥ 1` and let
`Ω ⊆ ℝ^d` be a nonempty open set. For `u ∈ L¹(Ω)`, the (isotropic) total variation of
`u` on `Ω` is `TV(u; Ω) = sup {∫_Ω u div φ : φ ∈ C_c¹(Ω; ℝ^d), ‖φ‖∞ ≤ 1} ∈ [0, ∞]`,
the supremum over once-continuously-differentiable vector fields with compact support
in `Ω` (closed support contained in `Ω`) satisfying `‖φ x‖₂ ≤ 1` for all `x` with the
Euclidean norm, where `div φ x = ∑ i, ∂ᵢ(φᵢ) x` is the sum of the diagonal partial
derivatives. A function `u ∈ L¹(Ω)` has bounded variation on `Ω`, written `u ∈ BV(Ω)`,
if `TV(u; Ω) < ∞`, with `L¹(Ω)` as `MemLp` for the volume measure restricted to `Ω`.

Sources: L. C. Evans and R. F. Gariepy, _Measure Theory and Fine Properties of
Functions_, rev. ed., CRC Press, 2015, Section 5.1
(https://doi.org/10.1201/b18333); L. Ambrosio, N. Fusco, and D. Pallara, _Functions
of Bounded Variation and Free Discontinuity Problems_, Oxford University Press, 2000,
Section 3.1
(https://global.oup.com/academic/product/functions-of-bounded-variation-and-free-discontinuity-problems-9780198502456). -/
noncomputable def totalVariation (d : ℕ) (_hd : 1 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (_hΩ : IsOpen Ω) (_hne : Ω.Nonempty)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (_hu : MemLp u 1 (volume.restrict Ω)) :
    {p : ℝ≥0∞ × Prop //
      p.1 = ⨆ φ : {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) //
          ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ ∀ x, ‖φ x‖ ≤ 1},
        ENNReal.ofReal (∫ x, u x * divergence φ.val x ∂(volume.restrict Ω)) ∧
      (p.2 ↔ p.1 < ⊤)} :=
  let tv : ℝ≥0∞ :=
    ⨆ φ : {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) //
        ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ ∀ x, ‖φ x‖ ≤ 1},
      ENNReal.ofReal (∫ x, u x * divergence φ.val x ∂(volume.restrict Ω))
  ⟨(tv, tv < ⊤), rfl, Iff.rfl⟩

end WantedExt.Analysis.TotalVariationWanted
