/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InstrumentMeasurementErrorModel

/-!
# Tests for nonclassical measurement error with an instrument
-/

open MeasureTheory WantedExt.Economics.InstrumentMeasurementErrorModel
open scoped ENNReal

attribute [local instance] Measure.Subtype.measureSpace

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {ν : Measure A}
  {G : Space}

-- The unrestricted input space needs no boundedness hypothesis.
example (g : Lp ℝ 1 ν) : Input .integrable ν := ⟨g, by intro h; cases h⟩

example (g : Input .bounded ν) : MemLp (⇑g.val) ∞ ν := g.property rfl

-- The operator integrates the input coordinate, not the output coordinate.
example (g : Input G ν) (h : B → ℝ) (b : B) :
    densityOperator (fun y _ => h y) g b = h b * ∫ a, g.val a ∂ν :=
  integral_const_mul _ _

example (ρ : Measure B) (g : Input G ν) (hg : g.val ≠ 0) :
    ¬ IsInjective G ν ρ (fun _ _ => 0) := by
  intro h
  apply hg
  apply h g
  exact Filter.Eventually.of_forall fun b => by simp [densityOperator]

variable {Y : Type} [MeasurableSpace Y] {n k : ℕ} {μ : Measure Y}
  {X T : Set (Fin n → ℝ)} {Z : Set (Fin k → ℝ)} {M : (X → ℝ) → Fin n → ℝ}
  (m : Model μ X T Z G M)

-- Conditioning on the empty block gives the joint density of the three vector variables.
example : Nonempty (ConditionalDensity m.P Prod.snd (fun _ => ())
    (volume : Measure (X × T × Z))) := by
  exact m.densities (.pair .measurement (.pair .truth .instrument (by decide) (by decide))
    (by decide) (by decide)) .empty (by decide)

example (y : Y) (x : X) (g : Input G (volume : Measure Z)) :
    m.outcomeOperator y g x = ∫ z : Z, m.yxGivenZ.f (y, x) z * g.val z := rfl

-- Exclusion holds pointwise, including at conditioning values of probability zero.
example (y : Y) (x : X) (t : T) (z : Z) (g : Input G (volume : Measure T)) :
    m.diagonalOperator y g t = m.yGivenXTZ.f y (x, t, z) * g.val t := by
  rw [m.outcomeExclusion, Model.diagonalOperator]

example (x : X) : IsModeLocation (fun _ : X => 1) x.val :=
  ⟨x, rfl, fun _ _ => le_rfl⟩
