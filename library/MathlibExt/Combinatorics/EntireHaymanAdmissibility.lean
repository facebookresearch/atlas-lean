/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HaymanAdmissibility

/-! # Hayman admissibility for entire functions -/

@[expose] public section

namespace MetaMathlibExt

open Filter Set

/-- An entire function `G` is Hayman admissible at infinite radius if it is positive real
for every real radius `r > R₀` for some `R₀ > 0`, there is a real cutoff `δ(r) ∈ (0, π)` on
that interval, and the three Hayman conditions hold as `r → +∞`. The auxiliary functions
`a = haymanAuxiliaryA G` and `b = haymanAuxiliaryB G` both tend to `+∞`. The ratio of
`G (r * exp (I * θ))` to `G r * exp (I * θ * a r - θ ^ 2 * b r / 2)` tends uniformly to
one on `|θ| ≤ δ r`. The real quantity `sqrt (b r) * ‖G (r * exp (I * θ))‖ / (G r).re`
tends uniformly to zero on `δ r ≤ |θ| < π`, where `b r` is eventually positive by capture.
Each uniform estimate uses one radius threshold for all angles in its indicated arc.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge
University Press, 2009, §VIII.5.1, equations (47)–(48), p. 564, and Definition VIII.1,
p. 565, at infinite radius, https://algo.inria.fr/flajolet/Publications/book.pdf. -/
noncomputable def IsEntireHaymanAdmissible (G : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ G univ ∧
    ∃ (R₀ : ℝ) (δ : ℝ → ℝ),
      0 < R₀ ∧
      (∀ r > R₀, 0 < (G (r : ℂ)).re ∧ (G (r : ℂ)).im = 0 ∧ 0 < δ r ∧ δ r < Real.pi) ∧
      Tendsto (haymanAuxiliaryA G) atTop atTop ∧
      Tendsto (haymanAuxiliaryB G) atTop atTop ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ, |θ| ≤ δ r →
        ‖G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
          (G (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (haymanAuxiliaryA G r : ℂ) -
            ((θ ^ 2 * haymanAuxiliaryB G r / 2 : ℝ) : ℂ))) - 1‖ ≤ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ, δ r ≤ |θ| → |θ| < Real.pi →
        Real.sqrt (haymanAuxiliaryB G r) * ‖G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ /
          (G (r : ℂ)).re ≤ ε)

end MetaMathlibExt
