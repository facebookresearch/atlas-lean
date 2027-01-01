/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Complex.ContinuousSubharmonic
public import MathlibExt.Analysis.Complex.ExtendedRealSubharmonic

/-!
# Approximating a harmonic comparison function from above on a closed disc

A function continuous on a closed disc in `ℂ` and harmonic in the open disc is approximated
uniformly from above, on the closed disc, by functions harmonic on an open neighbourhood of the
closed disc. Consequently the comparison test defining continuous subharmonicity
(`Complex.IsContinuousSubharmonicOn`), and the one defining subharmonicity of upper
semicontinuous functions with values in `[-∞, ∞)` (`MathlibExt.Analysis.Complex.IsSubharmonicOn`),
may be restricted to majorants harmonic on a neighbourhood of the closed disc.

Harmonicity is Mathlib's `InnerProductSpace.HarmonicOnNhd`, as in
`Complex.IsContinuousSubharmonicOn`. A function on the closed disc is a function `ℂ → ℝ` whose
values off the closed disc play no role.
-/

@[expose] public section

open Metric

namespace WantedExt.Analysis.HarmonicClosedDiscApproximationWanted

/-- **Approximating a harmonic comparison function from above on a closed disc.**

1. Let `D` be the open disc of centre `c` and radius `R > 0`, and let `g` be continuous on the
   closed disc `closedBall c R` and harmonic in `D`. For every `ε > 0` there is a real function
   `h`, harmonic on an open set `U` containing the closed disc, with `g z ≤ h z ≤ g z + ε` for
   every `z` in the closed disc.
2. Consequently, a function `u` is continuous subharmonic on `s`
   (`Complex.IsContinuousSubharmonicOn u s`) exactly when `s` is open, `u` is continuous on `s`,
   and on every closed disc `closedBall c R ⊆ s` with `R > 0`, every `h` harmonic on an open set
   containing the closed disc with `u ≤ h` on the circle `sphere c R` satisfies `u ≤ h` on the
   open disc.
3. The same reduction holds when the tested function is upper semicontinuous and may take the
   value `-∞`: for `u : ℂ → EReal`, `MathlibExt.Analysis.Complex.IsSubharmonicOn u U` holds
   exactly when `U` is open, `u` does not take the value `+∞` on `U`, `u` is upper
   semicontinuous on `U`, and on every closed disc `closedBall c R ⊆ U` with `R > 0`, every real
   `h` harmonic on an open set containing the closed disc with `u ≤ h` on `sphere c R` satisfies
   `u ≤ h` on the open disc.

The approximation is one-sided even on the boundary circle; it does not assert that `g` itself
extends harmonically.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§2.4, Exercise 2.4.13, p. 82; used
in the proof of Theorem 2.5.6, (iv) ⇒ (i), p. 93; comparison definition: Definition 2.4.1,
p. 78)][lebl2026scv] (not read; unverified). -/
public theorem_wanted harmonic_closedDisc_approx_from_above :
    (∀ (c : ℂ) (R : ℝ) (g : ℂ → ℝ), 0 < R → ContinuousOn g (closedBall c R) →
      InnerProductSpace.HarmonicOnNhd g (ball c R) → ∀ ε : ℝ, 0 < ε →
        ∃ h : ℂ → ℝ, (∃ U : Set ℂ, IsOpen U ∧ closedBall c R ⊆ U ∧
            InnerProductSpace.HarmonicOnNhd h U) ∧
          ∀ z ∈ closedBall c R, g z ≤ h z ∧ h z ≤ g z + ε) ∧
    (∀ (u : ℂ → ℝ) (s : Set ℂ), Complex.IsContinuousSubharmonicOn u s ↔
      IsOpen s ∧ ContinuousOn u s ∧
        ∀ (c : ℂ) (R : ℝ) (h : ℂ → ℝ), 0 < R → closedBall c R ⊆ s →
          (∃ U : Set ℂ, IsOpen U ∧ closedBall c R ⊆ U ∧ InnerProductSpace.HarmonicOnNhd h U) →
          (∀ ζ ∈ sphere c R, u ζ ≤ h ζ) → ∀ z ∈ ball c R, u z ≤ h z) ∧
    ∀ (u : ℂ → EReal) (U : Set ℂ), MathlibExt.Analysis.Complex.IsSubharmonicOn u U ↔
      IsOpen U ∧ (∀ z ∈ U, u z ≠ ⊤) ∧ UpperSemicontinuousOn u U ∧
        ∀ (c : ℂ) (R : ℝ) (h : ℂ → ℝ), 0 < R → closedBall c R ⊆ U →
          (∃ V : Set ℂ, IsOpen V ∧ closedBall c R ⊆ V ∧ InnerProductSpace.HarmonicOnNhd h V) →
          (∀ ζ ∈ sphere c R, u ζ ≤ h ζ) → ∀ z ∈ ball c R, u z ≤ h z

end WantedExt.Analysis.HarmonicClosedDiscApproximationWanted
