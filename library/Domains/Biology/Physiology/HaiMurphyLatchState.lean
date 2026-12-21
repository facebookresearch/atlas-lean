/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Hai–Murphy latch-state model

The solution predicate `WantedExt.Biology.HaiMurphyLatchStateWanted.latchStateModel` of the
Hai–Murphy four-state model of smooth-muscle cross-bridges, bundled with its defining
characterization. The declaration keeps the full name under which it was stated as a wanted
definition, so its page stays linked.
-/

@[expose] public section

namespace WantedExt.Biology.HaiMurphyLatchStateWanted

/-- The solution predicate for the Hai–Murphy latch-state model on a time domain `I`.
The trajectories `nA`, `nB`, `nC`, and `nD` are the fractions of myosin heads in states
A (unattached, de-phosphorylated), B (unattached, phosphorylated), C (attached,
phosphorylated), and D (attached, de-phosphorylated, the latch state), respectively.
At every time in `I` the fractions are nonnegative, sum to one, and satisfy the four
rows of the linear kinetic system. Derivatives are taken within `I`, including at
interval endpoints. The rate identifications `k₆ = k₁` and `k₅ = k₂` express equal
phosphorylation and de-phosphorylation rates for attached and detached heads.

Sources: S.-I. Murtada, M. Kroon and G. A. Holzapfel, "Modeling the dispersion effects
of contractile fibers in smooth muscles", Journal of the Mechanics and Physics of
Solids 58 (2010), 2065–2082, Section 2, pp. 2066–2067, equation (1),
https://doi.org/10.1016/j.jmps.2010.09.003; C.-M. Hai and R. A. Murphy,
"Cross-bridge phosphorylation and regulation of latch state in smooth muscle",
American Journal of Physiology – Cell Physiology 254 (1988), C99–C106,
https://doi.org/10.1152/ajpcell.1988.254.1.c99. -/
@[nolint unusedArguments]
def latchStateModel (k₁ k₂ k₃ k₄ k₅ k₆ k₇ : ℝ)
    (hk₆ : k₆ = k₁) (hk₅ : k₅ = k₂) (I : Set ℝ) :
    {isSolution : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop //
      ∀ nA nB nC nD : ℝ → ℝ,
        isSolution nA nB nC nD ↔
          ∀ t ∈ I,
            0 ≤ nA t ∧ 0 ≤ nB t ∧ 0 ≤ nC t ∧ 0 ≤ nD t ∧
            nA t + nB t + nC t + nD t = 1 ∧
            HasDerivWithinAt nA (-k₁ * nA t + k₂ * nB t + k₇ * nD t) I t ∧
            HasDerivWithinAt nB (k₁ * nA t - (k₂ + k₃) * nB t + k₄ * nC t) I t ∧
            HasDerivWithinAt nC (k₃ * nB t - (k₄ + k₅) * nC t + k₆ * nD t) I t ∧
            HasDerivWithinAt nD (k₅ * nC t - (k₆ + k₇) * nD t) I t} :=
  ⟨fun nA nB nC nD => ∀ t ∈ I,
      0 ≤ nA t ∧ 0 ≤ nB t ∧ 0 ≤ nC t ∧ 0 ≤ nD t ∧
      nA t + nB t + nC t + nD t = 1 ∧
      HasDerivWithinAt nA (-k₁ * nA t + k₂ * nB t + k₇ * nD t) I t ∧
      HasDerivWithinAt nB (k₁ * nA t - (k₂ + k₃) * nB t + k₄ * nC t) I t ∧
      HasDerivWithinAt nC (k₃ * nB t - (k₄ + k₅) * nC t + k₆ * nD t) I t ∧
      HasDerivWithinAt nD (k₅ * nC t - (k₆ + k₇) * nD t) I t,
    fun _ _ _ _ => Iff.rfl⟩

end WantedExt.Biology.HaiMurphyLatchStateWanted
