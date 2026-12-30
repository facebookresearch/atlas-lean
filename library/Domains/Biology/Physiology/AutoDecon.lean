/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.PulsatileSecretionConvolution
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# AutoDecon fit and insertion index

The trial event has centre `z` and the common standard deviation of the existing bursts.
For differentiation, its concentration contribution is extended linearly in height to all of `ℝ`,
including zero. The trial height is an input, not a fitted value.

## References

* [M. L. Johnson, L. Pipes, P. P. Veldhuis, L. S. Farhy, D. G. Boyd and W. S. Evans, *AutoDecon,
  a deconvolution algorithm for identification and characterization of luteinizing hormone
  secretory bursts: Description and validation using synthetic data* (Methods, B.2, Eqs. 5–6,
  and Eq. 8)][johnson2008autodecon].
-/

@[expose] public section

namespace Domains.Biology.Physiology.AutoDecon

open WantedExt.Biology.PulsatileSecretionConvolutionWanted
open scoped NNReal

/-- The uncertainty `√((sensitivity / 2)² + (Y * CV / 100)²)` of an observed concentration `Y`,
used when fewer than about 20 replicates are available, where `sensitivity` is the assay's minimal
detectable concentration and `CV` its intra-assay coefficient of variation in percent.

Source: [M. L. Johnson, L. Pipes, P. P. Veldhuis, L. S. Farhy, D. G. Boyd and W. S. Evans,
*AutoDecon, a deconvolution algorithm for identification and characterization of luteinizing
hormone secretory bursts: Description and validation using synthetic data* (Methods,
Eq. 8)][johnson2008autodecon]. -/
noncomputable def assaySEM (sensitivity Y CV : ℝ) : ℝ :=
  Real.sqrt ((sensitivity / 2) ^ 2 + (Y * CV / 100) ^ 2)

/-- For a `convolutionModel` with positive basal rate, heights and common width and one- or
two-compartment elimination, return the variance-of-fit `∑ i, ((Yᵢ - C(tᵢ; Hz)) / SEMᵢ)²` over
finitely many nonnegative sample times with positive uncertainties, paired with the probable
position index `max 0 (-∂VoF/∂Hz)`, where `C(·; Hz)` is the concentration with one extra burst at
`z` of the same width and trial height `Hz`. For `Hz > 0` this is the model with the extra burst;
for `Hz ≤ 0`, outside the model's domain, the same formula, affine in `Hz`, is used, so that
`Hz = 0` gives the fit without the extra burst.

Source: [M. L. Johnson, L. Pipes, P. P. Veldhuis, L. S. Farhy, D. G. Boyd and W. S. Evans,
*AutoDecon, a deconvolution algorithm for identification and characterization of luteinizing
hormone secretory bursts: Description and validation using synthetic data* (Methods, B.2,
Eqs. 5–6)][johnson2008autodecon]. -/
noncomputable def fitAndInsertionIndex {K n : ℕ} (S₀ secretionSD C₀ : ℝ)
    (PP H : Fin K → ℝ) (hS₀ : 0 < S₀) (hH : ∀ k, 0 < H k)
    (hSD : 0 < secretionSD) (E : ℝ → ℝ)
    (hE :
      (∃ HL : ℝ, 0 < HL ∧
        ∀ s : ℝ, 0 ≤ s → E s = Real.exp (-Real.log 2 * s / HL)) ∨
      (∃ HL₁ HL₂ f₂ : ℝ, 0 < HL₁ ∧ 0 < HL₂ ∧ 0 ≤ f₂ ∧ f₂ ≤ 1 ∧
        ∀ s : ℝ, 0 ≤ s →
          E s = (1 - f₂) * Real.exp (-Real.log 2 * s / HL₁) +
            f₂ * Real.exp (-Real.log 2 * s / HL₂)))
    (t : Fin n → ℝ≥0) (Y : Fin n → ℝ) (SEM : Fin n → {x : ℝ // 0 < x}) (z Hz : ℝ) : ℝ × ℝ :=
  let C := (convolutionModel K S₀ secretionSD C₀ PP H hS₀ hH hSD E hE).1.2
  let C₁ := (convolutionModel (K + 1) S₀ secretionSD C₀ (Fin.cons z PP) (Fin.cons 1 H)
    hS₀ (by simp [Fin.forall_fin_succ, hH]) hSD E hE).1.2
  let varianceOfFit (h : ℝ) :=
    ∑ i, ((Y i - (C (t i) + h * (C₁ (t i) - C (t i)))) / (SEM i).val) ^ 2
  (varianceOfFit Hz, max 0 (-deriv varianceOfFit Hz))

end Domains.Biology.Physiology.AutoDecon
