/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.HomogenizedField.FourierModes

/-!
# Stability criterion and smoothness of the Fourier-mode matrices

Targets for the Fourier-mode analysis of
`Domains.Biology.Neuroscience.HomogenizedField.FourierModes`: the trace–determinant criterion
for linear stability of a constant state of the homogenized two-population field, its reduction
to the zeroth mode in the translation-invariant limit, and the smoothness and decay of the
microscopic Fourier coefficients of the kernels.

## References

* K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a 2-population
  homogenized neuronal network model*, Journal of Mathematical Neuroscience 11 (2021), article 9
  (Section 4 and Appendix B). <https://doi.org/10.1186/s13408-021-00107-1>
-/

public section

open Domains.Biology.Neuroscience.HomogenizedField
open scoped Real

namespace WantedExt.Biology.Neuroscience.HomogenizedField.FourierModesWanted

/-- **Trace–determinant stability criterion.** Let every projection of a two-population circuit be
symmetric (even line density and even footprint), and let $P'_e, P'_i$ be the firing slopes at a
constant state. If for every microscopic mode $n \in \mathbb N$ and every wave number $\kappa$ the
real mode matrix $A_n(\kappa)$ has negative trace and positive determinant, so that every curve
$\Gamma_n(\eta) = (\varphi_n(\eta), \psi_n(\eta))$, $\eta = \kappa^2 \ge 0$, stays in the open
quadrant $\varphi \lt 0 \lt \psi$, then the constant state is linearly stable: the origin is a
locally exponentially stable point of the linearized field on $BC \times BC$.

The source reaches this criterion through the mode decomposition, for perturbations whose
macroscopic slices are integrable with integrable Fourier transforms; it does not prove exponential
decay on the whole phase space $BC \times BC$. It assumes even line densities but not even
footprints.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a 2-population
homogenized neuronal network model*, Journal of Mathematical Neuroscience 11 (2021), article 9
(Section 4, (31)–(46) and the conclusion after (46)). <https://doi.org/10.1186/s13408-021-00107-1>
-/
theorem_wanted isLinearlyStable_of_forall_mem_quadrant (N : Circuit)
    (hN : ∀ q p, (N.kernel q p).IsSymmetric) (P' : Bool → ℝ)
    (h : ∀ (n : ℕ) (κ : ℝ),
      (N.modeMatrixRe P' n κ).trace < 0 ∧ 0 < (N.modeMatrixRe P' n κ).det) :
    N.IsLinearlyStable P'

/-- **Translation-invariant limit: the zeroth mode decides stability.** If every line density is
even and every footprint is constant, a constant state with firing slopes $P'_e, P'_i$ is linearly
stable exactly when the real zeroth mode matrix $A_0(\kappa)$ has negative trace and positive
determinant at every wave number $\kappa$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Section 4, (52)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem_wanted isLinearlyStable_iff_of_scale_eq (N : Circuit)
    (hΦ : ∀ q p x, (N.kernel q p).shape (-x) = (N.kernel q p).shape x)
    (hs : ∀ q p, ∃ s, ∀ y, (N.kernel q p).scale y = s) (P' : Bool → ℝ) :
    N.IsLinearlyStable P' ↔
      ∀ κ, (N.modeMatrixRe P' 0 κ).trace < 0 ∧ 0 < (N.modeMatrixRe P' 0 κ).det

/-- **Smoothness in the wave number.** If the line density $\Phi$ of a projection has a finite
absolute moment of order $r$, $\int_{\mathbb R} |x|^r\, \Phi(x)\, dx \lt \infty$, every microscopic
coefficient $\hat\omega^{(n)}$ is $r$ times continuously differentiable in the wave number.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Appendix B, Theorem 3, under (10)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem_wanted contDiff_mode (k : Projection) {r : ℕ}
    (hΦ : MeasureTheory.Integrable fun x : ℝ => |x| ^ r * k.shape x) (n : ℤ) :
    ContDiff ℝ r (k.mode n)

/-- **Decay in the microscopic mode.** If the line density $\Phi$ has a finite absolute moment of
order $r$ and the footprint $\sigma$, read as a periodic function on $\mathbb R$, is $r$ times
continuously differentiable, then for every mode $n \ne 0$ and every wave number $\kappa$,
$|\hat\omega^{(n)}(\kappa)| \le A(\kappa) / |n|^r$ with
$A(\kappa) = (2\pi)^{-r} \sup_y |\partial_y^r \tilde\Phi(\kappa\, \sigma(y))|$.

Source: K. Kolodina, J. Wyller, A. Oleynik, M. P. Sørensen, *Pattern formation in a
2-population homogenized neuronal network model*, Journal of Mathematical Neuroscience 11
(2021), article 9 (Appendix B, Theorem 3, (B.3)).
<https://doi.org/10.1186/s13408-021-00107-1> -/
theorem_wanted norm_mode_le (k : Projection) {r : ℕ}
    (hΦ : MeasureTheory.Integrable fun x : ℝ => |x| ^ r * k.shape x)
    (hσ : ContDiff ℝ r fun t : ℝ => k.scale (t : UnitAddCircle)) {n : ℤ} (hn : n ≠ 0) (κ : ℝ) :
    ‖k.mode n κ‖ ≤ (⨆ t : ℝ, ‖iteratedDeriv r
      (fun s : ℝ => k.shapeTransform (κ * k.scale (s : UnitAddCircle))) t‖) /
        ((2 * π) ^ r * |(n : ℝ)| ^ r)

end WantedExt.Biology.Neuroscience.HomogenizedField.FourierModesWanted
