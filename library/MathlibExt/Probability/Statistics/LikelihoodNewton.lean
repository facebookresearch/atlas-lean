/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Coordinate scores and signed inverse-Hessian corrections

The sign of the quadratic form is kept explicit: different likelihood-ratio conventions
use either the Hessian or its negative. The identities here are algebraic and do not imply
that a totalized derivative supplies a valid Taylor expansion.
-/

@[expose] public section

namespace WantedExt.Biology.LatentGrangerDevianceWanted

/-- The score of a function `ℓ` at a point `θ`: its coordinate `a` is the Fréchet derivative of `ℓ`
at `θ` applied to the unit vector $e_a$ with entry $1$ in coordinate `a` (`Pi.single`), the partial
derivative in coordinate `a` ($0$ where `ℓ` is not differentiable). -/
noncomputable def likelihoodScore {ι : Type*} [Fintype ι]
    (ℓ : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ι → ℝ := by
  classical
  exact fun a => fderiv ℝ ℓ θ (Pi.single a 1)

noncomputable def likelihoodHessian {ι : Type*} [Fintype ι]
    (ℓ : (ι → ℝ) → ℝ) (θ : ι → ℝ) : Matrix ι ι ℝ := by
  classical
  exact fun a b => fderiv ℝ (fun η => likelihoodScore ℓ η a) θ (Pi.single b 1)

end WantedExt.Biology.LatentGrangerDevianceWanted

noncomputable section

namespace ProbabilityTheory.LikelihoodNewton

open WantedExt.Biology.LatentGrangerDevianceWanted (likelihoodScore likelihoodHessian)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real objective on finitely many real coordinates, the score at `θ` has entry
`i` equal to the Fréchet derivative evaluated on the `i`th standard basis vector. The
Fréchet derivative is zero where the function is not differentiable.
Hypotheses:
* The coordinates are finite with decidable equality; the objective is real-valued.

Sources: Mukherjee and Babadi (2024), S1 Appendix §D.1, Eqs. (31)–(32). -/
abbrev score (ℓ : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ι → ℝ := likelihoodScore ℓ θ

/-- The coordinate Hessian of a log-likelihood on finitely many real coordinates. Its
`(i,j)` entry is the derivative of the `i`th score component along the `j`th unit vector,
using zero for nonexistent Fréchet derivatives.
Hypotheses:
* The coordinates are finite with decidable equality; the objective is real-valued.

Sources: Mukherjee and Babadi (2024), S1 Appendix §D.1, Eq. (32). -/
abbrev scoreHessian (ℓ : (ι → ℝ) → ℝ) (θ : ι → ℝ) : Matrix ι ι ℝ := likelihoodHessian ℓ θ

/-- For a finite-coordinate real log-likelihood and fit `θ`, the step subtracted from the fit
is its inverse Hessian times its score. The matrix inverse is zero for singular Hessians.
Hypotheses:
* The coordinates are finite with decidable equality; the objective is real-valued.

Sources: Mukherjee and Babadi (2024), S1 Appendix Eq. (32). -/
def newtonCorrection (ℓ : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ι → ℝ :=
  (scoreHessian ℓ θ)⁻¹.mulVec (score ℓ θ)

/-- For a real likelihood objective on a finite coordinate space and fitted parameter `θ`,
the bias term is `gᵀ H⁻¹ g`, where `g` and `H` are the score and Hessian at `θ`. It uses
the Hessian of the log-likelihood, *not* the negative Hessian. Its statistical use requires
a twice differentiable objective and invertible Hessian; derivatives and inverse are totalized.
Hypotheses:
* The coordinates are finite with decidable equality; the objective is real-valued.

Sources: Mukherjee and Babadi (2024), S1 Appendix §B.1 following Eq. (28), Eq. (54). -/
def fitBias (ℓ : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ℝ := score ℓ θ ⬝ᵥ newtonCorrection ℓ θ

/-- At any real log-likelihood fit with invertible coordinate Hessian `H`, evaluate the
quadratic-model gain `gᵀd + dᵀHd/2` at the Newton displacement `d = -H⁻¹g`. The result
is minus one half the signed bias `gᵀH⁻¹g`. This algebraic identity for `g` and `H` does not say
that the objective agrees with a Taylor polynomial or is twice differentiable.
Hypotheses:
* The coordinates are finite with decidable equality.
* The Hessian determinant at the fitted point is a unit (equivalently, nonzero).

Sources: Mukherjee and Babadi (2024), S1 Appendix Eqs. (32), (54)–(57); algebra derived here. -/
theorem quadratic_gain_at_newton_step (ℓ : (ι → ℝ) → ℝ) (θ : ι → ℝ)
    (h : IsUnit (scoreHessian ℓ θ).det) :
    let d := -newtonCorrection ℓ θ
    (score ℓ θ ⬝ᵥ d) + (d ⬝ᵥ (scoreHessian ℓ θ).mulVec d) / 2 = -(fitBias ℓ θ) / 2 := by
  dsimp only
  have hsolve : (scoreHessian ℓ θ).mulVec (newtonCorrection ℓ θ) = score ℓ θ := by
    rw [newtonCorrection, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]
  rw [Matrix.mulVec_neg, hsolve, neg_dotProduct_neg, dotProduct_neg,
    dotProduct_comm (newtonCorrection ℓ θ), fitBias]
  ring

/-- At an unconstrained local maximum of a real log-likelihood in finite coordinates,
the score vanishes and so does its inverse-Hessian bias (even with totalized derivatives).
Hypotheses:
* The coordinate space is finite-dimensional with its real coordinate norm.
* The fit is a local maximum of the log-likelihood.

Sources: Mukherjee and Babadi (2024), S1 Appendix §E.2; local-maximum form derived here. -/
theorem fitBias_eq_zero_of_isLocalMax {ℓ : (ι → ℝ) → ℝ} {θ : ι → ℝ} (h : IsLocalMax ℓ θ) :
    fitBias ℓ θ = 0 := by
  have hz : score ℓ θ = 0 := by funext i; simp [likelihoodScore, h.fderiv_eq_zero]
  simp [fitBias, hz]

end ProbabilityTheory.LikelihoodNewton
