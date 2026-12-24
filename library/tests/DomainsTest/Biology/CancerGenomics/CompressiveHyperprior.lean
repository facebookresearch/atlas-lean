/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.CompressiveHyperprior
import Mathlib.Tactic.Positivity

/-!
# Tests for the compressive hyperprior

The prior density is the product of the gamma densities of the loadings, the third component is
the power posterior of the first two, and the scales are inverse-gamma with shape `J₀ a + 1` and
scale `ε J₀ a`, a probability law for positive hyperparameters.
-/

namespace DomainsTest.Biology.CancerGenomics.CompressiveHyperprior

open MeasureTheory ProbabilityTheory
open Cslib.Bioinformatics.MutationalSignatures.PoissonNMF
open Domains.Biology.CancerGenomics.CompressiveHyperprior

variable {J K : Type} [Fintype J] [Fintype K] {n : ℕ}

example (α₀ a J₀ ε : ℝ) (θ : Params J K (Fin (n + 1)) × (K → ℝ)) :
    (compressiveHyperprior J K n α₀ a J₀ ε).2.1 θ =
      ∏ j, ∏ k, gammaPDF a (a / θ.2 k) (θ.1.L j k) :=
  rfl

example (α₀ a J₀ ε : ℝ) (X : J → Fin (n + 1) → ℕ) (ξ : unitInterval) :
    (compressiveHyperprior J K n α₀ a J₀ ε).2.2 X ξ =
      powerPosterior (compressiveHyperprior J K n α₀ a J₀ ε).1
        (compressiveHyperprior J K n α₀ a J₀ ε).2.1 Prod.fst X ξ :=
  rfl

example (α₀ a J₀ ε : ℝ) :
    (compressiveHyperprior J K n α₀ a J₀ ε).1 =
      (Measure.comap (fun P : Params J K (Fin (n + 1)) => (P.L, P.R))
        ((volume : Measure (J → K → ℝ)).prod
          (Measure.pi fun _ : K => dirichletMeasure fun _ : Fin (n + 1) => α₀))).prod
        (Measure.pi fun _ : K => invGammaMeasure (J₀ * a + 1) (ε * (J₀ * a))) := by
  simp only [compressiveHyperprior, add_sub_cancel_right]

example {a J₀ ε : ℝ} (ha : 0 < a) (hJ₀ : 0 < J₀) (hε : 0 < ε) :
    IsProbabilityMeasure (invGammaMeasure (J₀ * a + 1) (ε * (J₀ * a))) :=
  isProbabilityMeasure_invGammaMeasure (by positivity) (by positivity)

end DomainsTest.Biology.CancerGenomics.CompressiveHyperprior
