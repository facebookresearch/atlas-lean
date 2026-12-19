/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.InformationTheory.LogLoss
public import Domains.Biology.Immunology.HeteroscedasticAffinity
public import Mathlib.Data.EReal.Basic

/-! # Joint heteroscedastic affinity and ligand-presentation training -/

@[expose] public section

namespace Domains.Biology.Immunology.AffinityPresentationLoss

open Real ProbabilityTheory MeasureTheory
open Domains.Biology.Immunology.HeteroscedasticAffinity
open Cslib.MachineLearning.InformationTheory
open scoped BigOperators ENNReal NNReal

/-- **Cross-entropy in nats for one observed binary label.**
Binary presentation cross-entropy in natural-log units. The prerequisite's average on a
singleton is its per-example loss in bits; multiplication by `log 2` converts to nats. -/
noncomputable def presentationTerm {X : Type*} (f : X → PMF Bool) (x : X) (b : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (log 2) * crossEntropyLoss f (fun _ : Fin 1 => (x, b))

/-- **Affinity loss plus cross-entropy for observed presentation labels.**
The joint loss is the extended-real sum of the real heteroscedastic
affinity loss `affinityLoss`, over the examples whose affinity label is observed, and the
presentation terms `presentationTerm` of the examples whose presentation label is observed.
Each presentation term is a binary cross-entropy in natural-log units and is `∞` at an observed
label of probability `0`. Extended reals allow negative Gaussian log-density terms. The combination
of the two loss components follows H. Zeng and D. K. Gifford, *DeepLigand* (2019), §2.2
(doi:10.1093/bioinformatics/btz330). The extended-real endpoint is a convention of this
definition. -/
noncomputable def jointAffinityPresentationLoss {Θ X ι : Type*} [Fintype ι]
    (mean : Θ → X → ℝ) (var : Θ → X → ℝ≥0) (presentation : Θ → X → PMF Bool)
    (x : ι → X) (a : ι → Option AffinityLabel) (y : ι → Option Bool) (θ : Θ) : EReal :=
  (affinityLoss mean var x a θ : EReal) +
    (∑ i, (y i).elim 0 (presentationTerm (presentation θ) (x i))).toEReal

end Domains.Biology.Immunology.AffinityPresentationLoss
