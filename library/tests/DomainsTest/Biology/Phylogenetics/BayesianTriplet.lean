/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BayesianTriplet

/-! # A fixed parameter prior need not match the sampling parameters -/

open MeasureTheory Filter Topology Domains.Biology.Phylogenetics.BayesianTriplet
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent.SitePatterns

-- With a point prior the two orders of integration give the same likelihood.
example (d : SitePattern → ℕ) (S : RootedTriple) (p : Params) (shared : Bool) :
    score (Measure.dirac ()) (fun _ => p) shared d S = ismlLikelihood d S p := by
  cases shared <;> simp [score, ismlLikelihood]

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → SitePattern) (p q : Params) (h : Sample P X .bc q) :
    Tendsto (fun m => P.real {ω | Selects (Measure.dirac ()) (fun _ => p) (counts X m ω) .bc})
      atTop (𝓝 1) :=
  consistent (Measure.dirac ()) (fun _ => p) measurable_const h

example : Fintype.card (Three 4) = 4 := by
  change Fintype.card ↥((Finset.univ : Finset (Fin 4)).powersetCard 3) = 4
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide
