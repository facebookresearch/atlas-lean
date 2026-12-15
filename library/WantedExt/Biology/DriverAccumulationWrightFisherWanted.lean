/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.DriverAccumulationGenotypes
public import Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
public import Domains.Biology.PopulationGenetics.WrightFisherChain
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace WantedExt.Biology.DriverAccumulationWrightFisherWanted

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
open scoped ENNReal BigOperators

/-- **Transition of the driver-accumulation Wright–Fisher path law at every generation.** For
population sizes `N`, an initial state `m₀`, a generation `t`, a set `A` of histories of the
generations `0, …, t` and a state `b`, the probability under `pathLaw P N m₀` that the history
lies in `A` and generation `t + 1` equals `b` is the integral over the event that the history
lies in `A` of `nextGenLaw P (N (t + 1)) (ω t) b`, the probability that the next generation of
`N (t + 1)` cells is `b` given generation `t`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS
Computational Biology 3(11) (2007), e225, Methods, "Wright-Fisher process",
https://doi.org/10.1371/journal.pcbi.0030225. -/
theorem_wanted pathLaw_transition (P : Params) (N : ℕ → ℕ) (m₀ : Fin (P.k + 1) → ℕ) (t : ℕ)
    (A : Set (Fin (t + 1) → Fin (P.k + 1) → ℕ)) (b : Fin (P.k + 1) → ℕ) :
    pathLaw P N m₀ {ω | (fun r : Fin (t + 1) => ω r.val) ∈ A ∧ ω (t + 1) = b} =
      ∫⁻ ω in {ω | (fun r : Fin (t + 1) => ω r.val) ∈ A},
        nextGenLaw P (N (t + 1)) (ω t) b ∂pathLaw P N m₀

end WantedExt.Biology.DriverAccumulationWrightFisherWanted
