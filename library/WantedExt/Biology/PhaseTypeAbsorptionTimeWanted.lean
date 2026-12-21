/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.PhaseTypeSpeciation
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime

/-! # Absorption-time law for phase-type waiting times to speciation -/

namespace WantedExt.Biology.PhaseTypeSpeciationWanted

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- **Absorption-time law for a phase-type speciation clock.** Let `α` and `Q` be a valid
phase-type representation: `α` is a probability vector, `Q` is an invertible transient
subgenerator, and the survival function tends to zero. Start the finite continuous-time
Markov chain in a transient phase sampled from `α`, independently of its jump-and-hold inputs.
Its generator has transient block `Q`, exit column `q = -Q 1`, and zero absorbing row. The last
state of `Fin (n + 1)` represents the source's absorbing state `n + 1`. Its first hitting time is
finite almost surely and its real-valued law is `phaseTypeMeasure α Q`.

Source: [A. Ch. Soewongsono, B. R. Holland and M. M. O'Reilly, *The Shape of Phylogenies Under
Phase-Type Distributed Times to Speciation and Extinction* (§2.1, Definition 1 and Theorem 1,
Eqs. (1)–(3), p. 5)][soewongsono2022phasetype]. -/
public theorem_wanted phaseType_absorptionTime_hasLaw {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hPH : IsValidPH α Q) :
    let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Fin.lastCases (fun _ => 0) (fun i => Fin.lastCases (phaseExitRates Q i) (Q i))
    let initial : PMF (Fin n) := PMF.ofFintype (fun i => ENNReal.ofReal (α i)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hPH.1.1 i), hPH.1.2, ENNReal.ofReal_one])
    ∃ hG : IsRateMatrix G,
      let μ := initial.toMeasure.prod (ctmcInputMeasure hG)
      let Z := fun z : Fin n × (ℕ → (Fin (n + 1) → Fin (n + 1)) × ℝ) =>
        ctmcHittingTime G z.1.castSucc {Fin.last n} z.2
      (∀ᵐ z ∂μ, Z z < ∞) ∧ HasLaw (fun z => (Z z).toReal) (phaseTypeMeasure α Q) μ

end WantedExt.Biology.PhaseTypeSpeciationWanted
