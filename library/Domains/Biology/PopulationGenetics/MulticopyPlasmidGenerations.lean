/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Data.Finset.Powerset

/-!
# Generations of a mutant multicopy-plasmid population

A population of mutant-carrying cells, recorded by mutant plasmid copy counts, reproduces in
generations: at division the `2 n` replicated plasmids are split uniformly between the daughters.
`generationLaw` is the population law after `g` generations, and `establishmentProb` the
probability of establishment from one mutant copy.

## References

* M. Santer and H. Uecker, "Evolutionary Rescue and Drug Resistance on Multicopy Plasmids",
  Genetics 215 (2020), 847–868, https://doi.org/10.1534/genetics.119.303012.
-/

@[expose] public section

namespace WantedExt.Biology.MulticopyPlasmidEstablishmentWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

/-- An ordered finite population of mutant-carrying cells, recorded by mutant copy counts. -/
abbrev Population := List ℕ

instance : MeasurableSpace Population := ⊤

/-- Daughter mutant counts after the first daughter receives the labeled subset `s` of the
replicated plasmids. Labels below `2 * i` are mutant; the other daughter receives the complement. -/
def daughterTypes (n i : ℕ) (s : Finset (Fin (2 * n))) : ℕ × ℕ :=
  ((s.filter fun a => a.val < 2 * i).card,
    ((Finset.univ \ s).filter fun a => a.val < 2 * i).card)

/-- Uniformly choose `n` of the `2 * n` replicated plasmids for the first daughter. -/
noncomputable def daughterLaw (n i : ℕ) : Measure (ℕ × ℕ) :=
  Measure.map (daughterTypes n i)
    (Measure.uniformOfFinset (Finset.univ.powersetCard n : Finset (Finset (Fin (2 * n)))))

/-- Mutant offspring at a cell event, with wild-type daughters omitted. A zero-rate cell
persists as a unary lineage. For positive total rate, death and division have probabilities
`death i / (birth i + death i)` and `birth i / (birth i + death i)`. -/
noncomputable def offspringLaw (n : ℕ) (birth death : ℕ → ℝ) (i : ℕ) : Measure Population :=
  if i = 0 then Measure.dirac ([] : Population)
  else if birth i + death i = 0 then Measure.dirac [i]
  else
    ENNReal.ofReal (death i / (birth i + death i)) • Measure.dirac ([] : Population) +
    ENNReal.ofReal (birth i / (birth i + death i)) •
      Measure.map (fun p : ℕ × ℕ => ([p.1, p.2].filter fun k => 0 < k : Population))
        (daughterLaw n i)

/-- Independently reproduce all cells in a generation, retaining the ordering of daughters. -/
noncomputable def nextGenerationLaw (n : ℕ) (birth death : ℕ → ℝ) : Population → Measure Population
  | [] => Measure.dirac ([] : Population)
  | i :: rest => (offspringLaw n birth death i).bind fun children =>
      Measure.map (fun descendants : Population => children ++ descendants)
        (nextGenerationLaw n birth death rest)

/-- The mutant population law after `g` event generations. Wild-type founders are discarded:
without new mutation their subcritical descendants cannot contribute to establishment. -/
noncomputable def generationLaw (n : ℕ) (birth death : ℕ → ℝ) : ℕ → Population → Measure Population
  | 0, founders => Measure.dirac (founders.filter fun i => 0 < i)
  | g + 1, founders =>
      (generationLaw n birth death g founders).bind (nextGenerationLaw n birth death)

/-- Establishment from one mutant copy: the limit of nonempty-generation probabilities. -/
noncomputable def establishmentProb (n : ℕ) (birth death : ℕ → ℝ) : ℝ :=
  (⨅ g : ℕ, generationLaw n birth death g [1] {cells | cells ≠ []}).toReal

end WantedExt.Biology.MulticopyPlasmidEstablishmentWanted
