/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.UniformOn

/-!
# Effective population size with separate sexes

Each offspring's draw records which copy is sampled (maternal or paternal) and, for each
parent, the parent's index and the copy transmitted. The two summands in the sampled gene's
type distinguish the maternal and paternal pools.
-/

public section

open ProbabilityTheory

namespace WantedExt.Biology.PopulationGenetics.EffectiveSize

/-- **Effective population size with separate sexes.** In each generation of a diploid population
there are $N_f \ge 1$ females and $N_m \ge 1$ males. For each offspring, choose its mother
uniformly among the females and its father uniformly among the males. At an autosomal locus,
each parent transmits one of its two copies uniformly at random. Sample one copy uniformly from
each of two distinct offspring. All choices are independent.

Let $c$ be the probability that the samples trace to the same parental gene copy, and let
$N^* = 1/(2c)$ be the effective size. Felsenstein's formulas are
$c = (1/N_f + 1/N_m)/8 = 1/(2N^*)$ and $N^* = 4N_f N_m/(N_f + N_m)$.

Source: [J. Felsenstein, *Theoretical Evolutionary Genetics* (December 2019, §VI.6,
equations (VI-33)–(VI-35), pp. 266–267) (not read; unverified)][felsenstein2019theoretical]. -/
theorem_wanted effective_size_with_separate_sexes (Nf Nm : ℕ) (hf : 0 < Nf) (hm : 0 < Nm)
    (i j : Fin (Nf + Nm)) (hij : i ≠ j) :
    let Draw := Bool × (Fin Nf × Bool) × (Fin Nm × Bool)
    let gene : Draw → (Fin Nf × Bool) ⊕ (Fin Nm × Bool) := fun (maternal, fromMother, fromFather) =>
      if maternal then .inl fromMother else .inr fromFather
    let μ := uniformOn (Set.univ : Set (Fin (Nf + Nm) → Draw))
    let c := μ.real {ω | gene (ω i) = gene (ω j)}
    let Ne := 1 / (2 * c)
    let f : ℝ := Nf
    let m : ℝ := Nm
    c = (1 / f + 1 / m) / 8 ∧ c = 1 / (2 * Ne) ∧
      Ne = 4 * f * m / (f + m)

end WantedExt.Biology.PopulationGenetics.EffectiveSize
