/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Biology.ComputationalBiology.GeneralMarkovFlattening
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import Mathlib.Logic.Relation

/-!
# Site patterns under continuous-time substitution

The general Markov leaf distribution with a separate continuous-time chain on each edge,
with or without a strict length constraint on internal edges.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics

open ProbabilityTheory WantedExt.Biology.ComputationalBiology.GeneralMarkovFlatteningWanted

/-- For a finite tree `G` with leaves labelled by `label`, the set of site-pattern laws on
`κ` states. A root vertex has a strictly positive probability vector. Each edge directed
away from it has its own irreducible rate matrix `Q` and length `t ≥ 0`, with transition
matrix `exp (t • Q)`. Irreducibility means reachability between every pair of states by
positive rates. In the open model (`openModel = true`), an edge with neither endpoint
labelled must have strictly positive length; pendant edges may still have length zero.

Source: E. S. Allman, J. A. Rhodes and S. Sullivant, *When do phylogenetic mixture models
mimic other phylogenetic models?*, arXiv:1202.2396 (2012), section “Phylogenetic mixture
models” (not read; unverified). -/
def continuousTimeLeafModel {X V : Type} [Fintype V] (κ : ℕ) (G : SimpleGraph V)
    (label : X → V) (openModel : Bool) : Set ((X → Fin κ) → ℝ) :=
  {p | ∃ (r : V) (π : Fin κ → ℝ) (Q : V → V → Matrix (Fin κ) (Fin κ) ℝ) (t : V → V → ℝ),
    (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧
    (∀ a b, IsAwayFrom G r a b →
      IsRateMatrix (Q a b) ∧
      (∀ i j, Relation.ReflTransGen (fun u v => u ≠ v ∧ 0 < Q a b u v) i j) ∧
      0 ≤ t a b ∧ (openModel = true → a ∉ Set.range label → b ∉ Set.range label → 0 < t a b)) ∧
    p = leafDist G label r π (fun a b => ctmcTransition (Q a b) (t a b))}

end Cslib.Bioinformatics.Phylogenetics
