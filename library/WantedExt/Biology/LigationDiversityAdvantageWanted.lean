/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic

/-!
# Ligation advantage of compositionally diverse templates

The at-least-one-ligation probabilities on diverse and repetitive templates,
and the advantage ratio of the diverse template over the repetitive one.
-/

@[expose] public section

namespace WantedExt.Biology.LigationDiversityAdvantageWanted

open scoped BigOperators

/-- Independent-site annealing/bond weight for the compositionally diverse
(high `C_k`) template: at each of the `N` distinct sites, adjacent annealing
happens independently with probability `p₁`, and then bond formation happens
independently with probability `p₂` conditional on annealing (no bond forms
without annealing). -/
def diverseWeight (N : ℕ) (p₁ p₂ : ℝ) (A B : Fin N → Bool) : ℝ :=
  (∏ i, (if A i then p₁ else 1 - p₁)) *
    ∏ i, (if A i then (if B i then p₂ else 1 - p₂) else (if B i then 0 else 1))

/-- The at-least-one-ligation event on the diverse template: some site both
anneals and forms a bond. -/
def diverseEvent (N : ℕ) : Finset ((Fin N → Bool) × (Fin N → Bool)) :=
  Finset.univ.filter (fun AB => ∃ i, AB.1 i = true ∧ AB.2 i = true)

/-- The at-least-one-ligation event probability on the diverse template. -/
def diverseEventProb (N : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  ∑ AB ∈ diverseEvent N, diverseWeight N p₁ p₂ AB.1 AB.2

/-- Shared-annealing weight for the repetitive (low `C_k`) template: a single
annealing event, of probability `p₁`, applies to all `N` sites at once
(all-or-none), and then each annealed site forms a bond independently with
probability `p₂` (no bond forms without annealing). -/
def repetitiveWeight (N : ℕ) (p₁ p₂ : ℝ) (A₀ : Bool) (B : Fin N → Bool) : ℝ :=
  (if A₀ then p₁ else 1 - p₁) *
    ∏ i, (if A₀ then (if B i then p₂ else 1 - p₂) else (if B i then 0 else 1))

/-- The at-least-one-ligation event on the repetitive template: shared
annealing occurs and some site forms a bond. -/
def repetitiveEvent (N : ℕ) : Finset (Bool × (Fin N → Bool)) :=
  Finset.univ.filter (fun AB => AB.1 = true ∧ ∃ i, AB.2 i = true)

/-- The at-least-one-ligation event probability on the repetitive template. -/
def repetitiveEventProb (N : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  ∑ AB ∈ repetitiveEvent N, repetitiveWeight N p₁ p₂ AB.1 AB.2

/-- The closed form `1 - (1 - p₁ * p₂) ^ N` (the ratio's numerator `p_high` in
Derr et al. 2012). This definition does not state that it is the
at-least-one-ligation probability `diverseEventProb` of the independent-site
model; `ligation_diversity_advantage` states that. -/
def diverseLigationProb (N : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  1 - (1 - p₁ * p₂) ^ N

/-- The closed form `p₁ * (1 - (1 - p₂) ^ N)` (the ratio's denominator `p_low`
in Derr et al. 2012). This definition does not state that it is the
at-least-one-ligation probability `repetitiveEventProb` of the shared-annealing
model; `ligation_diversity_advantage` states that. -/
def repetitiveLigationProb (N : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  p₁ * (1 - (1 - p₂) ^ N)

/-- The ligation advantage ratio `R` (the ratio `p_high / p_low` of Derr et al.
2012): `diverseLigationProb N p₁ p₂ / repetitiveLigationProb N p₁ p₂`, that is
`(1 - (1 - p₁ * p₂) ^ N) / (p₁ * (1 - (1 - p₂) ^ N))`, with Lean's convention
`x / 0 = 0`. -/
noncomputable def ligationAdvantageRatio (N : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  diverseLigationProb N p₁ p₂ / repetitiveLigationProb N p₁ p₂

/-- Ligation advantage of compositionally diverse templates.

Consider a template offering `N ≥ 1` candidate ligation sites. Let `p₁ ∈ (0, 1)`
be the probability that a pair of substrate fragments anneals adjacently at a
site and `p₂ ∈ (0, 1)` the probability that a bond then forms. On a
compositionally diverse template, whose `N` sites are distinct and anneal
independently, the probability that at least one ligation occurs is
`p_high = 1 - (1 - p₁ * p₂) ^ N`; on a repetitive template, whose sites are
copies of one motif so that annealing happens to all sites or none, it is
`p_low = p₁ * (1 - (1 - p₂) ^ N)`. Their ratio `R = p_high / p_low` satisfies
`R ≥ 1`, with equality if and only if `N = 1`.

"High `C_k`" and "low `C_k`" label the two site models: the diverse model has
independent per-site annealing (`diverseWeight`, `diverseEventProb`) while the
repetitive model has shared all-or-none annealing (`repetitiveWeight`,
`repetitiveEventProb`).

Source of the ratio formula and of the conclusion that `R` exceeds 1 (stated
there for `p₁, p₂ < 1`, with the derivation in its supplementary data; the
reading of `N` as the number of sites, the two site models and the equality case
`N = 1` are not stated in its main text): J. Derr, M. L. Manapat, S. Rajamani,
K. Leu, R. Xulvi-Brunet, I. Joseph, M. A. Nowak and I. A. Chen, "Prebiotically
plausible mechanisms increase compositional diversity of nucleic acid
sequences", Nucleic Acids Research 40 (2012), 4711–4722, Results ("Experimental:
compositional diversity in template-directed ligation of DNA"),
https://doi.org/10.1093/nar/gks065. -/
public theorem_wanted ligation_diversity_advantage
    (N : ℕ) (hN : 1 ≤ N)
    (p₁ p₂ : ℝ) (hp₁lo : 0 < p₁) (hp₁hi : p₁ < 1)
    (hp₂lo : 0 < p₂) (hp₂hi : p₂ < 1) :
    diverseEventProb N p₁ p₂ = diverseLigationProb N p₁ p₂ ∧
    repetitiveEventProb N p₁ p₂ = repetitiveLigationProb N p₁ p₂ ∧
    1 ≤ ligationAdvantageRatio N p₁ p₂ ∧
      (ligationAdvantageRatio N p₁ p₂ = 1 ↔ N = 1)

end WantedExt.Biology.LigationDiversityAdvantageWanted
