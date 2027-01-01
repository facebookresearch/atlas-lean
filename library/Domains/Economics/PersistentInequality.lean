/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import MathlibExt.Analysis.SpecificLimits.DiscountedSum

/-!
# Steady states of an economy where parents finance their children's training

Mookherjee and Ray's model of persistent inequality with missing credit markets. A continuum of
dynasties, indexed by the unit interval, values consumption streams by discounted utility. Each
person has a profession in a compact set `H` of Euclidean space, and population distributions are
finite Borel measures on `H`. A closed convex cone `T` of triples `(λ, c, λ')` describes the
technology: the current population distribution, the net output of the single good, and the
supply of trained professionals for the next period. Firms maximize profit at wages `w` and
training costs `x`; each dynasty chooses professions and consumption, paying for its children's
training out of current wages without borrowing. An equilibrium adds market clearing, and a
steady state is an equilibrium that is constant over time.

## Main definitions

* `Economy`, `Economy.Assumptions`: utility, discount factor and technology, with the source's
  assumptions.
* `Economy.IsProfitMaximizing`, `Economy.IsOptimalPlan`: the firms' and the dynasties' problems.
* `Economy.IsEquilibrium`, `Economy.IsSteadyState`: equilibria and steady states.
* `AreDistinct`, `IsDominated`: distinct and dominated professions at given prices.

## References

* [D. Mookherjee and D. Ray, *Persistent Inequality* (§2, §3.1, Appendix)][mookherjee2003persistent]
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal

namespace Domains.Economics.PersistentInequality

variable {d : ℕ}

/-- An economy where parents finance their children's training, with professions in a set `H` of
`d`-dimensional Euclidean space: a one-period utility `u` of consumption of the single good, a
discount factor `δ`, and a technology `T`, a set of triples `(λ, c, λ')` of a current population
distribution `λ` (a finite measure on `H`), a net output `c` of the good, and a supply `λ'` of
trained professionals for the next period (a finite measure on `H`).

Source: [D. Mookherjee and D. Ray, *Persistent Inequality*
(§2.1–2.2)][mookherjee2003persistent]. -/
structure Economy (H : Set (EuclideanSpace ℝ (Fin d))) where
  /-- The one-period utility of consumption. -/
  u : ℝ → ℝ
  /-- The discount factor. -/
  δ : ℝ
  /-- The technology. -/
  T : Set (FiniteMeasure H × ℝ × FiniteMeasure H)

namespace Economy

variable {H : Set (EuclideanSpace ℝ (Fin d))}

/-- The assumptions of the source on an economy: the set of professions `H` is compact; the
utility `u` is increasing, smooth and strictly concave on the nonnegative consumption levels; the
discount factor lies in `(0, 1)`; the
technology `T` is a convex cone (closed under addition and under multiplication by nonnegative
scalars), closed for the product of the topology of weak convergence of finite measures and the
usual topology of the real line; and at least one profession `h₀` requires no training: any
number of professionals of `h₀` can be supplied with no inputs and no output. The source states
the last assumption in words; it is read here as membership of `(0, 0, m • δ_{h₀})` in `T` for
every `m ≥ 0`.

Source: [D. Mookherjee and D. Ray, *Persistent Inequality*
(§2.1–2.2)][mookherjee2003persistent]. -/
def Assumptions (E : Economy H) : Prop :=
  IsCompact H ∧ MonotoneOn E.u (Set.Ici 0) ∧ ContDiffOn ℝ ∞ E.u (Set.Ici 0) ∧
    StrictConcaveOn ℝ (Set.Ici 0) E.u ∧
    E.δ ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ z ∈ E.T, ∀ z' ∈ E.T, z + z' ∈ E.T) ∧
    (∀ z ∈ E.T, ∀ r : ℝ≥0, (r • z.1, (r : ℝ) * z.2.1, r • z.2.2) ∈ E.T) ∧
    IsClosed E.T ∧
    ∃ h₀ : H, ∀ m : ℝ≥0, ((0 : FiniteMeasure H), (0 : ℝ), m • (diracProba h₀).toFiniteMeasure) ∈ E.T

/-- The profit `c + x λ' - w λ` of a technology triple `z = (λ, c, λ')` at wages `w` and training
costs `x`, the good being the numeraire: the net output, plus the training revenue `∫ x dλ'`,
minus the wage bill `∫ w dλ`. The integrals are Bochner integrals, `0` for a non-integrable
function; at the bounded measurable prices of an equilibrium they are the usual ones.

Source: [D. Mookherjee and D. Ray, *Persistent Inequality*
(§2.3, (2))][mookherjee2003persistent]. -/
noncomputable def profit (w x : H → ℝ) (z : FiniteMeasure H × ℝ × FiniteMeasure H) : ℝ :=
  z.2.1 + ∫ h, x h ∂(z.2.2 : Measure H) - ∫ h, w h ∂(z.1 : Measure H)

/-- The technology triple `z` solves the firms' problem at wages `w` and training costs `x`: it
belongs to the technology and has the largest profit `c + x λ' - w λ` among its triples.

Source: [D. Mookherjee and D. Ray, *Persistent Inequality*
(§2.3, (2))][mookherjee2003persistent]. -/
def IsProfitMaximizing (E : Economy H) (w x : H → ℝ)
    (z : FiniteMeasure H × ℝ × FiniteMeasure H) : Prop :=
  z ∈ E.T ∧ ∀ z' ∈ E.T, profit w x z' ≤ profit w x z

/-- A plan of professions `h` and consumption `c` of a dynasty whose initial profession is `h₀`,
at the wage and training-cost sequences `w` and `x`, is feasible when it starts at `h₀` and at
every date consumption is nonnegative and the wage of the current profession pays for consumption
and for the training of the next generation: `w s (h s) = c s + x s (h (s + 1))`. There is no
borrowing: training is paid for out of the current wage. The source leaves the nonnegativity of
consumption implicit and uses it in its proof of Proposition 1.

Source: [D. Mookherjee and D. Ray, *Persistent Inequality*
(§2.3, (4)–(5))][mookherjee2003persistent]. -/
def IsFeasiblePlan (w x : ℕ → H → ℝ) (h₀ : H) (h : ℕ → H) (c : ℕ → ℝ) : Prop :=
  h 0 = h₀ ∧ ∀ s, 0 ≤ c s ∧ w s (h s) = c s + x s (h (s + 1))

/-- A feasible plan of professions `h` and consumption `c` of a dynasty with initial profession
`h₀` is optimal when no feasible plan has a larger discounted utility `∑ s, δ ^ s * u (c s)`. The
discounted utility is the real infinite sum, `0` when the series does not converge; the comparison
is meant where the series converge, as every feasible plan's does at the bounded prices of an
equilibrium under `E.Assumptions` (in particular a utility that is continuous on nonnegative
consumption and `0 < δ < 1`).

Source: [D. Mookherjee and D. Ray, *Persistent Inequality*
(§2.3, (3)–(5))][mookherjee2003persistent]. -/
def IsOptimalPlan (E : Economy H) (w x : ℕ → H → ℝ) (h₀ : H) (h : ℕ → H) (c : ℕ → ℝ) : Prop :=
  IsFeasiblePlan w x h₀ h c ∧
    ∀ h' c', IsFeasiblePlan w x h₀ h' c' →
      MathlibExt.DiscountedSum.discountedValue E.δ (fun s => E.u (c' s)) ≤
        MathlibExt.DiscountedSum.discountedValue E.δ (fun s => E.u (c s))

/-- An equilibrium from the initial population distribution `pop₀`: population distributions `pop`,
aggregate consumption `c`, wages `w` and training costs `x` at every date such that `pop 0 = pop₀`,
firms maximize profit at every date with the triple `(pop t, c t, pop (t + 1))`, and the dynasties,
indexed by the unit interval, have optimal plans whose consumption sums to `c t` and whose
professions have distribution `pop t` at every date: the `pop t`-measure of every Borel set of
professions is the measure of the set of dynasties in it.

The source leaves the regularity of prices and individual choices implicit. Here prices are
measurable and bounded uniformly over dates, so that wage bills and training revenues are
integrals of bounded functions and, under `E.Assumptions` (in particular a utility that is
continuous on nonnegative consumption and `0 < δ < 1`), every feasible plan has a convergent
discounted utility; and each date's individual consumption is integrable. `IsEquilibrium` does not
itself require `E.Assumptions`: with `δ = 1` and `u = 1` the series diverges at bounded prices.

Source: [D. Mookherjee and D. Ray, *Persistent Inequality*
(§2.4, (6)–(7))][mookherjee2003persistent]. -/
structure IsEquilibrium (E : Economy H) (pop₀ : FiniteMeasure H) (pop : ℕ → FiniteMeasure H)
    (c : ℕ → ℝ) (w x : ℕ → H → ℝ) : Prop where
  initial : pop 0 = pop₀
  measurable : ∀ t, Measurable (w t) ∧ Measurable (x t)
  bounded : ∃ B, ∀ t h, |w t h| ≤ B ∧ |x t h| ≤ B
  firms : ∀ t, E.IsProfitMaximizing (w t) (x t) (pop t, c t, pop (t + 1))
  dynasties : ∃ (hp : unitInterval → ℕ → H) (cp : unitInterval → ℕ → ℝ),
    (∀ i, E.IsOptimalPlan w x (hp i 0) (hp i) (cp i)) ∧
    (∀ t, Integrable (fun i => cp i t) ∧ c t = ∫ i, cp i t) ∧
    ∀ t (B : Set H), MeasurableSet B → (pop t : Measure H) B = volume {i | hp i t ∈ B}

/-- A steady state `(pop, c, w, x)`: an equilibrium from `pop` whose population distribution,
aggregate consumption, wages and training costs are `pop`, `c`, `w` and `x` at every date.

Source: [D. Mookherjee and D. Ray, *Persistent Inequality*
(§2.4)][mookherjee2003persistent]. -/
def IsSteadyState (E : Economy H) (pop : FiniteMeasure H) (c : ℝ) (w x : H → ℝ) : Prop :=
  E.IsEquilibrium pop (fun _ => pop) (fun _ => c) (fun _ => w) (fun _ => x)

end Economy

/-- Two professions are distinct at the training costs `x` (those of a steady state) when their
training costs differ.

Source: [D. Mookherjee and D. Ray, *Persistent Inequality*
(§3.1)][mookherjee2003persistent]. -/
def AreDistinct {H : Set (EuclideanSpace ℝ (Fin d))} (x : H → ℝ) (h h' : H) : Prop :=
  x h ≠ x h'

/-- A profession `h` is dominated at the wages `w` and training costs `x` (those of a steady
state) when some profession `g` has `x g ≤ x h` and `w g ≥ w h`, with at least one of these
inequalities strict.

Source: [D. Mookherjee and D. Ray, *Persistent Inequality*
(Appendix, proof of Proposition 1)][mookherjee2003persistent]. -/
def IsDominated {H : Set (EuclideanSpace ℝ (Fin d))} (w x : H → ℝ) (h : H) : Prop :=
  ∃ g, x g ≤ x h ∧ w h ≤ w g ∧ (x g < x h ∨ w h < w g)

end Domains.Economics.PersistentInequality
