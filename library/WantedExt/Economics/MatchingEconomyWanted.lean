/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Order.Monotone.Defs

@[expose] public section

namespace WantedExt.Economics.MatchingEconomy

/-- The searching worker's reservation wage, with `V` excluding the current wage. -/
noncomputable def workerReservationWage {S : Type*} (U V : S → ℝ) (s : S) : ℝ :=
  U s - V s

/-- The employer's reservation wage. -/
def employerReservationWage {S : Type*} (J : S → ℝ) (s : S) : ℝ :=
  J s

/-- The closed interval of wages acceptable to both parties. -/
noncomputable def bargainingSet {S : Type*} (U V J : S → ℝ) (s : S) : Set ℝ :=
  Set.Icc (workerReservationWage U V s) (employerReservationWage J s)

/-- The three predicates specifying a matching economy. -/
structure EconomyPredicates (S : Type*) where
  /-- Value solutions, with arguments in the order `w`, `U`, `V`, `J`, `x`. -/
  isValueSolution : (S → ℝ) → (S → ℝ) → (S → ℝ) → (S → ℝ) → (S → ℝ) → Prop
  /-- Equilibrium state-contingent wage rules. -/
  isEquilibrium : (S → ℝ) → Prop
  /-- Solutions of the zero-wage job-value equation. -/
  isZeroWageJobValue : (S → ℝ) → Prop

/-- **Matching economy with a bargaining set.** Construct the value-solution,
equilibrium-wage, and zero-wage-job-value predicates for a finite, nonempty state
space with a row-stochastic transition matrix `π`, real productivity `z`, search
income `searchIncome` (Hall's `λ`), vacancy cost `k > 0`, and separation and discount probabilities
`δ, β ∈ (0, 1)`.

On positive tightness, `φ` is weakly increasing, `ρ` is weakly decreasing, and
`ρ t = φ t / t`. Solutions use `x s > 0` and matching probabilities in `[0, 1]`
in each state. Positive tightness is an explicit domain convention for the
vacancies-to-unemployment ratio; no value of the quotient at zero is specified.
Finiteness, nonemptiness, stochastic normalization, and probability bounds are
made explicit. Productivity, income, wages, and values are real-valued.

The four value and free-entry equations use current-state matching probabilities
and next-state wages and values. A wage rule is an equilibrium exactly when some
`U, V, J, x` solve these equations and its wage lies in the closed bargaining
interval `[U s - V s, J s]` at every state. The zero-wage job-value predicate is
specified by its separate value equation.

Source: R. E. Hall, "Employment fluctuations with equilibrium wage stickiness",
American Economic Review 95(1):50–65 (2005),
https://doi.org/10.1257/0002828053828482, typeset journal article, Section I,
matching and separations, equations (2)–(8), the equilibrium wage-rule definition,
and equation (10). -/
public def_wanted matchingEconomy
    (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S]
    (π : Matrix S S ℝ) (hπ : π ∈ Matrix.rowStochastic ℝ S)
    (z : S → ℝ) (φ ρ : ℝ → ℝ) (δ searchIncome k β : ℝ)
    (hφ : MonotoneOn φ (Set.Ioi 0))
    (hρ : AntitoneOn ρ (Set.Ioi 0))
    (hmatching : ∀ t : ℝ, 0 < t → ρ t = φ t / t)
    (hδ : δ ∈ Set.Ioo 0 1) (hk : 0 < k) (hβ : β ∈ Set.Ioo 0 1) :
    {E : EconomyPredicates S //
      (∀ w U V J x : S → ℝ,
        E.isValueSolution w U V J x ↔
          ∀ s : S,
            0 < x s ∧ φ (x s) ∈ Set.Icc 0 1 ∧ ρ (x s) ∈ Set.Icc 0 1 ∧
            U s = searchIncome + β * ∑ s' : S, π s s' *
              (φ (x s) * (w s' + V s') + (1 - φ (x s)) * U s') ∧
            V s = β * ∑ s' : S, π s s' *
              ((1 - δ) * (w s' + V s') + δ * U s') ∧
            J s = z s + β * (1 - δ) * ∑ s' : S, π s s' * (J s' - w s') ∧
            0 = -k + β * ρ (x s) * ∑ s' : S, π s s' * (J s' - w s')) ∧
      (∀ w : S → ℝ,
        E.isEquilibrium w ↔
          ∃ U V J x : S → ℝ,
            E.isValueSolution w U V J x ∧
              ∀ s : S, w s ∈ bargainingSet U V J s) ∧
      (∀ Jtilde : S → ℝ,
        E.isZeroWageJobValue Jtilde ↔
          ∀ s : S,
            Jtilde s = z s + β * (1 - δ) * ∑ s' : S, π s s' * Jtilde s')}

end WantedExt.Economics.MatchingEconomy
