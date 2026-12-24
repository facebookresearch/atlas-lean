/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain

/-!
# Positive-form PCTL with weak until

`Bound` consists of strict (`gt`) and non-strict (`ge`) lower probability bounds, each with
threshold in the unit interval. `Bound.holds` compares the probability with that threshold.
`StateFormula` and `PathFormula` give the two sorts of syntax; their `satisfies` definitions
interpret them on a labeled discrete-time Markov chain and its infinite paths, respectively.
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.Probabilistic.PositivePCTL

inductive Bound where
  | gt (threshold : Set.Iic (1 : ℝ≥0∞))
  | ge (threshold : Set.Iic (1 : ℝ≥0∞))

def Bound.holds : Bound → ℝ≥0∞ → Prop
  | .gt q, r => q.val < r
  | .ge q, r => q.val ≤ r

universe u

mutual
inductive StateFormula (AP : Type u) where
  | atom (p : AP)
  | negAtom (p : AP)
  | disj (φ χ : StateFormula AP)
  | conj (φ χ : StateFormula AP)
  | prob (bound : Bound) (ψ : PathFormula AP)

inductive PathFormula (AP : Type u) where
  | next (φ : StateFormula AP)
  | until (φ χ : StateFormula AP)
  | weakUntil (φ χ : StateFormula AP)
end

-- Temporal until for two predicates on the positions of a path.
def untilHolds (left right : ℕ → Prop) : Prop :=
  ∃ i, right i ∧ ∀ j < i, left j

variable {S AP : Type*} [Countable S]

mutual
/-- **Positive-form PCTL with weak until on Markov chains.** Interpret the two sorts of
formulas on a labeled countable chain with finite transition support at each state. A state
formula is an atom, a negated atom, a disjunction or conjunction of state formulas, or a lower
probability bound on a path formula. Literals consult the current state's label set, and the
Boolean connectives have their usual meanings. A probability formula compares the path measure
of the satisfying paths from the current state to its threshold in $[0,1]$, strictly or
non-strictly as specified by the bound.

The path formulas are next, strong until and weak until, with state formulas as operands. Next
checks its operand at time one. Strong until requires a time $i$ (possibly zero) when the right
operand holds, with the left operand true at every earlier time. Weak until also allows the left
operand to hold forever. Finite transition support restricts the model class but is not needed
to define satisfaction.

Source: [P. Castro, C. Kilmurray and N. Piterman, *Tractable probabilistic μ-calculus that
expresses probabilistic temporal logics* (§2, pp. 212–213; §3.2, p. 215)
(not read; unverified)][castro2015tractable]. -/
noncomputable def StateFormula.satisfies (D : DTMC S AP)
    (_hfin : ∀ s, (D.transition s).support.Finite) : StateFormula AP → S → Prop
  | .atom p, s => p ∈ D.label s
  | .negAtom p, s => p ∉ D.label s
  | .disj φ χ, s => φ.satisfies D _hfin s ∨ χ.satisfies D _hfin s
  | .conj φ χ, s => φ.satisfies D _hfin s ∧ χ.satisfies D _hfin s
  | .prob bound ψ, s => bound.holds (D.pathMeasure s {π : D.InfinitePath s | ψ.satisfies D _hfin π})

noncomputable def PathFormula.satisfies (D : DTMC S AP)
    (_hfin : ∀ s, (D.transition s).support.Finite) :
    PathFormula AP → {s : S} → D.InfinitePath s → Prop
  | .next φ, _, π => φ.satisfies D _hfin (π.states 1)
  | .until φ χ, _, π =>
    untilHolds (fun i ↦ φ.satisfies D _hfin (π.states i))
      (fun i ↦ χ.satisfies D _hfin (π.states i))
  | .weakUntil φ χ, _, π =>
    untilHolds (fun i ↦ φ.satisfies D _hfin (π.states i))
      (fun i ↦ χ.satisfies D _hfin (π.states i)) ∨ ∀ i, φ.satisfies D _hfin (π.states i)
end

end Cslib.Probabilistic.PositivePCTL
