/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.CTLStarSubstitution

/-!
# Replacing a CTL* state subformula by a fresh atom

For any labelled transition system, extend the valuation of CTL* atoms so that a fresh
atom holds exactly where a given state formula holds in the original valuation. Replacing
all occurrences of that state formula preserves satisfaction at every state and on every
infinite state sequence. In particular, this covers all paths of a total Kripke structure;
seriality and validity of the sequence are not needed for the respective equivalences.

## References

* Tim Willemse, *Algorithms for Model Checking (2IW55)*, Lecture 1, “The temporal logics
  CTL*, CTL and LTL: syntax and semantics,” Eindhoven University of Technology, 2008,
  slides 13–14 (PDF pp. 13–15; CTL* grammar and state and path satisfaction clauses).
  https://www.win.tue.nl/%7Etimw/teaching/amc/2008/week1.pdf
-/

public section

namespace Cslib.CTLStar

variable {State Label Atom : Type*} (lts : LTS State Label) (valuation : State → Atom → Prop)
  (ψ : StateFormula Atom)

local notation "extend[" M ", " v ", " θ "]" =>
  fun s a => Option.elim a (StateSat M v θ s) (v s)

mutual

private theorem stateSat_replace (φ : StateFormula Atom) (s : State) :
    StateSat lts valuation φ s ↔
      StateSat lts extend[lts, valuation, ψ] (φ.replaceStateSubformula ψ) s := by
  by_cases h : φ = ψ
  · subst φ
    rw [StateFormula.replaceStateSubformula_self]
    exact Iff.rfl
  rw [StateFormula.replaceStateSubformula_of_ne h]
  cases φ with
  | atom a => exact Iff.rfl
  | top => exact Iff.rfl
  | not θ => exact not_congr (stateSat_replace θ s)
  | and θ χ => exact and_congr (stateSat_replace θ s) (stateSat_replace χ s)
  | «exists» π => simp only [StateSat, pathSat_replace π]
  | «forall» π => simp only [StateSat, pathSat_replace π]
termination_by structural φ

private theorem pathSat_replace (π : PathFormula Atom) (run : ℕ → State) :
    PathSat lts valuation π run ↔
      PathSat lts extend[lts, valuation, ψ] (π.replaceStateSubformula ψ) run := by
  rw [PathFormula.replaceStateSubformula_eq]
  cases π with
  | state φ => exact stateSat_replace φ (run 0)
  | not ρ => exact not_congr (pathSat_replace ρ run)
  | and ρ σ => exact and_congr (pathSat_replace ρ run) (pathSat_replace σ run)
  | next ρ => exact pathSat_replace ρ (Semantics.shiftSeq run 1)
  | «until» ρ σ => simp only [PathSat, pathSat_replace ρ, pathSat_replace σ]
termination_by structural π

end

/-- **Replacing a CTL* state subformula by a fresh atom.** For any labelled transition system
and valuation, adjoin `none` to the atom type, retaining the old valuation on `some a` and making
`none` true at exactly the states satisfying `ψ` in the original model. Replacing every syntactic
occurrence of the state formula `ψ` by `none` preserves satisfaction of every state formula at
every state and of every path formula on every infinite state sequence. The transition system
is unchanged, so this covers every path in a total Kripke structure without requiring totality
or restricting path satisfaction to valid runs. The equivalences also hold if `ψ` does not occur.

The simultaneous induction uses the CTL* grammar and satisfaction clauses of Tim Willemse,
*Algorithms for Model Checking (2IW55)*, Lecture 1, slides 13–14 (PDF pp. 13–15). -/
theorem stateSat_pathSat_replace_state_subformula :
    (∀ φ s, StateSat lts valuation φ s ↔
      StateSat lts extend[lts, valuation, ψ] (φ.replaceStateSubformula ψ) s) ∧
    (∀ π run, PathSat lts valuation π run ↔
      PathSat lts extend[lts, valuation, ψ] (π.replaceStateSubformula ψ) run) :=
  ⟨stateSat_replace lts valuation ψ, pathSat_replace lts valuation ψ⟩

end Cslib.CTLStar
