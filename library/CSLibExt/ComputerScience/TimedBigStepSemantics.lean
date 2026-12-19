/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.TimedIMP.BigStep

/-!
# Least rule-closed timed big-step semantics

`Cslib.TimedIMP.BigStep.RulesClosed` describes closure under the seven timed execution rules.
`Cslib.TimedIMP.BigStep.least_rule_closed` proves closure of the existing semantics directly from
its constructors, and containment in every closed relation by induction on execution derivations.

## Main results

* `Cslib.TimedIMP.BigStep.least_rule_closed`

## References

M. P. L. Haslbeck and T. Nipkow, "Hoare logics for time bounds: a study in meta theory",
TACAS 2018, Section 2, <https://doi.org/10.1007/978-3-319-89960-2_9>; "Hoare Logics for Time
Bounds", Archive of Formal Proofs, 2018, theory document of February 6, 2026, Sections 1.1,
1.2, 2 and 3.1 (`big_step_t`), <https://www.isa-afp.org/entries/Hoare_Time.html>.
-/

@[expose] public section

namespace Cslib.TimedIMP.BigStep

/-- Closure of an integer-state IMP relation under the seven timed execution rules. -/
structure RulesClosed (R : Cmd → (String → Int) → Nat → (String → Int) → Prop) : Prop where
  skip (s : String → Int) : R .skip s 1 s
  assign (s : String → Int) (x : String) (a : AExp) :
    R (.assign x a) s 1 (Function.update s x (a.eval s))
  seq (c₁ c₂ : Cmd) (s u t : String → Int) (p₁ p₂ : Nat) :
    R c₁ s p₁ u → R c₂ u p₂ t → R (.seq c₁ c₂) s (p₁ + p₂) t
  iteTrue (b : BExp) (c₁ c₂ : Cmd) (s t : String → Int) (p : Nat) :
    b.eval s = true → R c₁ s p t → R (.ite b c₁ c₂) s (p + 1) t
  iteFalse (b : BExp) (c₁ c₂ : Cmd) (s t : String → Int) (p : Nat) :
    b.eval s = false → R c₂ s p t → R (.ite b c₁ c₂) s (p + 1) t
  whileFalse (b : BExp) (c : Cmd) (s : String → Int) :
    b.eval s = false → R (.while b c) s 1 s
  whileTrue (b : BExp) (c : Cmd) (s u t : String → Int) (p₁ p₂ : Nat) :
    b.eval s = true → R c s p₁ u → R (.while b c) u p₂ t →
      R (.while b c) s (1 + p₁ + p₂) t

/-- **Timed big-step semantics of IMP with integer states.** The existing relation
`BigStep c s p t` is closed under the seven timed execution rules and is contained in every
relation closed under those rules. Thus it is the least such relation, describing terminating
execution from `s : String → Int` to `t : String → Int` in `p : Nat` time units.

The imported `AExp`, `BExp`, `Cmd`, `AExp.eval`, and `BExp.eval` fix the language: integer
constants, string variables, addition, multiplication and floor division (`Int.fdiv`, zero
at divisor zero); Boolean constants, negation, conjunction and strict less-than (`BExp.lt`);
skip, assignment, sequence, conditional and while. Skip and assignment cost one unit,
sequence adds costs, each conditional adds one guard unit, a false while guard costs one
unit, and a true while guard costs one plus the body and remaining loop costs.
No universal termination is asserted.

Sources: M. P. L. Haslbeck and T. Nipkow, "Hoare logics for time bounds: a study in meta theory",
TACAS 2018, Section 2, <https://doi.org/10.1007/978-3-319-89960-2_9>; "Hoare Logics for Time
Bounds", Archive of Formal Proofs, 2018, theory document of February 6, 2026, Sections 1.1,
1.2, 2 and 3.1 (`big_step_t`), <https://www.isa-afp.org/entries/Hoare_Time.html>. -/
public theorem least_rule_closed :
    RulesClosed BigStep ∧
      ∀ (Q : Cmd → (String → Int) → Nat → (String → Int) → Prop), RulesClosed Q →
        ∀ (c : Cmd) (s : String → Int) (p : Nat) (t : String → Int),
          BigStep c s p t → Q c s p t
    := by
  constructor
  · exact
      { skip := BigStep.skip
        assign := BigStep.assign
        seq := fun _ _ _ _ _ _ _ => BigStep.seq
        iteTrue := fun _ _ _ _ _ _ => BigStep.iteTrue
        iteFalse := fun _ _ _ _ _ _ => BigStep.iteFalse
        whileFalse := fun _ _ _ => BigStep.whileFalse
        whileTrue := fun _ _ _ _ _ _ _ => BigStep.whileTrue }
  · intro Q hQ c s p t run
    induction run with
    | skip s => exact hQ.skip s
    | assign s x a => exact hQ.assign s x a
    | seq _ _ ihFirst ihSecond =>
      exact hQ.seq _ _ _ _ _ _ _ ihFirst ihSecond
    | iteTrue guard _ ih => exact hQ.iteTrue _ _ _ _ _ _ guard ih
    | iteFalse guard _ ih => exact hQ.iteFalse _ _ _ _ _ _ guard ih
    | whileFalse guard => exact hQ.whileFalse _ _ _ guard
    | whileTrue guard _ _ ihBody ihRest =>
      exact hQ.whileTrue _ _ _ _ _ _ _ guard ihBody ihRest

end Cslib.TimedIMP.BigStep
