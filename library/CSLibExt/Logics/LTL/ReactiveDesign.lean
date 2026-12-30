/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.FragmentBuchi

/-!
# Reactive design specifications in LTL

`Cslib.LTL.reactiveDesignSpecification` builds an implication from environment assumptions
and system guarantees, each given by an initial condition, step constraints and recurrence tests.
-/

@[expose] public section

namespace Cslib.LTL

universe u

/-- **Assume–guarantee specifications for reactive designs.** Let $V$ be a finite set of Boolean
variables. The environment controls the inputs $I \subseteq V$ and the system controls the
remaining variables. A state is the set of variables that are true. A specification is the LTL
implication from the environment condition to the system condition. Each condition conjoins a
propositional initial test, a finite conjunction of $\mathbf{G} B$ for step tests $B$, and a
finite conjunction of $\mathbf{G}\mathbf{F} J$ for propositional recurrence tests $J$. Empty
conjunctions mean truth. Initial and recurrence tests may use all of $V$. A step test is a
Boolean combination of current variables (left summand) and next variables $\mathbf{X}v$
(right summand). Both sides may inspect all current variables. Only inputs may occur under
next in the environment condition; the system condition may use any variable under next.
Finiteness of $V$ restricts the alphabet of the fragment; the translation itself does not
need to enumerate variables.

Source: [N. Piterman, A. Pnueli and Y. Sa'ar, *Synthesis of Reactive(1) Designs*
(VMCAI 2006, author copy, §2.1, PDF pp. 2–3 and §2.2, PDF p. 3)][piterman2006synthesis]
(not read; unverified). -/
def reactiveDesignSpecification {V : Type u} [_finite : Finite V] (inputs : Set V)
    (envInitial : PropFormula V) (envSteps : List (PropFormula (V ⊕ ↥inputs)))
    (envRecurrences : List (PropFormula V)) (sysInitial : PropFormula V)
    (sysSteps : List (PropFormula (V ⊕ V))) (sysRecurrences : List (PropFormula V)) : Formula V :=
  let side {N : Type u} (includeNext : N → V) (initial : PropFormula V)
      (steps : List (PropFormula (V ⊕ N))) (recurrences : List (PropFormula V)) : Formula V :=
    let rec step : PropFormula (V ⊕ N) → Formula V
      | .atom (.inl v) => .atom v
      | .atom (.inr n) => .next (.atom (includeNext n))
      | .top => .top
      | .not p => .not (step p)
      | .and p q => .and (step p) (step q)
    let safety := steps.foldr (fun b rest => Formula.and (step b).always rest) .top
    let justice := recurrences.foldr (fun j rest => Formula.and j.toLTL.eventually.always rest) .top
    .and initial.toLTL (.and safety justice)
  .imp (side Subtype.val envInitial envSteps envRecurrences)
    (side id sysInitial sysSteps sysRecurrences)

end Cslib.LTL
