/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.TheoryOfComputation.PromiseConstraintSatisfaction

@[expose] public section

namespace MetaMathlibExt.Complexity.PCSP

open MetaMathlibExt.Complexity.CSP

/-- **Solutions of the basic integer program for a homomorphism.** Given finite relational data
`I` and `A`, a solution has `0`/`1` variables `x v a` for vertices `v` of `I` and elements `a`
of `A`, and `y r s t` for a relation symbol `r`, a tuple `s` in the corresponding relation of
`I`, and a tuple `t` in the corresponding relation of `A`. They satisfy:

* for every vertex `v`, the sum of `x v a` over `a` is one;
* for every relation tuple `s`, the sum of `y r s t` over target tuples `t` is one;
* for every coordinate `i` and target element `a`, the sum over target tuples with `t[i] = a`
  equals `x (s[i]) a`.

Relation lists are treated as sets when summing over target tuples, so repeated encodings of the
same tuple do not create distinct variables.

Source: [A. Larrauri, *Ineffectiveness for Search and Undecidability of PCSP Meta-Problems*
(§2, (1))][larrauri2026ineffectiveness]. -/
def IsBasicIntegerProgramSolution (I A : FinRelStruct)
    (x : ℕ → ℕ → Fin 2) (y : ℕ → List ℕ → List ℕ → Fin 2) : Prop :=
  (∀ v, v < I.2.1 →
    (∑ a ∈ Finset.range A.2.1, (x v a : ℕ)) = 1) ∧
  (∀ r, r < I.1.length → ∀ s ∈ I.2.2.getD r [],
    (∑ t ∈ (A.2.2.getD r []).toFinset, (y r s t : ℕ)) = 1) ∧
  ∀ r, r < I.1.length → ∀ s ∈ I.2.2.getD r [],
    ∀ i, i < I.1.getD r 0 → ∀ a, a < A.2.1 →
      (∑ t ∈ (A.2.2.getD r []).toFinset.filter (fun t => t.getD i 0 = a),
        (y r s t : ℕ)) = (x (s.getD i 0) a : ℕ)

/-- **Feasibility of the basic integer program.** For well-formed finite relational structures
`I` and `A` over the same signature, the basic integer program has a `0`/`1` solution exactly
when there is a homomorphism `I → A`.

Source: [A. Larrauri, *Ineffectiveness for Search and Undecidability of PCSP Meta-Problems*
(§2, (1))][larrauri2026ineffectiveness]. -/
public theorem_wanted basicIntegerProgramFeasible_iff_homExists
    (I A : FinRelStruct) (_hI : StructWellFormed I) (_hA : TemplateWellFormed A)
    (_hSig : I.1 = A.1) :
    (∃ x y, IsBasicIntegerProgramSolution I A x y) ↔ HomExists I A

end MetaMathlibExt.Complexity.PCSP
