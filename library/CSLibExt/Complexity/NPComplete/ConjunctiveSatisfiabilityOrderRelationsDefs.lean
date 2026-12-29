/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONJUNCTIVE SATISFIABILITY WITH FUNCTIONS AND INEQUALITIES, `≤` and `>` only: definitions

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO16] CONJUNCTIVE SATISFIABILITY
WITH FUNCTIONS AND INEQUALITIES, comment: remains NP-complete even if `=` and `≠` are not used;
V. R. Pratt, "Two easy theories whose combination is hard", technical report, Massachusetts
Institute of Technology (1977), http://boole.stanford.edu/pub/sefnp.pdf.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.ConjunctiveSatisfiabilityFunctionsInequalitiesDefs

/-!
# CONJUNCTIVE SATISFIABILITY WITH FUNCTIONS AND INEQUALITIES, `≤` and `>` only: definitions

These are the definitions that the `theorem_wanted` statement of
`WantedExt.Complexity.NPComplete.ConjunctiveSatisfiabilityOrderRelationsWanted` uses, moved here
from that module so that its proof can import them from `CSLibExt`.

Garey and Johnson's problem: a set `U` of variables, a set `F` of univariate function symbols,
and a collection `C` of clauses `U * V` where `*` is `≤` or `>` (the comment's restriction: `=`
and `≠` are not used), and each of `U`, `V` is `0`, `1`, `u`, `f(0)`, `f(1)` or `f(u)` for some
`f ∈ F` and `u ∈ U`. QUESTION: is there an assignment of integer values to the variables and to
the terms `f(u)`, `f(0)`, `f(1)` satisfying every clause under the usual interpretation of `≤`
and `>`?

This is the restriction of `ConjunctiveSatisfiabilityFunctionsInequalitiesDefs` (Pratt's
general term syntax, relations `≤`, `>`, `=`, `≠`) to Garey and Johnson's term shapes and to the
relations `≤` and `>`. Terms are that module's node lists; `WellFormed` adds: every constant is
`0` or `1`, written `(1, (0, 0), [])` or `(1, (1, 0), [])` (other ways to write them count as
malformed), every application has exactly one argument, and that argument is a variable or a
constant node (so terms are `0`, `1`, `u`, `f(0)`, `f(1)`, `f(u)`); every clause relation is `0`
(`≤`) or `1` (`>`). The values of the terms `f(t)` come from a function `φ f` on the integers,
so equal arguments give equal values, as in Pratt's combination of the theories of `≤` and of
uninterpreted functions.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO16] CONJUNCTIVE SATISFIABILITY
WITH FUNCTIONS AND INEQUALITIES, comment: remains NP-complete even if `=` and `≠` are not used;
V. R. Pratt, "Two easy theories whose combination is hard", technical report, Massachusetts
Institute of Technology (1977), http://boole.stanford.edu/pub/sefnp.pdf.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveSatisfiabilityOrderRelations

open MetaMathlibExt.Complexity.NPComplete.ConjunctiveSatisfiabilityFunctionsInequalities

/-- The node `t` of the node list `nodes` has one of Garey and Johnson's shapes: a constant node
is `0` or `1`, given by the pair `(0, 0)` or `(1, 0)`, and an application node has exactly one
argument, which is a variable or a constant node. -/
def IsGJTermNode (nodes : List TermNode) (t : TermNode) : Prop :=
  (t.1 = 1 → t.2.1.2 = 0 ∧ t.2.1.1 ≤ 1) ∧
    (t.1 = 2 → t.2.2.length = 1 ∧ ∀ j ∈ t.2.2, (nodes.getD j (0, (0, 0), [])).1 ≤ 1)

/-- Well-formedness of an instance: the general problem's well-formedness, every node has one of
Garey and Johnson's term shapes, with the constants written as `(1, (0, 0), [])` and
`(1, (1, 0), [])`, and every clause uses `≤` (`0`) or `>` (`1`). -/
def WellFormed (i : ConjunctiveSatisfiabilityInstance) : Prop :=
  ConjunctiveSatisfiabilityFunctionsInequalities.WellFormed i ∧
    (∀ t ∈ i.1, IsGJTermNode i.1 t) ∧ ∀ l ∈ i.2, l.1 ≤ 1

open Classical in
/-- CONJUNCTIVE SATISFIABILITY WITH FUNCTIONS AND INEQUALITIES restricted to `≤` and `>`, as a
decision problem over bitstrings. An instance with a constant not written as `(1, (0, 0), [])` or
`(1, (1, 0), [])` is malformed, hence a no-instance. -/
noncomputable def orderRelationsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ConjunctiveSatisfiabilityInstance) x with
  | some i => decide (WellFormed i ∧ ConjunctiveSatisfiabilityFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveSatisfiabilityOrderRelations
