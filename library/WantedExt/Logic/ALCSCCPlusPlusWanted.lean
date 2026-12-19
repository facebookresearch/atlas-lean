/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.ALCSCCPlusPlus

/-!
# A role determined by two ALCSCC++ equivalences
-/

namespace Cslib.Logic.Modal.ALCSCCPlusPlusWanted

/-- Fix finite sets of concept and role names in ALCSCC++ without inverse roles. Let $A,B$ be
possibly equal concept names and $r$ a role name. In any interpretation $I$ with finite nonempty
domain and arbitrary individual denotations, suppose $A$ has the same extension as each of
$\mathrm{sat}(0 < |r|)$ and $\mathrm{sat}(r = B)$. At a domain element $d$, the first constraint
says that the set of $r$-successors of $d$ is nonempty; the second says it equals the whole
extension $B^I$. Then the relation $r^I$ is the Cartesian product $A^I \times B^I$.

Source: [F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, *Concrete Domains Meet Expressive
Cardinality Restrictions in Description Logics (Extended Version)* (arXiv:2505.21103v1, Appendix
C.1, p. 27, first paragraph of the proof of Lemma 11)][baader2025concrete]. The authors prove
this step in models of their multiplication TBox in ALCSCC++ with a concrete domain. This
statement isolates the two equivalences used in that step, with no features or further TBox
axioms, using the semantics of [F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and
Query Answering in Description Logics with Global and Local Cardinality Constraints* (ECAI 2020,
§2, Definition 1, p. 617)][baader2020cardinalityECAI]. -/
public theorem_wanted role_eq_prod_of_sat_equivalences
    {ConceptName RoleName Individual : Type} [finiteConcepts : Finite ConceptName]
    [finiteRoles : Finite RoleName] (I : FiniteInterpretation ConceptName RoleName Individual)
    (A B : ConceptName) (r : RoleName) :
    let S := semantics ConceptName RoleName false
    let rVar : RoleTerm RoleName false ⊕ ExtendedConcept ConceptName RoleName false :=
      .inl (.forward r)
    let a := S.extension I (.alc (.atom A))
    let b := S.extension I (.alc (.atom B))
    a = S.extension I (.sat (.atom (.lt (.constant 0) (.card (.var rVar))))) →
    a = S.extension I (.sat (.atom (.setEq (.var rVar) (.var (.inr (.alc (.atom B))))))) →
    {p : I.base.Domain × I.base.Domain | p.2 ∈ S.substitution I p.1 rVar} = a ×ˢ b

end Cslib.Logic.Modal.ALCSCCPlusPlusWanted
