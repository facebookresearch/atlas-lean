/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.SemanticTableau

/-!
# Hintikka sets for propositional semantic tableaux

A Hintikka set is a set of propositional formulas that contains no complementary pair of
propositional variables, neither $\bot$ nor $\neg\top$, and that is closed under removing a
double negation, under both components of its conjunctive (alpha) formulas and under one
component of each of its disjunctive (beta) formulas. The alpha and beta formulas and their
components are those of the rule table `Cslib.Logic.PL.Tableau.propositionalTableau`.

## Main definitions

* `Cslib.Logic.PL.Tableau.IsHintikkaSet`: the Hintikka sets.

## Implementation notes

The alpha and beta rows of `propositionalTableau` are the source's classification of formulas
(`propositionalTableau_rule_eq_some_iff`), so the alpha and beta conditions read the components
off the table. The condition on double negations is not closure under the table's unary rules,
which also expand $\neg\top$ to $\bot$ and $\neg\bot$ to $\top$: a Hintikka set contains no
$\neg\top$, and may contain $\neg\bot$ without $\top$, as in the source.

## References

- Uwe Waldmann, *Automated Reasoning I*, Max Planck Institute for Informatics, winter term
  2019/2020, §3.18, pp. 95 and 98, https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf.
-/

@[expose] public section

namespace Cslib.Logic.PL.Tableau

variable {Atom : Type*}

/-- **Hintikka set.** A set $H$ of propositional formulas is a Hintikka set if

1. there is no propositional variable $P$ with $P \in H$ and $\neg P \in H$;
2. $\bot \notin H$ and $\neg\top \notin H$;
3. if $\neg\neg F \in H$, then $F \in H$;
4. if $\alpha \in H$, then $\alpha_1 \in H$ and $\alpha_2 \in H$;
5. if $\beta \in H$, then $\beta_1 \in H$ or $\beta_2 \in H$,

where the formulas $\alpha$ and $\beta$ are those to which the rule table of
`propositionalTableau` assigns an alpha rule with conclusions $\alpha_1, \alpha_2$, or a beta
rule with conclusions $\beta_1, \beta_2$.

Source: Uwe Waldmann, *Automated Reasoning I*, Max Planck Institute for Informatics, winter term
2019/2020, §3.18, pp. 95 and 98, https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf. -/
structure IsHintikkaSet (H : Set (Formula Atom)) : Prop where
  /-- **No complementary variables.** No propositional variable occurs with its negation. -/
  atom_neg_not_mem : ∀ a, Formula.atom a ∈ H → Formula.neg (Formula.atom a) ∉ H
  /-- **No falsum.** The formula $\bot$ is not in the set. -/
  bot_not_mem : Formula.bot ∉ H
  /-- **No negated truth.** The formula $\neg\top$ is not in the set. -/
  neg_top_not_mem : Formula.neg Formula.top ∉ H
  /-- **Double negations.** If $\neg\neg F$ is in the set, so is $F$. -/
  mem_of_neg_neg_mem : ∀ F, Formula.neg (Formula.neg F) ∈ H → F ∈ H
  /-- **Alpha formulas.** Both components of an alpha formula in the set are in the set. -/
  alpha : ∀ F G₁ G₂, F ∈ H → (propositionalTableau Atom).rule F = some (.alpha G₁ G₂) →
    G₁ ∈ H ∧ G₂ ∈ H
  /-- **Beta formulas.** One component of a beta formula in the set is in the set. -/
  beta : ∀ F G₁ G₂, F ∈ H → (propositionalTableau Atom).rule F = some (.beta G₁ G₂) →
    G₁ ∈ H ∨ G₂ ∈ H

end Cslib.Logic.PL.Tableau
