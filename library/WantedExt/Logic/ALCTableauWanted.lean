/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.ALCTableau

public section

namespace Cslib.Logic.Modal.ALC.TableauWanted

universe u v d

/-- **Correctness of the ALC tableau algorithm.** `normalize p true` turns every concept into an
equivalent one in NNF with work at most `8 * conceptSize` (`NormalizationCorrect`). For every
finite set `S` of ABoxes in NNF: no infinite sequence of steps starts at `S`, whatever the rule
order and fresh names; some sequence reaches a terminal set; and every set `T` reachable from `S`
is in NNF, is consistent exactly when `S` is, and, if terminal, has an open ABox exactly when `S`
is consistent. For a concept `C₀` in NNF, `initialConcept C₀ x₀` is in NNF and is consistent
exactly when `C₀` is satisfiable with respect to the empty TBox. The ABox-consistency test is the
case `S = {A}` for an ABox `A` in NNF; an unsatisfiable answer is `¬ Accepts`.

The TBox is empty: these four rules do not implement general-TBox reasoning. Natural-number
individual names supply infinitely many syntactically fresh witnesses; their denotations need
not be distinct. A supplied concept name expands truth and falsity as `P ∨ ¬P` and `P ∧ ¬P`.
Linear work uses the syntax-tree cost model of `normalize`, with unit-cost names.

Baader–Sattler 2001 state termination and correctness for a single start ABox (Lemma 1, p. 8;
§3.2, p. 10), and linear time without a cost model; the general form for every finite set of
ABoxes in negation normal form, and the bound `8 * conceptSize`, are stated here as the target.

Source: F. Baader and U. Sattler, "An overview of tableau algorithms for description logics",
Studia Logica 69(1):5–40 (2001), Section 3, Figure 1 and Definition 3, pp. 7–8, and
Section 3.2, p. 10,
https://lat.inf.tu-dresden.de/research/papers/2001/BaaderSattler-StudiaLogica.pdf. -/
public theorem_wanted tableau_correct (ConceptName : Type u) (Role : Type v) (p : ConceptName) :
    NormalizationCorrect.{u, v, d} (Role := Role) p ∧
    (∀ (S : Branches ConceptName Role), NNFBranches S →
      Acc (fun T S => Step S T) S ∧
      (∃ T, Relation.ReflTransGen Step S T ∧ Terminal T) ∧
      (∀ T, Relation.ReflTransGen Step S T →
        NNFBranches T ∧
        (CollectionConsistent.{u, v, d} T ↔ CollectionConsistent.{u, v, d} S) ∧
        (Terminal T → (Accepts T ↔ CollectionConsistent.{u, v, d} S)))) ∧
    (∀ (C₀ : Concept ConceptName Role) (x₀ : ℕ), IsNNF ConceptName Role C₀ →
      NNFBranches (initialConcept C₀ x₀) ∧
      (CollectionConsistent.{u, v, d} (initialConcept C₀ x₀) ↔
        ConceptSatisfiable.{u, v, d} [] C₀))

end Cslib.Logic.Modal.ALC.TableauWanted
