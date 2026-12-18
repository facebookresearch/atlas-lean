/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Pomset.Automaton
public import CSLibExt.Computability.Automata.Pomset.Grammar
public import CSLibExt.TheoryOfComputation.PomsetLanguagesExistsExpressionOfWellNested
public import CSLibExt.TheoryOfComputation.PomsetLanguagesExistsGrammarOfFinitePa
public import CSLibExt.TheoryOfComputation.PomsetLanguagesExistsFinitePaOfGrammar
public import CSLibExt.TheoryOfComputation.PomsetLanguagesExistsWellNestedOfExpression

/-!
# Correspondences for pomset languages

Kappé, Brunet, Luttik, Silva and Zanasi, *On series-parallel pomset languages: rationality,
context-freeness and automata*, J. Log. Algebr. Methods Program. 103 (2019), 130–153,
Theorems 4.9, 5.23 and 6.1, <https://arxiv.org/abs/1812.03058v2>. All four statements assert
exact equality of languages of pomsets, not equality of sets of linearizations. The Kleene
correspondence concerns structural restrictions; the grammar correspondence instead concerns
finite state sets and imposes no well-nestedness restriction.
-/

public section

namespace Cslib.Pomset

end Cslib.Pomset
