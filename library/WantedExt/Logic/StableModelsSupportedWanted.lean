/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs
public import CSLibExt.Languages.LogicProgramming.NormalProgram.StableModelInstance
public import CSLibExt.Logic.SupportedModels

@[expose] public section

namespace WantedExt.Logic.StableModelsSupportedWanted

open Cslib.LogicProgramming
open MetaMathlibExt.Complexity.NPComplete.StableModelExistence
open MathlibExt.Logic.SupportedModelsWanted

/-- **Stable models are supported models.** Every stable model of a finite ground normal
logic program is a supported model:
it satisfies the program, and each of its atoms is the head of a rule whose positive body
is contained in the model and whose negative body is disjoint from it. Atoms are natural
numbers, and the stable model is a finite set of atoms.

Sources: V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.),
Principles of Knowledge Representation, CSLI Publications, 1996, pp. 69–127,
Propositions 3.2 and 3.3 and Section 3.8, https://www.cs.utexas.edu/~vl/papers/flp.ps;
P. Hitzler, Operator-based semantics for logic programs, TU Dresden lecture notes,
2004/05, Theorems 2.22(i) and 2.25(ii),
https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf. -/
public theorem_wanted isSupportedModel_of_isStableModel
    (P : NormalProgram ℕ) (M : Finset ℕ) :
    IsStableModel P.toStableModelInstance M → IsSupportedModel P (M : Set ℕ)

end WantedExt.Logic.StableModelsSupportedWanted
