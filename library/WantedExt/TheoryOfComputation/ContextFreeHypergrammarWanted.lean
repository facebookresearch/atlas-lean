/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.ContextFreeHypergrammar
public import MathlibExt.Computability.Complexity

/-!
# Nonemptiness of `∃*` context-free hypergrammars is in polynomial time

This module states Theorem 15 of Frenkel and Sheinvald (GandALF 2022): the
nonemptiness problem for context-free hypergrammars whose quantification
condition is purely existential is decidable in polynomial time. The model and
the encoded decision problem `cfhgNonempty` are in
`CSLibExt.Computability.Languages.ContextFreeHypergrammar`. The polynomial-time
bound itself is a large construction, so it is left as a `theorem_wanted`.
-/

@[expose] public section

namespace Cslib.ContextFreeHypergrammarWanted

open Cslib.Language.ContextFreeHypergrammar

/-- **Nonemptiness of ∃*-context-free hypergrammars is in polynomial time.**
Nonemptiness of `∃*` context-free hypergrammars is decidable in polynomial
time: the decision problem `cfhgNonempty` lies in `P`.
Source: H. Frenkel and S. Sheinvald, "Realizable and Context-Free
Hyperlanguages", in P. Ganty and D. Della Monica (eds.), Proceedings of the
13th International Symposium on Games, Automata, Logics and Formal Verification
(GandALF 2022), EPTCS 370, 2022, pp. 114-130, doi:10.4204/EPTCS.370.8
(Theorem 15; Definitions 1, 13 and 14 for the semantics; numbering of
arXiv:2209.10306v1). -/
public theorem_wanted exists_star_nonempty_in_P :
  cfhgNonempty ∈ MetaMathlibExt.ComplexityTheory.P

end Cslib.ContextFreeHypergrammarWanted
