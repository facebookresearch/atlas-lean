/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.ParityOrTwoZeros
public meta import CSLibExt.Computability.Automata.ParityOrTwoZeros

open ParityOrTwo
example : [false,false] ∈ nfa.accepts := by rw [classification.1,classification.2.1]; decide
example : [false,false,false,true] ∈ nfa.accepts := by rw [classification.1,classification.2.1]; decide
example : [true,true] ∉ nfa.accepts := by rw [classification.1,classification.2.1]; decide
#guard dfa.eval [false,false,false,false,true,true] == (false,3)
