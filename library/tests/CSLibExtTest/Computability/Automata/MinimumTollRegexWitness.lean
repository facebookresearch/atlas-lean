/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.MinimumTollRegexWitness
public meta import CSLibExt.Computability.Automata.MinimumTollRegexWitness

open RegexToll RegularExpression
#guard best Bool.toNat (.plus (.char true) (.char false)) == some [false]
#guard best Bool.toNat (.comp (.char true) (.star (.char false))) == some [true]
#guard best Bool.toNat (.comp .zero (.star .zero)) == none
