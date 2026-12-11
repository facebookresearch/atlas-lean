/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.NeutralDotInsertionCensus
public meta import CSLibExt.Computability.Languages.ContextFree.NeutralDotInsertionCensus

open DotCensus
#guard (decorate [.U,.D] 2).length == 6
#guard (decorate [] 4).length == 1
#guard (decorate [.U,.D] 1).contains [some .U,none,some .D]
