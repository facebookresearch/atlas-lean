/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.FiniteTreeDictionaryStateMinimum
public meta import CSLibExt.Computability.Languages.FiniteTreeDictionaryStateMinimum

open TreeDict FreeMagma
private def fork : FreeMagma Bool := .mul (.of true) (.of true)
#guard (holes fork).card == 3
#guard plug [(false,.of true)] (.of true) == fork

private def bag := holes (FreeMagma.of false) ∪ holes (FreeMagma.of true)
private def contexts (t : FreeMagma Bool) := (bag.filter (fun p => p.1=t)).image Prod.snd
#guard contexts (.of false) == contexts (.of true)
#guard contexts fork == ∅
