/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.SampledNfaStartPoolSieve
public meta import CSLibExt.Computability.Automata.SampledNfaStartPoolSieve

open StartSieve
private def M : NFA Bool Bool := ⟨fun q _ => {q},{false},{true}⟩
example : Pass M {false,true} [] := M.nil_mem_acceptsFrom.2 ⟨true,by simp [M]⟩
example : ¬Pass M {false} [] := by simp [Pass,NFA.nil_mem_acceptsFrom,M]
example : safe M Finset.univ {[]}={false} := by
  classical
  ext q; cases q <;> simp [safe,Pass,M]
