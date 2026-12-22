/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.AlternatingWrapGrammar
public meta import CSLibExt.Computability.Languages.ContextFree.AlternatingWrapGrammar

open AlternatingWrap
#guard (grammar false).rules.card == 4
example : [] ∈ (grammar true).language := (membership _ _).2 ⟨0,rfl⟩
example : [false,true,false,true] ∈ (grammar false).language := (membership _ _).2 ⟨2,rfl⟩
example : [true,false,true,false] ∈ (grammar true).language := (membership _ _).2 ⟨2,rfl⟩
example : [true,false] ∉ (grammar false).language := by
  intro h; obtain ⟨n,e⟩ := (membership _ _).1 h; cases n <;> simp [List.replicate_succ] at e
