/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.OrderedDoubleFactors
public meta import CSLibExt.Computability.Languages.OrderedDoubleFactors

open OrderedDoubles
example : [true,true,false,false] ∉ expression := by
  intro h; exact (accepts_iff _).1 h ⟨[],[],[],rfl⟩
example : [false,false,true,true] ∈ expression := by
  apply (accepts_iff _).2; rintro ⟨u,v,z,e⟩; have h := congrArg List.length e
  simp at h; have : u = [] := List.length_eq_zero_iff.mp (by omega); subst u; cases e
example : [] ∈ expression := by simp [accepts_iff]
