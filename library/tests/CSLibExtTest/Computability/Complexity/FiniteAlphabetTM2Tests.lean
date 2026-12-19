/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.FiniteAlphabetTM2

/-!
# Finite-alphabet TM2 checks

Mathlib's identity machine on `List Bool`, whose single stack alphabet is `Bool`, is a member.
-/

@[expose] public section

namespace Cslib.Complexity.FiniteAlphabetTM2Tests

open Cslib.Complexity

noncomputable example :
    FiniteAlphabetTM2ComputableInPolyTime (id : List Bool → List Bool) id id :=
  ⟨Turing.idComputableInPolyTime id, fun _ => (inferInstance : Finite Bool)⟩

example : Nonempty
    (FiniteAlphabetTM2ComputableInPolyTime (id : List Bool → List Bool) id id) :=
  ⟨⟨Turing.idComputableInPolyTime id, fun _ => (inferInstance : Finite Bool)⟩⟩

end Cslib.Complexity.FiniteAlphabetTM2Tests
