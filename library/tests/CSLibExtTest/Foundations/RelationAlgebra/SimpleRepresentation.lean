/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.RelationAlgebra.SimpleRepresentation

open Cslib Cslib.RelationAlgebra
open scoped Cslib.RelationAlgebra

-- The full algebra on a two-point base is simple and has the expected finite representation.
example : IsSimple (SetRel Bool Bool) ∧ RepresentableOnFiniteBase (SetRel Bool Bool) :=
  ⟨setRel_isSimple Bool, ⟨Bool, inferInstance, ⟨false⟩, RelationAlgebraHom.id _, fun _ _ h ↦ h⟩⟩

-- The trivial algebra on the empty base does not count as simple.
example : ¬ IsSimple (SetRel Empty Empty) := by
  intro h
  obtain ⟨a, b, hab⟩ := h.1.exists_pair_ne
  apply hab
  ext ⟨x, _⟩
  exact x.elim

-- Even the trivial algebra's identity hom is not a representation on an empty base.
example : ¬ RepresentableOn (SetRel Empty Empty) Empty :=
  fun h ↦ h.1.elim Empty.elim
