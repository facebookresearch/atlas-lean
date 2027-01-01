/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Sheaves.GermTuples

/-!
# Finite tuples on a prescribed neighborhood

Check the simultaneous representation of two germs and the
empty-tuple case of common restriction.
-/

open CategoryTheory TopologicalSpace Opposite

universe u

variable {X : TopCat.{u}} (P : X.Presheaf Ab.{u}) (x : X)

example (a b : P.stalk x) :
    ∃ (U : Opens X) (h : x ∈ U) (s t : P.obj (op U)),
      P.germ U x h s = a ∧ P.germ U x h t = b := by
  obtain ⟨U, _, h, v, e⟩ := P.exists_le_germ_tuple x
    (fun i : Bool => if i then a else b) (Opens.mem_top x)
  exact ⟨U, h, v true, v false, e true, e false⟩

include P in
example {U V : Opens X} (h : x ∈ U) (k : x ∈ V) :
    ∃ W : Opens X, x ∈ W ∧ W ≤ U ∧ W ≤ V := by
  obtain ⟨W, w, i, j, _⟩ := P.germ_tuple_eq x h k (ι := Empty) Empty.elim Empty.elim
    (fun i => i.elim)
  exact ⟨W, w, leOfHom i, leOfHom j⟩
