/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.SimplePGroup
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Simple modules of a finite p-group: tests -/

open scoped MonoidAlgebra
open WantedExt.RepresentationTheory.AugmentationIdeal (augmentationIdeal)

-- For a simple module, transport the identity action through the group-algebra equivalence.
example (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (G : Type*) [Group G]
    [Finite G] (hG : IsPGroup p G) (V : Type*) [AddCommGroup V] [Module k[G] V]
    [IsSimpleModule k[G] V] (g : G) (v : V) : (MonoidAlgebra.single g 1 : k[G]) • v = v := by
  let _ : Module k[G] k := Module.compHom k (augmentationIdeal G k).val.1
  obtain ⟨hb, -, classify⟩ := SimplePGroup.classification k p G hG
  obtain ⟨e⟩ := classify V
  obtain ⟨c, rfl⟩ := e.surjective v
  rw [← e.map_smul]
  exact congrArg e (hb g c)

-- The field need not be the prime field. Here the group has order two and the field order four.
example :
    let G := Multiplicative (ZMod 2)
    let k := GaloisField 2 2
    letI : Module k[G] k := Module.compHom k (augmentationIdeal G k).val.1
    IsSimpleModule k[G] k := by
  intro G k
  have hG : IsPGroup 2 G := IsPGroup.of_card (n := 1) (by
    simp [G, Nat.card_eq_fintype_card, ZMod.card])
  exact (SimplePGroup.classification.{0, 0, 0} k 2 G hG).2.1

-- The trivial group is also a p-group.
example :
    letI : Module (MonoidAlgebra (ZMod 2) Unit) (ZMod 2) :=
      Module.compHom (ZMod 2) (augmentationIdeal Unit (ZMod 2)).val.1
    IsSimpleModule (MonoidAlgebra (ZMod 2) Unit) (ZMod 2) :=
  (SimplePGroup.classification.{0, 0, 0} (ZMod 2) 2 Unit (IsPGroup.of_subsingleton 2 Unit)).2.1
