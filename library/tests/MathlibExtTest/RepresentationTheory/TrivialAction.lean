/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.TrivialAction
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-! # The trivial action over rings with zero divisors and over the zero ring -/

open MonoidAlgebra TrivialAction
open WantedExt.RepresentationTheory.AugmentationIdeal (augmentationIdeal)

-- Over Z/4 the difference of the two group basis elements is nonzero and annihilates the
-- trivial module. Neither a field nor cancellation in the coefficient ring is needed.
example :
    let G := Multiplicative (ZMod 2)
    let e := (finiteGroupAlgebraBasis (ZMod 4) G).1
    let g : G := Multiplicative.ofAdd 1
    let I := (augmentationIdeal G (ZMod 4)).val.2
    e g - e 1 ≠ 0 ∧ e g - e 1 ∈ I ∧ e g ∉ I := by
  intro G e g I
  let _ : Module (MonoidAlgebra (ZMod 4) G) (ZMod 4) :=
    Module.compHom (ZMod 4) (augmentationIdeal G (ZMod 4)).val.1
  obtain ⟨-, hb, hm, -⟩ := criterion G (ZMod 4)
  have he (h : G) (r : ZMod 4) : e h • r = r := hb h r
  have : Nontrivial (ZMod 4) := ZMod.nontrivial_iff.mpr (by decide)
  have hg : g ≠ 1 := by
    change (1 : ZMod 2) ≠ 0
    decide
  refine ⟨sub_ne_zero.mpr (e.injective.ne hg), (hm _).mpr ?_, ?_⟩
  · intro r
    rw [sub_smul, he, he, sub_self]
  · intro h
    exact one_ne_zero ((he g 1).symm.trans ((hm _).mp h 1))

-- Over the zero ring the whole group algebra annihilates the trivial module.
example (G : Type*) [Group G] [Finite G] : (augmentationIdeal G (ZMod 1)).val.2 = ⊤ := by
  let _ : Module (MonoidAlgebra (ZMod 1) G) (ZMod 1) :=
    Module.compHom (ZMod 1) (augmentationIdeal G (ZMod 1)).val.1
  rw [(criterion G (ZMod 1)).2.2.2, Module.annihilator_eq_top_iff]
  exact ZMod.subsingleton_iff.mpr rfl
