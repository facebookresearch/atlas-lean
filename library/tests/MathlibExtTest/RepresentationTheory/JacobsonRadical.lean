/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.JacobsonRadical
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Field.Rat

/-!
# Tests for the simple-module characterization of the radical

We exercise both directions of
`WantedExt.RepresentationTheory.JacobsonRadical.mem_jacobson_iff_forall_smul_eq_zero`.
-/

namespace MathlibExtTest.RepresentationTheory.JacobsonRadical

open WantedExt.RepresentationTheory.JacobsonRadical

/-- Forward direction: an element of every maximal left ideal kills every simple module. -/
example (A : Type) [Ring A] (a : A) (ha : ∀ I : Ideal A, I.IsMaximal → a ∈ I)
    (S : Type) [AddCommGroup S] [Module A S] [IsSimpleModule A S] (x : S) : a • x = 0 :=
  (mem_jacobson_iff_forall_smul_eq_zero.{0, 0} A a).mp ha S x

/-- Reverse direction: an element killing every simple module lies in every maximal
left ideal. -/
example (A : Type) [Ring A] (a : A)
    (h : ∀ (S : Type) [AddCommGroup S] [Module A S] [IsSimpleModule A S], ∀ x : S, a • x = 0)
    (I : Ideal A) (hI : I.IsMaximal) : a ∈ I :=
  (mem_jacobson_iff_forall_smul_eq_zero.{0, 0} A a).mpr h I hI

/-- A concrete consequence: in the field `ℚ` the unit `1` does not annihilate the
simple module `ℚ`, so `1` misses some maximal ideal (namely `⊥`). -/
example : ¬ ∀ I : Ideal ℚ, I.IsMaximal → (1 : ℚ) ∈ I := by
  intro h
  have hS := (mem_jacobson_iff_forall_smul_eq_zero.{0, 0} ℚ 1).mp h ℚ 1
  simp at hS

/-- A concrete consequence: `0` annihilates every simple module, hence lies in every
maximal ideal; the universe parameter `v` is instantiated nontrivially. -/
example (I : Ideal ℚ) (hI : I.IsMaximal) : (0 : ℚ) ∈ I :=
  (mem_jacobson_iff_forall_smul_eq_zero.{0, 1} ℚ 0).mpr (fun _ _ _ _ x => by simp) I hI

end MathlibExtTest.RepresentationTheory.JacobsonRadical
