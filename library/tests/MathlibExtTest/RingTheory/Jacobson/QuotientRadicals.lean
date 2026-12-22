/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.Jacobson.Ring
import MathlibExt.RingTheory.Jacobson.QuotientRadicals

set_option autoImplicit false

open Polynomial

/-! A field is Artinian, hence a Jacobson ring, and so is the polynomial ring over it. The test
then holds in every quotient of the polynomial ring, and its nilradical is its Jacobson radical
although the polynomial ring is not Artinian. -/

example (K : Type*) [Field K] (I : Ideal K[X]) :
    Ideal.radical (⊥ : Ideal (K[X] ⧸ I)) = Ring.jacobson (K[X] ⧸ I) :=
  (isJacobsonRing_iff_forall_radical_bot_quotient_eq_ringJacobson K[X]).1.1 inferInstance I

example (K : Type*) [Field K] :
    Ideal.radical (⊥ : Ideal K[X]) = Ring.jacobson K[X] :=
  (isJacobsonRing_iff_forall_radical_bot_quotient_eq_ringJacobson K[X]).2 inferInstance

/-! The converse direction: a ring passing the test on its quotients is Jacobson. -/

example (R : Type*) [CommRing R]
    (h : ∀ I : Ideal R, Ideal.radical (⊥ : Ideal (R ⧸ I)) = Ring.jacobson (R ⧸ I)) :
    IsJacobsonRing R :=
  (isJacobsonRing_iff_forall_radical_bot_quotient_eq_ringJacobson R).1.2 h
