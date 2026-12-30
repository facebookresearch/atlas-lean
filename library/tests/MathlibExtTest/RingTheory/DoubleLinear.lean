/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic
import MathlibExt.RingTheory.DoubleLinear

open Polynomial DualNumber

example : (X : (ZMod 9)[X]) ^ 2 = (X + C 3) * (X - C 3) :=
  (DoubleLinear.products (3 : ZMod 9) (by decide) (by decide)).2.1

-- In characteristic two the two shifted factors can coincide.
example : ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ i,
    (![X + C ε, X + C ε] : Fin 2 → (DualNumber (ZMod 2))[X]) i = ![X, X] (σ i) := by
  have hne : (ε : DualNumber (ZMod 2)) ≠ 0 := fun h =>
    (one_ne_zero : (1 : ZMod 2) ≠ 0) (congrArg TrivSqZeroExt.snd h)
  have hneg : -(ε : DualNumber (ZMod 2)) = ε := by
    rw [DualNumber.eps, ← TrivSqZeroExt.inr_neg, show -(1 : ZMod 2) = 1 by decide]
  obtain ⟨_, _, _, _, _, _, h⟩ := DoubleLinear.products ε hne eps_pow_two
  rwa [sub_eq_add_neg, ← map_neg, hneg] at h
