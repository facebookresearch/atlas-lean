/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.FiniteProductRings
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.PUnit
import Mathlib.Data.Int.Cast.Lemmas

open ProductRings

-- The second coordinate of (2, 3) differs from the first.
example : let A := fun _ : Fin 2 ↦ ℤ
    let a : Tuples A := fun i ↦ i.val + (2 : ℤ)
    (a + a) 1 = 6 ∧ (a * a) 1 = 9 ∧ (0 : Tuples A) 1 = 0 ∧ (1 : Tuples A) 1 = 1 ∧
      Pi.evalRingHom A 1 a = 3 := by
  intro A a
  exact (rules.{0, 0} A).1 a a 1

-- Distinct factors, one of them the zero ring.
example : let A : Fin 2 → Type := fun i ↦ if i = 0 then ℤ else PUnit
    let inst : ∀ i, CommRing (A i) := fun i ↦ by unfold A; split <;> infer_instance
    ∃! g : ℤ →+* Tuples A, ∀ i, (Pi.evalRingHom A i).comp g = Int.castRingHom (A i) := by
  intro A inst
  exact (rules A).2.1 ℤ (fun i ↦ Int.castRingHom (A i))

-- With no factors the unital homomorphism is still unique and all tuples are zero.
example : let A := fun _ : Fin 0 ↦ ℤ
    (∃! g : ℤ →+* Tuples A, ∀ n, g n = 0) ∧ Subsingleton (Tuples A) ∧
      (0 : Tuples A) = 1 ∧ ∀ x : Tuples A, x = 0 := by
  intro A
  obtain ⟨_, lift, empty⟩ := rules.{0, 0} A
  obtain ⟨g, _, hu⟩ := lift ℤ (fun _ ↦ RingHom.id ℤ)
  have hz := empty rfl
  exact ⟨⟨g, fun n ↦ hz.2.2 (g n), fun f _ ↦ hu f (fun i ↦ Fin.elim0 i)⟩, hz⟩
