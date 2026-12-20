/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.ReedSolomonErrorsErasures

open Cslib.CodingTheory.ReedSolomon Polynomial

-- The last admissible mixed radius of a [5,2] code: one erasure and one error.
example {F : Type*} [Field F] [DecidableEq F] (a : Fin 5 ↪ F) (p : F[X]) (hp : p.degree < 2)
    (w : Fin 5 → F) (S : Finset (Fin 5)) (hs : S.card = 4)
    (he : (S.filter fun i ↦ w i ≠ encode a p i).card = 1) :
    decodeWithErasures a 2 S w = some p :=
  decodeWithErasures_eq_some a.injective (by decide) S w p hp (by omega)

-- All values in the erased coordinates may be changed without affecting the result.
example {F : Type*} [Field F] [DecidableEq F] {n k : ℕ} (a : Fin n → F)
    (S : Finset (Fin n)) {v w : Fin n → F} (heq : ∀ i ∈ S, v i = w i) :
    decodeWithErasures a k S v = decodeWithErasures a k S w := by
  have h : v ∘ S.orderEmbOfFin rfl = w ∘ S.orderEmbOfFin rfl :=
    funext fun i ↦ heq _ (S.orderEmbOfFin_mem rfl i)
  simp only [decodeWithErasures, h]
