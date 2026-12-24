/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TranslationWalkLumpability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} {C : Type*} [DecidableEq C] (f : (Fin n → ZMod 2) → C)
    (x y z : Fin n → ZMod 2) (eq : f x = f y) (bad : f (x+z) ≠ f (y+z)) :
    ¬ ∀ p : (Fin n → ZMod 2) → ℝ, (∀ j, 0 ≤ p j) → (∑ j,p j)=1 →
      ∀ u v, f u=f v →
        (fun c => ∑ j,if f (u+j)=c then p j else 0)=(fun c => ∑ j,if f (v+j)=c then p j else 0) :=
  fun all => bad ((translation_walk_lumpability f).1.mp all x y eq z)
