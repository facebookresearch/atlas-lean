/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.RectangleCoverHalving

open MathlibExt.Computability.CommunicationComplexity

-- A single opposite-colour rectangle must miss a whole coordinate side.
open scoped Classical in
example {X Y : Type*} (f : X → Y → Bool) (R B : Rectangle X Y)
    {x : X} {y : Y} (hp : (x, y) ∈ R.points)
    (h₀ : ∀ p ∈ R.points, f p.1 p.2 = false) (h₁ : ∀ p ∈ B.points, f p.1 p.2 = true) :
    ¬(R.1 ∩ B.1).Nonempty ∨ ¬(R.2 ∩ B.2).Nonempty := by
  have h := rectangle_halving_choice f R (fun _ : Unit => B) hp h₀ (fun _ => h₁)
  by_contra! hboth
  simp [hboth.1, hboth.2] at h
