/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiniteTransferIntersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
variable {k : Type} [Field k] {U X Y : SmoothScheme k} (g : Generator U X) (h : Generator X Y)

example : IsFinite (finite_correspondence_intersection k U X Y g h).projection.map :=
  inferInstance

example (z : irreducibleComponents (compositionScheme g h)) :
    (((finite_correspondence_intersection k U X Y g h).image z).support : Set _) =
      closure {((finite_correspondence_intersection k U X Y g h).projection.map
        z.2.1.genericPoint)} :=
  (finite_correspondence_intersection k U X Y g h).image_eq z

example (z : irreducibleComponents (compositionScheme g h)) :
    let i := leftInclusion (Y := Y) g
    let j := rightInclusion (U := U) h
    let t := z.2.1.genericPoint
    let T := fun n ↦ ((Tor (ModuleCat.{0} (intersectionRing i j t)) n).obj
      (intersectionLeft i j t)).obj (intersectionRight i j t)
    (∀ n, Module.length (intersectionRing i j t) (T n) ≠ ⊤) ∧
      ∃ b, ∀ n ≥ b, IsZero (T n) := by
  let D := (finite_correspondence_intersection k U X Y g h).tor z
  exact ⟨D.finite, D.bound, D.vanishes⟩
