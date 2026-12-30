/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Curvature

/-! The contradiction applies in particular when all the faces are already ordinary. -/

open Equiv Equiv.Perm MathlibExt.GroupTheory.PeriodicStabilizer

example {G H D C : Type} [Group G] [Group H] [Finite D] [MulAction Gᵐᵒᵖ C]
    {j : Bool → H →* G} {S : Bool → G → G → G → G → Prop} {A : G → ℕ}
    {s : Finset D} {F J : Perm D} {p : D → C} {t : D → Bool} {w : D → G}
    (rules : Rules j S A) (ok : Compatible j S (fun _ (_ : C) => ()))
    (h : Diagram s F J t p (fun _ => ()) w)
    (faces : ∀ a ∈ s, Reads (Tile j S) F t w a) : False := by
  apply Diagram.no_mosaic h rules ok (.inl (fun _ _ _ _ => rfl))
  intro d hd
  obtain ⟨a, l, c, e, sq⟩ := faces d hd
  exact ⟨a, l, c, e, .tile sq⟩
