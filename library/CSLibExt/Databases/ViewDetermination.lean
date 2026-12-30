/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Databases.PartialLens
public import Mathlib.Logic.Function.Basic

/-!
# View determination for a total lens put

The put takes the original source first and the edited view second.
`PartialLens.ofTotal` takes its put argument in the opposite order.
-/

@[expose] public section

namespace Bidirectional

open PartialLens

variable {S V : Type*}

/-- A total put is view-determining if equal results force equal views,
even when the updates start from different sources.

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*
(Section 3 (ViewDetermination))][fischer2015lenslaws] (not read; unverified) -/
def ViewDetermination (p : S → V → S) : Prop :=
  ∀ s t v w, p s v = p t w → v = w

/-- In Mathlib's `Function.FactorsThrough` formulation, view determination says
that the second projection is constant on each fiber of the uncurried put.
This also holds as an equivalence when the view type is empty. -/
theorem viewDetermination_iff_factorsThrough (p : S → V → S) :
    ViewDetermination p ↔ Function.FactorsThrough Prod.snd (Function.uncurry p) := by
  constructor
  · exact fun h _ _ heq => h _ _ _ _ heq
  · exact fun h s t v w heq => @h (s, v) (t, w) heq

/-- If every source is fixed by some view, view determination is equivalent to the
existence of a unique total getter making the lens well behaved on the whole
source and view types. The put arguments are swapped for `PartialLens.ofTotal`. -/
theorem viewDetermination_iff_existsUnique_get (p : S → V → S)
    (stable : ∀ s, ∃ v, p s v = s) :
    ViewDetermination p ↔
      ∃! get : S → V, (ofTotal get (Function.swap p)).WellBehavedOn Set.univ Set.univ := by
  constructor
  · intro hd
    choose get hget using stable
    refine ⟨get, (ofTotal_wellBehavedOn_iff _ _).mpr ⟨hget, ?_⟩, ?_⟩
    · exact fun v s => hd (p s v) s _ v (hget (p s v))
    · intro other ho
      have hother := ((ofTotal_wellBehavedOn_iff _ _).mp ho).1
      exact funext fun s => hd s s _ _ ((hother s).trans (hget s).symm)
  · rintro ⟨get, h, _⟩ s t v w heq
    have recover := ((ofTotal_wellBehavedOn_iff _ _).mp h).2
    exact (recover v s).symm.trans ((congrArg get heq).trans (recover w t))

end Bidirectional
