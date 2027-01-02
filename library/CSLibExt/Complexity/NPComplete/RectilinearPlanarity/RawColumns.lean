/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.OccurrenceRank
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawArithmetic

/-!
# Polynomial column assignment

Filter all occurrences using a raw comparison with the current
name. Taking the length computes the column, and mapping over
the original gates leaves all polarities unchanged.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

/-- The occurrence list for all the gates is raw polynomial. -/
theorem occurrences_raw : PolyRaw (fun gs : List Gate => gs.flatMap names) := by
  have h : PolyRaw names := PolyRaw.cons (PolyRaw.fst.comp PolyRaw.fst)
    (PolyRaw.cons (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst))
      (PolyRaw.cons (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)))
        (PolyRaw.singleton (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))))))
  exact PolyRaw.listFlatMap (f := fun _ => names) PolyRaw.id (PolyRaw.snd.comp h)

private theorem slot {A : Type} [BitstringEncoding A]
    {l : A → List ℕ} {x : A → Lit} (hl : PolyRaw l) (hx : PolyRaw x) :
    PolyRaw (fun a => (column (l a) (x a).1, (x a).2)) := by
  have h := RawTest.ltNat (PolyRaw.snd (α := A) (β := ℕ)) (PolyRaw.fst.comp (hx.comp PolyRaw.fst))
  have hc := hl.listFlatMap (f := fun a b => if b < (x a).1 then [b] else [])
    (h.branch PolyRaw.snd.singleton PolyRaw.nil)
  refine PolyRaw.pair ((hc.comp PolyRaw.length).congr ?_) (hx.comp PolyRaw.snd)
  intro a
  unfold column
  induction l a with
  | nil => rfl
  | cons b bs ih => by_cases hb : b < (x a).1 <;> simp [hb, ih]

/-- Replacing all names by occurrence ranks runs in raw polynomial time. -/
theorem packGates_raw : PolyRaw packGates := by
  have l := PolyRaw.fst (β := Gate) |>.comp occurrences_raw
  have g := PolyRaw.snd (α := List Gate) (β := Gate)
  refine PolyRaw.listMap (f := fun gs => indexed (gs.flatMap names)) PolyRaw.id ?_
  have t := g.comp PolyRaw.snd
  have u := t.comp PolyRaw.snd
  exact (slot l (g.comp PolyRaw.fst)).pair ((slot l (t.comp PolyRaw.fst)).pair
    ((slot l (u.comp PolyRaw.fst)).pair (slot l (u.comp PolyRaw.snd))))

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
