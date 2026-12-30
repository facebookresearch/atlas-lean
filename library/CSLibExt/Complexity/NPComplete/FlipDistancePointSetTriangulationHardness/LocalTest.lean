/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.VertexCode
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Output

/-!
# Membership tests for the protected regions

Enumerate the two ends of a cap and the four corners of a lens to recognize retained
points. The common-region test runs over caps and centers, not all triangulations.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

variable {X : Type} {c : X → Word} {n : X → ℕ} {a b : ∀ x, Vertex (n x)}

/-- Read the endpoint of a row from its Boolean end selector. -/
theorem endIndex (hn : Counts c n) {s : X → Bool} (hs : Checks c (fun x => s x = true)) :
    Counts c (fun x => (endAt (n x) (s x)).val) := by
  apply (hs.count hn.span (num c 0)).congr
  intro x
  dsimp only [endAt]
  split <;> rfl

private theorem capTest (hn : Counts c n) (ha : Indexed c a)
    {u : ∀ x, Fin (n x)} (hu : Counts c (fun x => (u x).val)) :
    Checks c (fun x => InCap (u x) (a x)) := by
  let m (x) := depth (n x) + 2
  unfold InCap
  apply anyFin (hn.depth.add (num _ 2))
  exact (ha.up m).eq (capIndex (u := fun y => u y.1) (i := fun y => y.2) (hn.up m)
    (hu.up m) (index c m))

/-- Test whether two indexed vertices belong to one closed cap or lens. -/
theorem hidden (hn : Counts c n) (ha : Indexed c a) (hb : Indexed c b) :
    Checks c (fun x => Hidden (a x) (b x)) := by
  unfold Hidden
  apply Checks.either
  · apply anyFin hn
    exact (capTest (u := fun y => y.2) (hn.up n) (ha.up n) (index c n)).both
      (capTest (u := fun y => y.2) (hn.up n) (hb.up n) (index c n))
  · let m := pairsCount ∘ n
    apply anyFin hn.pairs
    have he := center (e := fun y => y.2) (hn.up m) (index c m)
    exact (((ha.anchor hn).up m).eq he).both (((hb.anchor hn).up m).eq he)

/-- Test membership in the closed core by enumerating the retained points. -/
theorem keep (hn : Counts c n) (ha : Indexed c a) : Checks c (fun x => Keep none (a x)) := by
  simp only [Keep,reduceCtorEq,false_and,or_false,Corner,corner]
  apply Checks.either
  · apply anyFin hn
    have h := hn.up n
    have left := capIndex (u := fun y => y.2) (i := fun _ => 0) h (index c n) (num _ 0)
    have right := capIndex (u := fun y => y.2) (i := fun y => lastPos (n y.1)) h (index c n)
      (h.depth.add (num _ 1))
    exact ((ha.up n).eq left).either ((ha.up n).eq right)
  · let m := pairsCount ∘ n
    apply anyFin hn.pairs
    apply anyBool
    intro r
    apply anyBool
    intro s
    have h := hn.up m
    exact (ha.up m).eq (rowIndex (e := fun y => y.2) (i := fun y => endAt (n y.1) s) h
      (index c m) r (endIndex (s := fun _ => s) h (fixed _ (s = true))))

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
