/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawArithmetic
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.PlacedEdges

/-!
# Polynomial verification of placed edges

Check coverage on the zipped list, then compare every pair of
rows using their labels and four coordinate corners.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

namespace RawTest

variable {A : Type} [BitstringEncoding A] {r t : A → Row}

/-- Check nondegeneracy and axis alignment of a raw polynomial row. -/
theorem axis (hr : PolyRaw r) : RawTest (fun a => Axis (r a).2.1 (r a).2.2) := by
  have x := (hr.comp PolyRaw.snd).comp PolyRaw.fst
  have y := (hr.comp PolyRaw.snd).comp PolyRaw.snd
  exact (eqPair x y).neg.both ((eqNat (x.comp PolyRaw.fst) (y.comp PolyRaw.fst)).either
    (eqNat (x.comp PolyRaw.snd) (y.comp PolyRaw.snd)))

/-- Check both consistency and intersection for two raw polynomial rows. -/
theorem rows (hr : PolyRaw r) (ht : PolyRaw t) :
    RawTest (fun a => Consistent (r a) (t a) ∧ Intersections (r a) (t a)) := by
  have a := (hr.comp PolyRaw.fst).comp PolyRaw.fst
  have b := (hr.comp PolyRaw.fst).comp PolyRaw.snd
  have c := (ht.comp PolyRaw.fst).comp PolyRaw.fst
  have d := (ht.comp PolyRaw.fst).comp PolyRaw.snd
  have x := (hr.comp PolyRaw.snd).comp PolyRaw.fst
  have y := (hr.comp PolyRaw.snd).comp PolyRaw.snd
  have z := (ht.comp PolyRaw.snd).comp PolyRaw.fst
  have w := (ht.comp PolyRaw.snd).comp PolyRaw.snd
  have ac := eqNat a c
  have ad := eqNat a d
  have bc := eqNat b c
  have bd := eqNat b d
  have l := upper (lower x y) (lower z w)
  have u := lower (upper x y) (upper z w)
  refine both ?_ ?_
  · exact (ac.imp (eqPair x z)).both ((ad.imp (eqPair x w)).both
      ((bc.imp (eqPair y z)).both (bd.imp (eqPair y w))))
  · simp only [Intersections, ne_eq, Sym2.eq_iff]
    exact ((ac.both bd).either (ad.both bc)).neg.imp
      ((lePair l u).imp ((eqPair l u).both (ac.either (ad.either (bc.either bd)))))

/-- The placed-edge check on a raw polynomial list of pairs and a
raw polynomial list of proposed sites runs in raw polynomial time. -/
theorem check {es : A → List (ℕ × ℕ)} {w : A → List Sites}
    (he : PolyRaw es) (hw : PolyRaw w) : RawTest (fun a => Check (es a) (w a)) := by
  have hz := (he.pair hw).comp PolyRaw.zip
  unfold Check
  refine both (all he ?_) (both (all hz (axis PolyRaw.snd)) (all hz ?_))
  · exact some (PolyRaw.fst.comp hz)
      (eqPair (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp PolyRaw.snd))
  · exact all (PolyRaw.fst.comp hz) (rows (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd)

end RawTest

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
