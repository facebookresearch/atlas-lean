/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.SmudgingLemma

/-!
# Tests for the integer smudging lemma

The instance applies to every interval `{-b, …, b}`, `b = 0` included. The bounds specialize to
the degenerate cases: no shift (`B = 0`) and dimension `0`.
-/

namespace Cslib.Crypto.SmudgingTests

open MeasureTheory MathlibExt.Probability.TotalVariationDistance Cslib.Crypto.Smudging

example : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.Icc (-((0 : ℕ) : ℤ)) (0 : ℕ))) :=
  inferInstance

/-- With `B = 0` the only admissible shift is `0`, and the bound is `0`. -/
example (Bsm : ℕ) (h : 1 ≤ Bsm) :
    totalVariationDist ((Measure.uniformOfFinset (Finset.Icc (-(Bsm : ℤ)) Bsm)).map (0 + ·))
      (Measure.uniformOfFinset (Finset.Icc (-(Bsm : ℤ)) Bsm)) ≤ 0 := by
  simpa using smudging_lemma.1 (B := 0) h 0 (by simp)

/-- A shift of `3` against noise on `{-6, …, 6}` moves the distribution by at most `1 / 2`. -/
example :
    totalVariationDist ((Measure.uniformOfFinset (Finset.Icc (-((6 : ℕ) : ℤ)) (6 : ℕ))).map (3 + ·))
      (Measure.uniformOfFinset (Finset.Icc (-((6 : ℕ) : ℤ)) (6 : ℕ))) ≤ 1 / 2 := by
  have := smudging_lemma.1 (B := 3) (Bsm := 6) (by norm_num) 3 (by norm_num)
  norm_num at this ⊢
  linarith

/-- In dimension `0` the bound is `0`. -/
example (B Bsm : ℕ) (h : 1 ≤ Bsm) (e : Fin 0 → ℤ) :
    totalVariationDist
      ((Measure.pi fun _ : Fin 0 => Measure.uniformOfFinset (Finset.Icc (-(Bsm : ℤ)) Bsm)).map
        (e + ·))
      (Measure.pi fun _ : Fin 0 => Measure.uniformOfFinset (Finset.Icc (-(Bsm : ℤ)) Bsm)) ≤ 0 := by
  simpa using smudging_lemma.2.1 (B := B) h 0 e (fun i => i.elim0)

/--
info: 'Cslib.Crypto.Smudging.smudging_lemma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms smudging_lemma

end Cslib.Crypto.SmudgingTests
