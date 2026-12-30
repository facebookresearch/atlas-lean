/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.GateWeights
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Reflection
public import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# The polynomial weight calculation

All tests that locate the arches, the central gate region, and
the reflection are comparisons on natural indices. This calculation
does not use a truth assignment or any signed link values.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

variable {A : Type} [BitstringEncoding A] {c n : A → ℕ} {gs : A → List Gate}

/-- Starting rows of gate blocks are raw polynomial in raw polynomial counts and
indices. -/
theorem rawBase (hc : PolyRaw c) (hn : PolyRaw n) :
    PolyRaw (fun a => rowBase (c a) (n a)) :=
  (hc.natAdd (PolyRaw.const 3)).natAdd ((PolyRaw.const 12).natMul hn)

/-- The half-width is raw polynomial in a raw polynomial column count. -/
theorem rawHalf (hc : PolyRaw c) : PolyRaw (fun a => half (c a)) :=
  hc.natAdd (PolyRaw.const 5)

/-- For raw polynomial column counts, gate lists and link indices,
the unsigned weight of the indicated link is raw polynomial. -/
theorem weights_raw {e : A → Link} (hc : PolyRaw c) (hg : PolyRaw gs) (he : PolyRaw e) :
    PolyRaw (fun a => weights (c a) (gs a) (e a)) := by
  have hx := (he.comp PolyRaw.fst).comp PolyRaw.fst
  have hy := (he.comp PolyRaw.fst).comp PolyRaw.snd
  have d := rawHalf hc
  have b := RawTest.ltNat hx d
  have wall := b.branch (d.natSub hx) (hx.natSub d)
  have cell := b.branch ((d.natSub (PolyRaw.const 1)).natSub hx) (hx.natSub d)
  have start := hc.natAdd (PolyRaw.const 3)
  have stop := rawBase hc (hg.comp PolyRaw.length)
  have size := PolyRaw.const (α := A) (12 : ℕ)
  have gate := (hy.natSub start).natDiv size
  have row : PolyRaw (fun a => ((e a).1.2 - (c a + 3)) % 12) :=
    ((hy.natSub start).natSub (size.natMul gate)).congr fun _ => Nat.mod_eq_sub_mul_div.symm
  have low := (RawTest.leNat (PolyRaw.const 3) hy).both (RawTest.ltNat (hy.natAdd wall) start)
  have high := (RawTest.leNat (stop.natAdd wall) hy).both (RawTest.ltNat hy (stop.natAdd hc))
  have z := RawTest.ltNat cell hc
  refine (he.comp PolyRaw.snd).ite ?_ ?_
  · exact (RawTest.ltNat hy start).branch (low.branch (PolyRaw.const 1) (PolyRaw.const 0))
      ((RawTest.leNat stop hy).branch (high.branch (PolyRaw.const 1) (PolyRaw.const 0))
        (rawGateWH hc ((hg.pair gate).comp rawGateAt) wall row))
  · exact (RawTest.ltNat hy start).branch
      ((z.both (RawTest.leNat start (hy.natAdd cell))).branch (PolyRaw.const 1) (PolyRaw.const 0))
      ((RawTest.leNat stop hy).branch
        ((z.both (RawTest.leNat hy (stop.natAdd cell))).branch (PolyRaw.const 1) (PolyRaw.const 0))
        (rawGateWV hc cell row))

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
