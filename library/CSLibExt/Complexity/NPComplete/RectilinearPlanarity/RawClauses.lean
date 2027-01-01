/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.ClausePairs
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# Validating and translating input clauses

Read three singleton slices at fixed offsets in each indexed
clause. Each clause needs just a constant number of arithmetic
operations to produce the names of the auxiliary bits.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

/-- The length, variable bound, and uniform polarity tests on monotone
three-SAT instances run in raw polynomial time. -/
theorem sourceTest : RawTest MonotoneThreeSat.WellFormed := by
  refine RawTest.all PolyRaw.snd (RawTest.both
    (RawTest.eqNat (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 3)) (RawTest.both
    (RawTest.all PolyRaw.snd (RawTest.ltNat (PolyRaw.snd.comp PolyRaw.fst)
      (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)))) ?_))
  have ht : RawTest (fun l : Lit => l.2 = true) :=
    PolyRaw.snd.congr fun _ => Bool.eq_iff_iff.mpr (by simp)
  have hf : RawTest (fun l : Lit => l.2 = false) := ht.neg.congr fun _ => by simp
  exact RawTest.either (RawTest.all PolyRaw.snd (PolyRaw.snd.comp ht))
    (RawTest.all PolyRaw.snd (PolyRaw.snd.comp hf))

variable {A : Type} [BitstringEncoding A]

private theorem rawRename : PolyRaw renameLit :=
  (((PolyRaw.const 4).natMul PolyRaw.fst).natAdd (PolyRaw.const 4)).pair PolyRaw.snd

private theorem rawGates {j : A → ℕ} {x y z : A → Lit}
    (hj : PolyRaw j) (hx : PolyRaw x) (hy : PolyRaw y) (hz : PolyRaw z) :
    PolyRaw (fun a => gates (j a) (x a) (y a) (z a)) := by
  have aux (k : ℕ) (b : Bool) :=
    (((PolyRaw.const 4).natMul hj).natAdd (PolyRaw.const k)).pair (PolyRaw.const b)
  exact ((hx.comp rawRename).pair ((hy.comp rawRename).pair
    ((aux 1 true).pair (aux 2 true)))).cons
    (((aux 1 false).pair ((hz.comp rawRename).pair
      ((PolyRaw.const (0,true)).pair (aux 3 true)))).singleton)

private theorem rawPair : PolyRaw (fun p : List Lit × ℕ => pairAt p.1 p.2) := by
  have slice (k : ℕ) : PolyRaw (fun p : List Lit × ℕ => (p.1.drop k).take 1) :=
    (PolyRaw.fst.pair (PolyRaw.const k)).comp PolyRaw.dropTakeOne
  unfold pairAt
  refine PolyRaw.listFlatMap (slice 0) (PolyRaw.listFlatMap (PolyRaw.fst.comp (slice 1))
    (PolyRaw.listFlatMap (PolyRaw.fst.comp (PolyRaw.fst.comp (slice 2))) ?_))
  exact rawGates (PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)))
    (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd))
    (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd

/-- The entire indexed clause translation runs in raw polynomial time. -/
theorem compileGates_raw : PolyRaw compileGates :=
  PolyRaw.listFlatMapIdx (f := fun _ cj => pairAt cj.1 cj.2) PolyRaw.id (PolyRaw.snd.comp rawPair)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
