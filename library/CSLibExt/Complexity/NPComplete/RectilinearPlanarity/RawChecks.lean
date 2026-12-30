/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawRows
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# The polynomial verifier on decoded data

First test well-formedness, using `BanksWinner.nodupRaw_pair` for
the duplicate check. Zip the edges with the proposed site pairs.
Require the rows to cover every listed edge and check them individually
and in pairs. Ignore surplus site pairs.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding BitstringEncoding

private theorem distinctPairs : RawTest (fun es : List (ℕ × ℕ) => es.Nodup) := by
  have enc : PolyRaw (fun es : List (ℕ × ℕ) => bitEncode es) :=
    ⟨bitEncode, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  refine (enc.comp (PolyRaw.of_bits (BanksWinner.polyNodupRaw false polyId))).congr fun es => ?_
  rw [BanksWinner.nodupRaw_pair (bitDecode_bitEncode es)]
  exact Bool.eq_iff_iff.mpr (by simp)

/-- The edge-list conditions of the instance are raw polynomial tests. -/
theorem RawTest.wellFormed : RawTest WellFormed := by
  have he : PolyRaw (fun i : RectilinearPlanarityInstance => i.2) := PolyRaw.snd
  refine RawTest.both (he.comp distinctPairs) (RawTest.all he ?_)
  have n := PolyRaw.fst (α := RectilinearPlanarityInstance) (β := ℕ × ℕ) |>.comp PolyRaw.fst
  have x := PolyRaw.snd (α := RectilinearPlanarityInstance) (β := ℕ × ℕ) |>.comp PolyRaw.fst
  have y := PolyRaw.snd (α := RectilinearPlanarityInstance) (β := ℕ × ℕ) |>.comp PolyRaw.snd
  refine (ltNat x n).both ((ltNat y n).both ((eqNat x y).neg.both ?_))
  have hm := RawTest.some (R := fun p : RectilinearPlanarityInstance × ℕ × ℕ =>
    fun e => (p.2.2, p.2.1) = e) (PolyRaw.fst.comp he)
    (eqPair (PolyRaw.fst.comp (y.pair x)) PolyRaw.snd)
  exact hm.neg.congr fun _ => by simp

open Classical in
/-- Check well-formedness, coverage of every listed edge, and the axis,
consistency, and intersection conditions on the zipped rows. Site pairs
past the end of the edge list are ignored. -/
def verify (x : RectilinearPlanarityInstance × List Sites) :=
  decide (WellFormed x.1 ∧ Check x.1.2 x.2)

/-- Evaluation on canonically encoded data runs in raw polynomial time. -/
theorem verify_raw : PolyRaw verify := by
  have hw : RawTest (fun x : RectilinearPlanarityInstance × List Sites => WellFormed x.1) :=
    PolyRaw.fst.comp RawTest.wellFormed
  refine PolyRaw.congr (hw.both (RawTest.check (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd)) ?_
  exact fun _ => Bool.eq_iff_iff.mpr (by simp [verify])

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
