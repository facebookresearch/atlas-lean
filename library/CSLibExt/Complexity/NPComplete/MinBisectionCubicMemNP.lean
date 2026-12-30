/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinBisectionCubicDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinBisectionMemNP
import CSLibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.SimpleMaxCutCubicMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# MINIMUM BISECTION on 3-regular graphs belongs to NP

Keep the ordinary MINIMUM BISECTION certificate for the balance and cut conditions. To certify
cubicity when there is at least one vertex, ask for a SIMPLE MAX CUT certificate on the same
graph with threshold one: a vertex of degree three has a neighbour, so cutting off one endpoint
of a listed edge suffices. On zero vertices cubicity is vacuous. Neither check needs to expand
the binary vertex count or cut bound in unary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinBisectionCubic

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MinBisection (MinBisectionInstance minBisectionDec minBisection_mem_NP)
open SimpleMaxCutCubic (simpleMaxCutCubicDec simpleMaxCutCubic_mem_NP)
open MinimumCycleBasisSpanningTree (Bits Verifier bounded_verifier)

private def unitCut (x : Bits) : Bits :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ bitEncode (1 : ℕ))

private theorem polyUnitCut : IsPolyTime unitCut :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) (polyConst _))

private theorem cut_one {n k : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, k))
    (hn : n ≠ 0) : MaxCut.MaxCutFeasible (n, es, 1) := by
  classical
  let v : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hd : 0 < (Graph (n, es, k)).degree v := by rw [hw.2 v]; decide
  obtain ⟨w, hw'⟩ := (SimpleGraph.degree_pos_iff_exists_adj _ _).mp hd
  have he : ∃ e, e ∈ es := hw'.2.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  obtain ⟨⟨a, b⟩, hab⟩ := he
  obtain ⟨ha, -, hne, -⟩ := hw.1.2.2 _ hab
  refine ⟨{a}, ?_, [(a, b)], List.singleton_sublist.mpr hab, le_rfl, ?_⟩
  · simpa using ha
  · simp [show b ≠ a from hne.symm]

private theorem accepted (x : Bits) :
    minBisectionCubicDec x = true ↔ minBisectionDec x = true ∧
      (decodeNat (firstFrame x) = 0 ∨ simpleMaxCutCubicDec (unitCut x) = true) := by
  classical
  cases hx : bitDecode (α := MinBisectionInstance) x with
  | none => simp [minBisectionCubicDec, minBisectionDec, hx]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    obtain ⟨hn, hr⟩ := decode_pair_fields hx
    have he := (decode_pair_fields hr).1
    have hq : bitDecode (α := MaxCut.MaxCutInstance) (unitCut x) = some (n, es, 1) := by
      simp only [unitCut, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
        undelimit_delimit, Option.bind_some, hn, he, bitDecode_bitEncode, Option.map_some]
    simp only [minBisectionCubicDec, minBisectionDec, simpleMaxCutCubicDec, hx, hq,
      Option.some.inj hn, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      refine ⟨⟨hw.1, hf⟩, or_iff_not_imp_left.mpr fun h => ?_⟩
      exact ⟨⟨hw.1.2, hw.2, Nat.zero_lt_one⟩, cut_one hw h⟩
    · rintro ⟨⟨hw, hf⟩, h⟩
      refine ⟨⟨hw, ?_⟩, hf⟩
      rcases h with rfl | h
      · exact fun v => Fin.elim0 v
      · exact h.1.2.1

private def verify (U V : Verifier) (p : Bits × Bits) : Bool :=
  U (p.1, firstFrame p.2) &&
    (decide (decodeNat (firstFrame p.1) = 0) || V (unitCut p.1, afterFrame p.2))

private theorem polyVerify {U V : Verifier} (hu : IsPolyTime U) (hv : IsPolyTime V) :
    IsPolyTime (verify U V) := by
  have un : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp un
  have w := polyAfterFrame.comp un
  have a := (StreamScan.polyPair x (w.comp polyFirstFrame)).comp hu
  have b := (StreamScan.polyPair (x.comp polyUnitCut) (w.comp polyAfterFrame)).comp hv
  have z := polyNatEq (x.comp polyFirstFrame) (polyConst [])
  refine polyFromRaw (a.combine Bool.and (z.combine Bool.or b)) fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]
  rfl

/-- **MINIMUM BISECTION on 3-regular graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minBisectionCubic_mem_NP :
    minBisectionCubicDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, U, hu, su, cu⟩ := bounded_verifier minBisection_mem_NP
  obtain ⟨q, V, hv, sv, cv⟩ := bounded_verifier simpleMaxCutCubic_mem_NP
  obtain ⟨r, hr⟩ := polyUnitCut.length_bound
  refine ⟨Polynomial.C 2 * p + 1 + q.comp r, verify U V, polyVerify hu hv, fun x => ?_⟩
  rw [accepted]
  constructor
  · rintro ⟨h, hc⟩
    obtain ⟨a, ha, ua⟩ := cu x h
    have hb : ∃ b : Bits, b.length ≤ q.eval (unitCut x).length ∧
        (decodeNat (firstFrame x) = 0 ∨ V (unitCut x, b) = true) := by
      rcases hc with hz | hc
      · exact ⟨[], Nat.zero_le _, Or.inl hz⟩
      obtain ⟨b, hb, vb⟩ := cv _ hc
      exact ⟨b, hb, Or.inr vb⟩
    obtain ⟨b, hb, vb⟩ := hb
    refine ⟨delimit a ++ b, ?_, by simpa [verify, ua] using vb⟩
    simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_comp]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 1)
      (hb.trans (TM2Composition.eval_mono q (hr x)))
  · rintro ⟨w, -, h⟩
    simp only [verify, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ⟨su _ _ h.1, h.2.imp_right (sv _ _)⟩

end MetaMathlibExt.Complexity.NPComplete.MinBisectionCubic
