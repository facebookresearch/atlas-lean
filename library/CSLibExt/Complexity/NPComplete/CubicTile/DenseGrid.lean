/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.GridMap
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# From raw dense CNF to a nonempty grid

Use the padded incidence matrix for a formula with clauses. An empty
formula is always satisfiable, so use a single positive unit clause in
that case. A finite-state scan counts each unary dimension in the
padded string, and dropping both headers recovers the payload.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

open Cslib.Complexity.DenseSAT
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense
open MetaMathlibExt ComplexityTheory BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

/-- Height, width and payload from any dense SAT bitstring, substituting the
one-cell positive mask if the decoded formula is empty. -/
def denseGrid (w : List Bool) : ℕ × ℕ × List Bool :=
  let φ := decodeCNF w
  if φ.isEmpty then (1, 1, [true, false])
  else (φ.length, w.length / 2, paddedBits (w.length / 2) φ)

/-- Every input gives positive dimensions. The grid is satisfiable if and
only if the input decoded by dense SAT is satisfiable. -/
theorem denseGrid_spec (w : List Bool) :
    0 < (denseGrid w).1 ∧ 0 < (denseGrid w).2.1 ∧
    (GridSat (denseGrid w).1 (denseGrid w).2.1 (denseGrid w).2.2 ↔ SAT w) := by
  by_cases h : decodeCNF w = []
  · simp only [denseGrid, h, List.isEmpty_nil, ite_true, SAT, cnfSat, List.not_mem_nil,
      false_implies, implies_true, exists_const, iff_true, Nat.zero_lt_one, true_and]
    rw [gridSat_iff]
    refine ⟨fun _ => true, fun i hi => ⟨0, by decide, ?_⟩⟩
    obtain rfl : i = 0 := by omega
    rfl
  · have he : (decodeCNF w).isEmpty = false := by simp [h]
    obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length he
    simp only [denseGrid, he, Bool.false_eq_true, ite_false]
    exact ⟨hm, hn, gridSat_paddedBits_iff (decodeCNF_clause_length_le w)⟩

private def readStep (q b : Bool) : Bool × List Bool :=
  (q && b, if q && b then [false] else [])

private def prefixSize (x : List Bool) := (scan readStep (fun _ => []) true x).length

private def rest (x : List Bool) := x.drop (prefixSize x + 1)

private theorem header (k : ℕ) (r : List Bool) :
    prefixSize (List.replicate k true ++ false :: r) = k ∧
      rest (List.replicate k true ++ false :: r) = r := by
  have hs : scan readStep (fun _ => []) false r = [] := by
    induction r with
    | nil => rfl
    | cons b r ih => simpa [scan, readStep] using ih
  have hk : prefixSize (List.replicate k true ++ false :: r) = k := by
    induction k with
    | zero => simp [prefixSize, scan, readStep, hs]
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      change prefixSize (List.replicate k true ++ false :: r) + 1 = _
      rw [ih]
  exact ⟨hk, by simp [rest, hk, List.drop_append]⟩

/-- Binary graph instance of a raw dense SAT bitstring. -/
noncomputable def denseMap (w : List Bool) :=
  bitEncode (instanceOf (denseGrid w).1 (denseGrid w).2.1 (denseGrid w).2.2)

/-- The map from dense SAT is polynomial-time on all strings, by
`isPolyTime_padDense`, `polyScan` on each header and `polyInstance`. -/
theorem polyDenseMap : IsPolyTime denseMap := by
  have hk : PolyCount prefixSize :=
    PolyCount.length (polyScan readStep (fun _ => []) true)
  have hid : IsPolyTime (fun x : List Bool => x) := polyDecode polyEncode
  have hr : IsPolyTime rest := (hk.add (PolyCount.const 1)).drop hid
  have hf := polyInstance (hk.precomp hr) hk (hr.comp hr)
  have hg := polyIte polyIsEmpty (polyConst (bitEncode (instanceOf 1 1 [true, false]))) hf
  convert isPolyTime_padDense.comp hg using 1
  funext w
  simp only [denseMap, denseGrid, Function.comp_apply, padDense]
  cases he : (decodeCNF w).isEmpty
  · simp only [Bool.false_eq_true, ite_false, List.isEmpty_append, List.isEmpty_cons,
      Bool.and_false, (header _ _).1, (header _ _).2]
  · rfl

end MetaMathlibExt.Complexity.NPComplete.CubicTile
