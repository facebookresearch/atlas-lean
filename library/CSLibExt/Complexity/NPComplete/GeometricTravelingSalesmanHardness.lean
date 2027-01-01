/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Emit
import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Assembly
import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Sound

/-!
# SAT reduces to GEOMETRIC TRAVELING SALESMAN

There is a polynomial-time many-one reduction from SAT to the decision problem for tours
with Euclidean edge lengths rounded up to integers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity Cslib.Complexity.DenseSAT
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
open Layout

private theorem matrix_spec {φ : CNF} {n : ℕ} (hc : ∀ c ∈ φ, c.length ≤ n) {j : ℕ}
    (hj : j < φ.length) (i : ℕ) (b : Bool) :
    (if b then (matrix n (paddedBits n φ) i j).2 else
      (matrix n (paddedBits n φ) i j).1) = true ↔ φ[j][i]? = some (some b) := by
  by_cases hi : i < n
  · cases b
    · have h := getD_paddedBits hc hj (k := 2 * i + 1) (by omega)
      simpa [matrix, hi, show (2 * i + 1) / 2 = i by omega,
        show (2 * i + 1) % 2 = 1 by omega] using h
    · have h := getD_paddedBits hc hj (k := 2 * i) (by omega)
      simpa [matrix, hi, show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega] using h
  · have he := List.getElem?_eq_none (show φ[j].length ≤ i from
      (hc _ (List.getElem_mem _)).trans (Nat.le_of_not_gt hi))
    cases b <;> simp [matrix, hi, he]

private theorem sat_matrix {φ : CNF} {n : ℕ} (hc : ∀ c ∈ φ, c.length ≤ n) :
    Sat n φ.length (matrix n (paddedBits n φ)) ↔ ∃ a, cnfSat φ a := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨(List.range n).map a, fun c hmem => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨i, _, hi⟩ := h j hj
    have hl := (matrix_spec hc hj i (a i)).mp hi
    have hin := (List.getElem?_eq_some_iff.mp hl).choose.trans_le (hc _ (List.getElem_mem _))
    exact ⟨i, a i, hl, by simp [hin]⟩
  · rintro ⟨a, h⟩
    refine ⟨fun i => a.getD i false, fun j hj => ?_⟩
    obtain ⟨i, b, hl, ha⟩ := h φ[j] (List.getElem_mem _)
    have hin := (List.getElem?_eq_some_iff.mp hl).choose.trans_le (hc _ (List.getElem_mem _))
    refine ⟨i, by omega, (matrix_spec hc hj i _).mpr ?_⟩
    simp [List.getD_eq_getElem?_getD, ha, hl]

private theorem board_correct (n m : ℕ) (hm : 0 < m) (g : Grid) :
    WellFormed (instanceOf n m g) ∧ GeometricTravelingSalesmanFeasible (instanceOf n m g) ↔
      Sat n m g := by
  constructor
  · rintro ⟨_, hf⟩
    obtain ⟨C⟩ := circuit_of_feasible hf
    exact C.sat
  · intro h
    obtain ⟨p, q, hs, hq⟩ := board_spans hm h
    exact ⟨instance_wf n m g, spans_feasible (board_nodup n m g) hs hq⟩

private theorem trivial_yes : WellFormed Layout.trivial ∧ GeometricTravelingSalesmanFeasible
    Layout.trivial := by
  refine ⟨by simp [WellFormed, Layout.trivial], [0], by decide, ?_⟩
  simp [Layout.trivial, tourLength, discreteDist, List.range_succ]

private def reduce (w : List Bool) : List Bool := bitEncode (emit (padDense w))

private theorem reduction_spec (w : List Bool) :
    denseSatDec w = geometricTravelingSalesmanDec (reduce w) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [reduce, denseSatDec, geometricTravelingSalesmanDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  by_cases h : decodeCNF w = []
  · rw [show padDense w = [] by simp [padDense, h]]
    exact iff_of_true ⟨[], fun c hc => by simp [h] at hc⟩ trivial_yes
  · have hm : 0 < (decodeCNF w).length := List.length_pos_iff.mpr h
    have he : emit (padDense w) = instanceOf (w.length / 2) (decodeCNF w).length
        (matrix (w.length / 2) (paddedBits (w.length / 2) (decodeCNF w))) := by
      simp [padDense, h, emit, header_eq, hm]
    rw [he, board_correct _ _ hm, sat_matrix (decodeCNF_clause_length_le w)]

/-- **SAT reduces to GEOMETRIC TRAVELING SALESMAN.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND23]; Papadimitriou (1977);
Garey, Graham and Johnson (1976). -/
public theorem satDec_polyManyOneRed_geometricTravelingSalesman :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec geometricTravelingSalesmanDec := by
  have hp : IsPolyTime reduce :=
    (isPolyTime_padDense.comp Emit.poly).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  exact (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    SatVerifier.Machine.satDec_mem_NP).trans ⟨reduce, hp, reduction_spec⟩

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman
