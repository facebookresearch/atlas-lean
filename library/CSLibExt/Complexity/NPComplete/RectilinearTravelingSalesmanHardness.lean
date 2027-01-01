/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Machine
public import CSLibExt.Computability.Complexity.DenseSATInNP
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# SAT reduces to rectilinear traveling salesman

Use the dense SAT reduction and the padding machine for dense clauses.
One sweep per clause enforces that some literal is true. In the grid of
exact-one constraints implementing these sweeps, a spanning tour must
choose an alternating matching on each signal wheel. Conversely a
satisfying assignment permits the separate permutation cycles to be
joined into one tour without exceeding the budget.

The reduction emits fixed geometric templates in bounded loops. The
empty conjunction maps to the unit square with budget four.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open BitstringEncoding ComplexityTheory Cslib.Complexity.DenseSAT
open Cslib.Complexity.Karp DominatingSetPartialGrid.PadDense

/-- Reduce a dense SAT bit string by padding its decoded clauses and
compiling the resulting rectangular table. -/
@[expose] public def reduceDense (w : List Bool) : List Bool := Emit.compile (padDense w)

/-- The dense reduction runs in polynomial time on every bit string. -/
public theorem poly_reduceDense : IsPolyTime reduceDense :=
  isPolyTime_padDense.comp Emit.poly_compile

private theorem square_yes :
    rectilinearTravelingSalesmanDec (bitEncode Emit.square) = true := by
  classical
  unfold rectilinearTravelingSalesmanDec
  rw [bitDecode_bitEncode]
  apply decide_eq_true
  exact ⟨by unfold GeometricTravelingSalesman.WellFormed; decide +kernel,
    [0, 1, 2, 3], by decide, rfl, by decide +kernel, by decide +kernel⟩

private theorem fixed_length {n : ℕ} {φ : CNF} (h : ∀ c ∈ φ, c.length ≤ n) :
    (∃ a, cnfSat φ a) ↔ ∃ v : List Bool, v.length = n ∧ cnfSat φ v := by
  refine ⟨?_, fun ⟨v, _, hv⟩ => ⟨v, hv⟩⟩
  rintro ⟨a, ha⟩
  refine ⟨(a ++ List.replicate n false).take n, by simp, ?_⟩
  intro c hc
  obtain ⟨i, b, hi, hb⟩ := ha c hc
  have hin := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hi).choose (h c hc)
  refine ⟨i, b, hi, ?_⟩
  rw [List.getElem?_take_of_lt hin,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).choose]
  exact hb

/-- The dense reduction preserves the decision, including words with an
unterminated final clause, according to the total dense decoder. -/
public theorem reduceDense_correct (w : List Bool) :
    denseSatDec w = rectilinearTravelingSalesmanDec (reduceDense w) := by
  classical
  rw [Bool.eq_iff_iff, denseSatDec, decide_eq_true_eq, SAT, reduceDense, padDense]
  have hw := decodeCNF_clause_length_le w
  cases he : decodeCNF w with
  | nil =>
    change (∃ a, cnfSat [] a) ↔ rectilinearTravelingSalesmanDec (bitEncode Emit.square) = true
    rw [square_yes]
    exact iff_of_true ⟨[], by simp [cnfSat]⟩ rfl
  | cons c cs =>
    have hn := (decodeCNF_nonempty_length (w := w) (by rw [he]; rfl)).2
    rw [he] at hw
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [Emit.compile_eq _ _ _ hw]
    exact (fixed_length hw).trans (Lanes.circuit_iff hn c cs).symm

/-- **SAT reduces to RECTILINEAR TRAVELING SALESMAN.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND23], comment; Garey, Graham,
and Johnson (1976). -/
public theorem satDec_polyManyOneRed_rectilinearTravelingSalesman :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec rectilinearTravelingSalesmanDec :=
  satDec_polyManyOneRed_sat3Dec.trans
    ((Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard sat3Dec sat3Dec_npComplete.1).trans
      ⟨reduceDense, poly_reduceDense, reduceDense_correct⟩)

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
