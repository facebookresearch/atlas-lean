/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SIMPLE ASSEMBLY LINE BALANCING (SALBP-1)

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR1] BIN PACKING (the special case
without precedence constraints);
M. Ritt and A. M. Costa, "Improved integer programming models for simple assembly line balancing
and related problems", International Transactions in Operational Research 25 (2018), 1345-1359,
doi:10.1111/itor.12206 (the decision version of SALBP-1 is NP-complete, since without precedence
constraints it is bin packing);
T. S. Wee and M. J. Magazine, "Assembly line balancing as generalized bin packing", Operations
Research Letters 1 (1982), 56-58, doi:10.1016/0167-6377(82)90046-3.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Logic.Relation
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MultiprocessorScheduling
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to SIMPLE ASSEMBLY LINE BALANCING (SALBP-1)

Without precedence arcs, assigning tasks to stations of cycle time `c` is exactly packing the
list of task times into bins of capacity `c`. To reduce BIN PACKING, insert a frame for the
empty list of arcs between the item list and the capacity. The original fields are copied
bit for bit, so even noncanonical binary payloads retain their values. Compose this map with
the reduction from SAT supplied by NP-completeness of BIN PACKING.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing

@[expose] public section

/-- An instance: the task times, the precedence arcs `(i, j)` (task `i` precedes task `j`),
the cycle time `c` and the number `K` of stations. -/
abbrev SimpleAssemblyLineBalancingInstance := List ℕ × List (ℕ × ℕ) × ℕ × ℕ

/-- Well-formedness of an instance: every arc joins two tasks, and the precedence graph is
acyclic. -/
def WellFormed (i : SimpleAssemblyLineBalancingInstance) : Prop :=
  (∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length) ∧
    ∀ v, ¬ Relation.TransGen (fun a b => (a, b) ∈ i.2.1) v v

/-- There is an assignment `f` of the tasks to the stations `0, …, K - 1` such that
`f i ≤ f j` for every arc `(i, j)` and the task times at every station sum to at most `c`. -/
def SimpleAssemblyLineBalancingFeasible (i : SimpleAssemblyLineBalancingInstance) : Prop :=
  ∃ f : Fin i.1.length → Fin i.2.2.2,
    (∀ a b : Fin i.1.length, ((a : ℕ), (b : ℕ)) ∈ i.2.1 → f a ≤ f b) ∧
    ∀ k, ∑ j ∈ Finset.univ.filter (fun j => f j = k), i.1.get j ≤ i.2.2.1

open Classical in
/-- SIMPLE ASSEMBLY LINE BALANCING as a decision problem over bitstrings. -/
noncomputable def simpleAssemblyLineBalancingDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SimpleAssemblyLineBalancingInstance) x with
  | some i => decide (WellFormed i ∧ SimpleAssemblyLineBalancingFeasible i)
  | none => false

end

open BitstringEncoding ComplexityTheory BinPacking
open Cslib.Complexity.PolynomialEncoding.StreamScan

private theorem noArcs_iff (ts : List ℕ) (c K : ℕ) :
    (WellFormed (ts, [], c, K) ∧ SimpleAssemblyLineBalancingFeasible (ts, [], c, K)) ↔
      BinPackingFeasible (ts, c, K) := by
  have hw : WellFormed (ts, [], c, K) := by
    refine ⟨by simp, fun v h => ?_⟩
    cases h with
    | single he | tail _ he => exact List.not_mem_nil he
  rw [and_iff_right hw, ← MultiprocessorScheduling.exists_load_le_iff]
  simp [SimpleAssemblyLineBalancingFeasible]

-- A missing first frame maps to the empty string, which also fails to decode.
private def fromBinPacking (x : List Bool) : List Bool :=
  if (undelimit x).isSome then
    delimit (field true false x) ++ (delimit [] ++ field false true x)
  else []

private theorem poly_fromBinPacking : IsPolyTime fromBinPacking := by
  open Cslib.Complexity.PolynomialEncoding.FrameLoop in
    exact polyIte polyUndelimitIsSome
      (polyPack (polyField true false) (polyPack (KeyTheorems.PHCollapse.polyConst [])
        (polyField false true))) (KeyTheorems.PHCollapse.polyConst [])

open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq) in
private theorem fromBinPacking_correct (x : List Bool) :
    binPackingDec x = simpleAssemblyLineBalancingDec (fromBinPacking x) := by
  classical
  unfold binPackingDec simpleAssemblyLineBalancingDec fromBinPacking
  rw [bitDecode_prod_eq]
  cases h : undelimit x with
  | none => rfl
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h
    have hd : bitDecode (α := List (ℕ × ℕ)) [] = some [] := rfl
    -- Only unfold the outer pairs: the capacity and station count share the same decoder.
    simp only [hx, Option.isSome_some, ↓reduceIte, field_delimit, Bool.false_eq_true,
      List.append_nil, List.nil_append, bitDecode_prod_eq (α := List ℕ),
      bitDecode_prod_eq (α := List (ℕ × ℕ)), undelimit_delimit, Option.bind_some, hd]
    cases bitDecode (α := List ℕ) p with
    | none => rfl
    | some ts =>
      cases bitDecode (α := ℕ × ℕ) r with
      | none => rfl
      | some ck =>
        obtain ⟨c, K⟩ := ck
        simp only [Option.bind_some, Option.map_some, noArcs_iff]

/-- **SAT reduces to SIMPLE ASSEMBLY LINE BALANCING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR1] (special case); Ritt and
Costa (2018); Wee and Magazine (1982). -/
public theorem satDec_polyManyOneRed_simpleAssemblyLineBalancing :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleAssemblyLineBalancingDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (binPacking_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fromBinPacking, poly_fromBinPacking, fromBinPacking_correct⟩

end MetaMathlibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing
