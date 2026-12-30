/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetworkDefs
public import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Backward
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Emit
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Forward
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout
import CSLibExt.Computability.Complexity.Defs

/-!
# The reduction from MONOTONE 3-SAT to MINIMUM MANHATTAN NETWORK

`monotoneThreeSatDec_polyManyOneRed_minimumManhattanNetwork` puts the parts together: the instance
built from a formula (`Layout.build`), the two directions of its correctness
(`Layout.build_feasible`, `Layout.feasible_of_build`), and its writing in polynomial time
(`Layout.isPolyTime_emitBuild`).
-/

/-!
## Reductions from MONOTONE 3-SAT

A `MonotoneReduction` builds a MINIMUM MANHATTAN NETWORK instance from every MONOTONE 3-SAT
instance. If the MONOTONE 3-SAT instance is well formed (every clause has three literals, all
positive or all negative, with variables below the declared number), the built instance is well
formed and feasible exactly when the formula is satisfiable. The structure also contains a
polynomial-time map on bit strings that sends the encoding of a well-formed instance to the encoding
of the built instance and every other bit string to the encoding of `noInstance`. It gives a
polynomial-time many-one reduction from MONOTONE 3-SAT (`MonotoneReduction.polyManyOneRed`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat

open Classical in
-- A reduction from MONOTONE 3-SAT: the construction, a polynomial-time emitter that runs it on
-- decoded well-formed instances and sends everything else to `noInstance`, and its correctness.
structure MonotoneReduction where
  -- The instance built from a monotone 3-SAT instance.
  build : MonotoneThreeSatInstance → MinimumManhattanNetworkInstance
  -- The emitter on bit strings.
  emit : List Bool → List Bool
  -- The emitter runs the construction on decoded well-formed instances.
  emit_eq : ∀ x, emit x =
    match bitDecode (α := MonotoneThreeSatInstance) x with
    | some i => if MonotoneThreeSat.WellFormed i then bitEncode (build i) else bitEncode noInstance
    | none => bitEncode noInstance
  -- The emitter runs in polynomial time.
  isPolyTime_emit : IsPolyTime emit
  -- A well-formed instance is satisfiable exactly when the built instance is a yes-instance.
  correct : ∀ i : MonotoneThreeSatInstance, MonotoneThreeSat.WellFormed i →
    (MonotoneThreeSatFeasible i ↔
      MinimumManhattanNetwork.WellFormed (build i) ∧ MinimumManhattanNetworkFeasible (build i))

theorem minimumManhattanNetworkDec_noInstance :
    minimumManhattanNetworkDec (bitEncode noInstance) = false := by
  classical
  simp [minimumManhattanNetworkDec, bitDecode_bitEncode, noInstance,
    MinimumManhattanNetwork.WellFormed]

-- Every reduction from MONOTONE 3-SAT gives a polynomial-time many-one reduction to MINIMUM
-- MANHATTAN NETWORK.
theorem MonotoneReduction.polyManyOneRed (R : MonotoneReduction) :
    PolyManyOneRed monotoneThreeSatDec minimumManhattanNetworkDec := by
  refine ⟨R.emit, R.isPolyTime_emit, fun x => ?_⟩
  classical
  rw [R.emit_eq x]
  unfold monotoneThreeSatDec
  rcases bitDecode (α := MonotoneThreeSatInstance) x with _ | i
  · exact minimumManhattanNetworkDec_noInstance.symm
  · dsimp only
    by_cases hw : MonotoneThreeSat.WellFormed i
    · simp only [hw, ite_true]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, minimumManhattanNetworkDec, bitDecode_bitEncode]
      rw [true_and]
      exact R.correct i hw
    · simp only [hw, ite_false, minimumManhattanNetworkDec_noInstance]
      simp

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-! ## The reduction from MONOTONE 3-SAT -/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Cslib.Complexity MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat

open Classical in
-- The emitter: the built instance for a decoded well-formed MONOTONE 3-SAT instance, and the
-- no-instance otherwise.
noncomputable def emit (x : List Bool) : List Bool :=
  match bitDecode (α := MonotoneThreeSatInstance) x with
  | some i =>
    if MonotoneThreeSat.WellFormed i then bitEncode (Layout.build i) else bitEncode noInstance
  | none => bitEncode noInstance

-- The emitter runs in polynomial time.
theorem isPolyTime_emit : IsPolyTime emit := Layout.isPolyTime_emitBuild

-- The construction: a reduction from MONOTONE 3-SAT.
theorem nonempty_monotoneReduction : Nonempty MonotoneReduction :=
  ⟨{ build := Layout.build
     emit := emit
     emit_eq := fun _ => rfl
     isPolyTime_emit := isPolyTime_emit
     correct := fun _ hw => ⟨Layout.build_feasible hw,
       fun h => Layout.feasible_of_build hw h.2⟩ }⟩

/-- **MONOTONE 3-SAT reduces to MINIMUM MANHATTAN NETWORK.** There is a polynomial-time many-one
reduction from the decision problem MONOTONE 3-SAT to the decision problem MINIMUM MANHATTAN
NETWORK.

Source: F. Y. L. Chin, Z. Guo and H. Sun, *Minimum Manhattan network is NP-complete*, Discrete
Comput. Geom. 45(4) (2011), 701–722 (Sections 3.2–3.4, Figs. 8–19 and Tables 1–6). -/
public theorem monotoneThreeSatDec_polyManyOneRed_minimumManhattanNetwork :
    PolyManyOneRed monotoneThreeSatDec minimumManhattanNetworkDec :=
  nonempty_monotoneReduction.some.polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal
