/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValuesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValuesSatDecPolyManyOneRedTwoMachineOpenShopTwoDelayValues
import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValuesTwoMachineOpenShopTwoDelayValuesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-MACHINE OPEN SHOP WITH TWO DELAY VALUES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValues

/-- **TWO-MACHINE OPEN SHOP WITH TWO DELAY VALUES is NP-complete.** The decision problem TWO-MACHINE
OPEN SHOP WITH TWO DELAY VALUES belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

An instance gives two delay values `T₁` and `T₂`, jobs, each with a processing time on each of two
machines and a delay equal to `T₁` or `T₂`, and a bound `K`. The question is whether there is an
open-shop schedule with makespan at most `K` in which, for every job, the operation processed second
starts no earlier than the job's delay after the completion of the operation processed first.
Numbers are written in binary, and bitstrings that decode to no well-formed instance are
no-instances.

Source: W. Yu, *The two-machine flow shop problem with delays and the one-machine total tardiness
problem*, PhD thesis, Technische Universiteit Eindhoven (1996), Chapter 2, Section 2.5, Theorem 4
(pp. 13-16). P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität
Osnabrück (online tables), class "Open-shop problems with transportation delays" (records the
problem `O2|tᵢ ∈ {T₁, T₂}|Cmax` as minimal NP-hard in the strong sense, citing Yu (1996)). -/
public theorem twoMachineOpenShopTwoDelayValues_npComplete :
    Cslib.Complexity.NPComplete twoMachineOpenShopTwoDelayValuesDec :=
  Cslib.Complexity.NPComplete.mk twoMachineOpenShopTwoDelayValues_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoMachineOpenShopTwoDelayValues)

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValues
