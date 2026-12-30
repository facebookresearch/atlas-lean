/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticKnapsackDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.QuadraticKnapsackHardness
import CSLibExt.Complexity.NPComplete.QuadraticKnapsackMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# QUADRATIC KNAPSACK is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticKnapsack

/-- **QUADRATIC KNAPSACK is NP-complete.** The decision problem QUADRATIC KNAPSACK belongs to NP,
and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

An instance gives `n` items with positive integer weights `w_i`, a positive integer capacity `c`, an
`n × n` matrix of nonnegative integer profits `q_{i,j}`, and a bound `K`. The question is whether
some set `S` of items has total weight at most `c` and total profit `∑_{i ∈ S} ∑_{j ∈ S} q_{i,j}` at
least `K`. Numbers are written in binary, and bitstrings that decode to no well-formed instance are
no-instances.

Source: G. Gallo, P. L. Hammer and B. Simeone, "Quadratic knapsack problems", Mathematical
Programming Study 12 (1980), 132-149, doi:10.1007/BFb0120892. L. Galli, S. Martello and P. Toth,
"The quadratic knapsack problem", European Journal of Operational Research 326 (2025), 1-12,
doi:10.1016/j.ejor.2024.12.032 (Section 2). -/
public theorem quadraticKnapsack_npComplete : Cslib.Complexity.NPComplete quadraticKnapsackDec :=
  Cslib.Complexity.NPComplete.mk quadraticKnapsack_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_quadraticKnapsack)

end MetaMathlibExt.Complexity.NPComplete.QuadraticKnapsack
