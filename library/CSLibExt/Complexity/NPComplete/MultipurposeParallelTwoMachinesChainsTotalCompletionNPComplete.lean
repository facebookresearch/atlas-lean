/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletionDefs
import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion
import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO MULTI-PURPOSE PARALLEL MACHINES WITH CHAINS, TOTAL COMPLETION TIME is NP-complete

* `multipurposeParallelTwoMachinesChainsTotalCompletion_npComplete`: TWO MULTI-PURPOSE PARALLEL
  MACHINES WITH CHAINS, TOTAL COMPLETION TIME is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion

/-- **TWO MULTI-PURPOSE PARALLEL MACHINES WITH CHAINS, TOTAL COMPLETION TIME is NP-complete.** The
decision problem TWO MULTI-PURPOSE PARALLEL MACHINES WITH CHAINS, TOTAL COMPLETION TIME belongs to
NP, and every decision problem $L$ in NP has a polynomial-time many-one reduction to it.

Source: Derived here from the repository page [TWO MULTI-PURPOSE PARALLEL MACHINES WITH CHAINS,
TOTAL COMPLETION TIME is NP-complete](https://github.com/facebookresearch/atlas-lean/blob/4186b1c6eb1f9c2f7ff508b2ddc8a51e647ab0c9/graph/roadmap/TheoryOfComputation/np-completeness/scheduling/multi-purpose-parallel-machine-scheduling/multipurpose-parallel-two-machines-chain-6.md),
which gives no full reference for its second and third sources and credits [J. Du, J. Y.-T.
Leung and G. H. Young, *Scheduling chain-structured tasks to minimize makespan and mean flow
time*][du1991scheduling] (not read; unverified), P. Brucker, *Scheduling Algorithms*, 5th ed.,
Springer (2007), Chapter 10 (not read; unverified), and P. Brucker and S. Knust, *Complexity
results for scheduling problems*, class *Multipurpose machine problems* (not read; unverified). -/
public theorem multipurposeParallelTwoMachinesChainsTotalCompletion_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
      multipurposeParallelTwoMachinesChainsTotalCompletionDec :=
  -- membership in NP, and NP-hardness carried from SAT along the reduction
  ⟨multipurposeParallelTwoMachinesChainsTotalCompletion_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeParallelTwoMachinesChainsTotalCompletion⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion
