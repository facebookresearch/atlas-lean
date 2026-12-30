/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeReleaseMakespanDefs
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespanMultiprocessorTaskFlowShopTreeReleaseMakespanMemNP

/-!
# `OMPT|tree; r_i; p_ij = 1|C_max` belongs to NP

`multiprocessorTaskOpenShopTreeReleaseMakespan_mem_NP` uses a certificate containing start times
and the reachability relation on jobs. The verifier checks that reachability contains the arcs,
is transitive, and justifies every reachable pair by a final arc. Start times strictly increase
along arcs, so those justifications terminate. The tree test then checks the immediate
predecessors or successors in this relation. The operations of one job get pairwise different
start times, as do operations sharing a machine.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeReleaseMakespan

open MultiprocessorTaskFlowShopTreeReleaseMakespan
open MultiprocessorTaskOpenShopPrecedenceMakespan
  (IsMPTOpenShopSchedule IsMPTOpenShopPrecedenceSchedule)

/-- **`OMPT|tree; r_i; p_ij = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopTreeReleaseMakespan_mem_NP :
    multiprocessorTaskOpenShopTreeReleaseMakespanDec ∈ Cslib.Complexity.NP
    := by
  classical
  apply TreeReleaseVerifier.mem_NP false
  intro x
  cases hx : BitstringEncoding.bitDecode
      (α := MultiprocessorTaskFlowShopTreeReleaseMakespanInstance) x with
  | none => simp [multiprocessorTaskOpenShopTreeReleaseMakespanDec, hx]
  | some i =>
    simp only [multiprocessorTaskOpenShopTreeReleaseMakespanDec, hx, decide_eq_true_eq,
      Option.some.injEq, exists_eq_left', Bool.false_eq_true, ite_false,
      MultiprocessorTaskOpenShopTreeReleaseMakespanFeasible, IsMPTOpenShopPrecedenceSchedule,
      IsMPTOpenShopSchedule, TreeReleaseVerifier.Schedule, Nat.Ico_succ_singleton,
      Finset.disjoint_singleton, ne_eq, Fin.val_inj]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeReleaseMakespan
