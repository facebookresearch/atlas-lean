/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.IMP.GenKill
public import CSLibExt.Languages.IMP.Liveness
import Mathlib.Tactic.Tauto

/-!
# Liveness as a gen/kill analysis for IMP
-/

namespace Cslib.IMP.Cmd

/-- **Liveness is a gen/kill analysis.** For any IMP command `c` and any live-out set `X` of
natural-number variable identifiers, the variables live before `c` are exactly those in `c.gen`
together with those in `X` that are not in `c.kill`.

Source: T. Nipkow and G. Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014;
revised version of January 21, 2026, Section 10.3.1, Lemma 10.15 (liveness via gen/kill). -/
public theorem liveBefore_eq_gen_union_diff (c : Cmd) (X : Set Nat) :
    c.liveBefore X = c.gen ∪ (X \ c.kill) := by
  induction c generalizing X <;> ext v <;>
    simp only [liveBefore, gen, kill, *, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_empty_iff_false] <;> tauto

end Cslib.IMP.Cmd
