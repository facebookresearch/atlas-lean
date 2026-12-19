/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.EquivFin
import MathlibExt.GameTheory.SocialChoice.StrategyProofMonotonicity

open MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaiteWanted

-- The single-voter equivalence does not need a finite electorate or an onto rule.
example {Alt : Type*} (x : Alt) : IsSingleVoterMonotone (fun _ : Profile Alt ℕ => x) :=
  (strategyProof_iff_monotonicity _).1.mp fun p i _ _ => (p i).irrefl x

private def ascending : StrictTotalOrder ℕ := ⟨(· < ·), lt_irrefl, lt_trans, lt_or_gt_of_ne⟩
private def descending : StrictTotalOrder ℕ :=
  ⟨(· > ·), lt_irrefl, fun h k => lt_trans k h, fun e => (lt_or_gt_of_ne e).symm⟩

open Classical in
private noncomputable def worseOfTwo (p : Profile ℕ Unit) : ℕ := if (p ()).lt 0 1 then 1 else 0

-- One voter can profit by reversing their report, so this rule is not Maskin monotone.
example : ¬ IsMaskinMonotone worseOfTwo := by
  intro hm
  have h := strategyProof_iff_monotonicity worseOfTwo
  have hs := h.1.mpr ((h.2 inferInstance).mpr hm)
  apply hs (fun _ => ascending) () (fun _ => descending)
    (fun j hj => (hj (Subsingleton.elim j ())).elim)
  simp [worseOfTwo, ascending, descending, StrictTotalOrder.lt]
