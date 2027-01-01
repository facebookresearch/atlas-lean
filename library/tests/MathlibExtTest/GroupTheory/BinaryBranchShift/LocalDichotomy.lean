/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.LocalDichotomy

/-! Apply the alternative to rigid subgroups of the branch subgroup and check that
one-sided invariance suffices for every fourth-power identity. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example (A : Type) [Group A] (s : MulAut A) (h : Fourth s) (R : Subgroup A)
    (hx : ∀ x ∈ R, s x ∈ R) (x : A) (hy : s x ∈ R) : x ∈ R :=
  (h.invariant hx x).mp hy

example (s : MulAut branch) (h : Fourth s) :
    ∃ n : ℕ, ∀ v : List Bool, n ≤ v.length →
      ∀ x ∈ rigid branch v, Commute x (s x) ∨ s (s x) = x := by
  obtain ⟨n, hn⟩ := deep_dichotomy h
  refine ⟨n, fun v hv x hx => ?_⟩
  exact (hn v hv).imp (fun ha => ha _ hx _ hx) (fun hb => hb _ hx)
